"""Cost script: split download, the minimum-storage two-server scheme (rules.md revision 6.4).

Standard library only, exact integers, deterministic.  It evaluates exactly the expressions of the cost theorem
in proof.md (section 0) and lists the single native point of the submission.

Parameters: integer h >= 1 (blocks per server), block width w = 32768 = 2^15 bits.
    n0 = 2 h w
    server j in {1, 2} (identical numbers, different contents):
        S_j = h w,  R_j = B_j = h,  U_j = h w,  G_A,j = 0,  G_P,j = 0,  C_q,j = 0,  C_a,j = h w
    client:
        G_Q = 0
        G_R = Dec(15) + 2h (2w - 1) + M(2h, 1)  =  33236 + 2h (2w - 1) + 3 (2h - 1)  =  131076 h + 33233
    where Dec(b) is the gate count of the b-bit decoder (one-hot) built by `build_decoder`:
        Dec(1) = 0,  Dec(b) = 2^b + Dec(ceil(b/2)) + Dec(floor(b/2))  (b >= 2),  Dec(15) = 33236,
    and M(k, 1) = 3 (k - 1) is the reference multiplexer tree of reference_circuits.py.
    errors: perfect correctness, perfect privacy.

The listed point is h = 10^20 / (2 w) = 1,525,878,906,250,000, i.e. n0 = 10^20 exactly.

small_case_test() builds the client's reconstruction circuit with the SAME procedure (`build_reconstruct`) used to
justify G_R, for a generic block width 2^b, and
  (1) checks its gate count against the closed form Dec(b) + Nb (2^(b+1) - 1) + 3 (Nb - 1), Nb = 2h, for
      b = 1..6 and h = 1..4 and for the real width b = 15 with h = 1, 2, 3;
  (2) evaluates it exhaustively (every index i < n0 and every database x in {0,1}^n0, bit-sliced) for all
      (b, h) with n0 = 2 h 2^b <= 16, comparing the output with x_i;
  (3) evaluates the real-width (b = 15) circuits for h = 1, 2 on 2048 (index, database) pairs each (bit-sliced:
      every index 0, n0 - 1 and every block boundary, plus pseudorandom ones), comparing with x_i;
  (4) simulates the whole protocol (preprocess, query, answer, reconstruct) for small n0.
"""

W = 32768          # block width w = 2^15 bits (4 KiB)
LOG_W = 15

# ----------------------------------------------------------------------------- gate-level builder
# Identical semantics to the challenge's reference builder (checkers/reference_circuits.py): any function of at
# most two input bits costs 1; wires, fan-out and constants are free; constants are folded and identical gates
# merged; `size` counts the gates that feed an output.
ZERO, ONE = -1, -2


class Circuit:
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) or ("not", a)
        self.memo = {}
        self.inputs = []

    def input(self):
        self.nodes.append(("in",))
        idx = len(self.nodes) - 1
        self.inputs.append(idx)
        return idx

    def NOT(self, a):
        if a == ZERO:
            return ONE
        if a == ONE:
            return ZERO
        node = self.nodes[a]
        if node[0] == "not":
            return node[1]
        key = ("not", a)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def gate(self, table, a, b):
        """table: 4-bit integer, bit (2*x + y) is f(x, y)."""
        f = lambda x, y: (table >> (2 * x + y)) & 1
        consts = {ZERO: 0, ONE: 1}
        if a in consts and b in consts:
            return ONE if f(consts[a], consts[b]) else ZERO
        if a in consts or b in consts:
            if a in consts:
                x = consts[a]; g0, g1 = f(x, 0), f(x, 1); w = b
            else:
                y = consts[b]; g0, g1 = f(0, y), f(1, y); w = a
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a == b:
            g0, g1 = f(0, 0), f(1, 1)
            if g0 == g1:
                return ONE if g0 else ZERO
            return a if (g0, g1) == (0, 1) else self.NOT(a)
        na, nb = self.nodes[a], self.nodes[b]
        if (na[0] == "not" and na[1] == b) or (nb[0] == "not" and nb[1] == a):
            if na[0] == "not" and na[1] == b:
                w, g0, g1 = b, f(1, 0), f(0, 1)
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):
            if table == 0b1100: return a
            if table == 0b0011: return self.NOT(a)
            if table == 0b1010: return b
            return self.NOT(b)
        if table == 0:
            return ZERO
        if table == 0b1111:
            return ONE
        key = ("g", table, a, b)
        if key not in self.memo:
            self.nodes.append(key)
            self.memo[key] = len(self.nodes) - 1
        return self.memo[key]

    def AND(self, a, b): return self.gate(0b1000, a, b)
    def OR(self, a, b): return self.gate(0b1110, a, b)
    def XOR(self, a, b): return self.gate(0b0110, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates (reference construction)."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    def size(self, outputs):
        seen, stack = set(), [o for o in outputs if o >= 0]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            node = self.nodes[v]
            if node[0] == "g":
                stack += [u for u in node[2:] if u >= 0]
            elif node[0] == "not":
                if node[1] >= 0:
                    stack.append(node[1])
        return sum(1 for v in seen if self.nodes[v][0] != "in")

    def eval_sliced(self, columns, outputs, mask):
        """Bit-sliced evaluation: columns[k] is an integer whose bit j is input k on test vector j."""
        val = {ZERO: 0, ONE: mask}
        for idx, v in zip(self.inputs, columns):
            val[idx] = v
        for i, node in enumerate(self.nodes):
            if node[0] == "g":
                t, a, b = node[1], val[node[2]], val[node[3]]
                r = 0
                if t & 1: r |= ~a & ~b
                if t & 2: r |= ~a & b
                if t & 4: r |= a & ~b
                if t & 8: r |= a & b
                val[i] = r & mask
            elif node[0] == "not":
                val[i] = ~val[node[1]] & mask
        return [val[o] for o in outputs]


def build_mux_tree(c, strings, t):
    """Reference construction of M (checkers/reference_circuits.py): select strings[t], index wires t LSB first."""
    items = list(strings)
    level = 0
    while len(items) > 1:
        nxt = []
        for a in range(0, len(items) - 1, 2):
            nxt.append([c.MUX(t[level], u, v) for u, v in zip(items[a], items[a + 1])])
        if len(items) % 2:
            nxt.append(items[-1])
        items, level = nxt, level + 1
    return items[0]


def M(k, l):
    return 3 * (k - 1) * l


# ----------------------------------------------------------------------------- decoder (one-hot), counted exactly
# A decoder output is a signed literal (wire, polarity): value = wire if polarity == 1 else NOT wire.  Polarities
# are absorbed into the truth table of the consuming two-input gate, so no NOT gate is ever built.

def land(c, x, y):
    """AND of two signed literals as ONE gate whose table absorbs both polarities."""
    (a, pa), (b, pb) = x, y
    table = 1 << (2 * pa + pb)          # f(u, v) = [u == pa and v == pb]
    return (c.gate(table, a, b), 1)


def build_decoder(c, bits):
    """One-hot decoder of `bits` (wires, LSB first): returns d[0..2^len-1] as signed literals, d[v] = [bits == v].

    len 1: the two literals (bit, 0) and (bit, 1), no gate.  len b >= 2: split into the low ceil(b/2) bits and the
    high floor(b/2) bits, decode both recursively, and AND every pair: 2^b gates at this level."""
    b = len(bits)
    if b == 1:
        return [(bits[0], 0), (bits[0], 1)]
    lo_n = (b + 1) // 2
    lo = build_decoder(c, bits[:lo_n])
    hi = build_decoder(c, bits[lo_n:])
    return [land(c, lo[v & ((1 << lo_n) - 1)], hi[v >> lo_n]) for v in range(1 << b)]


def Dec(b):
    """Closed form of the decoder size: Dec(1) = 0, Dec(b) = 2^b + Dec(ceil(b/2)) + Dec(floor(b/2))."""
    if b == 1:
        return 0
    return (1 << b) + Dec((b + 1) // 2) + Dec(b // 2)


def build_reconstruct(c, idx, a1, a2, b, h):
    """The reconstruction circuit of proof.md section 4.3 for block width 2^b and h blocks per server.

    idx: index wires (LSB first), a1, a2: the two answers (h 2^b wires each).  Returns the output wire."""
    wb = 1 << b
    x = list(a1) + list(a2)                 # x = a_1 || a_2 is the database, block t = bits [t wb, (t+1) wb)
    nb = 2 * h
    d = build_decoder(c, idx[:b])           # d[col] = [i mod wb == col]
    ys = []
    for t in range(nb):
        terms = [land(c, (x[t * wb + col], 1), d[col])[0] for col in range(wb)]
        acc = terms[0]
        for u in terms[1:]:                 # linear OR chain: wb - 1 gates
            acc = c.OR(acc, u)
        ys.append([acc])
    out = build_mux_tree(c, ys, idx[b:])    # reference M(nb, 1) on the block number t = floor(i / wb)
    return out[0]


def GR_formula(b, h):
    nb = 2 * h
    return Dec(b) + nb * (2 * (1 << b) - 1) + M(nb, 1)


# ----------------------------------------------------------------------------- the cost theorem (proof.md section 0)
def point(h, w=W):
    if h < 1:
        raise ValueError("needs h >= 1")
    assert w == W
    server = dict(S=h * w, R=h, B=h, U=h * w, GA=0, GP=0, Cq=0, Ca=h * w)
    GR = Dec(LOG_W) + 2 * h * (2 * w - 1) + 3 * (2 * h - 1)
    return dict(family="split-download", variant="half-per-server", params=dict(h=h, w=w),
                n0=2 * h * w, servers=[dict(server), dict(server)], GQ=0, GR=GR, kc="perfect", kp="perfect")


PARAMS = [10 ** 20 // (2 * W)]             # h = 1,525,878,906,250,000 (n0 = 10^20 exactly)
assert 2 * W * PARAMS[0] == 10 ** 20


def native_points(grid_sizes=None, cap=None, w=W):
    return [point(h, w) for h in PARAMS]


def nominations():
    return []


# ----------------------------------------------------------------------------- small-case test (rules section 8.5)
def _lcg(seed):
    s = seed & ((1 << 64) - 1)
    while True:
        s = (s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        yield s


def _protocol_sim(b, h, x_bits):
    """Simulate preprocess / query / answer / reconstruct of the scheme with block width 2^b."""
    wb = 1 << b
    n0 = 2 * h * wb
    ds1, ds2 = x_bits[: h * wb], x_bits[h * wb:]            # preprocessing (wiring only)
    out = []
    for i in range(n0):
        q1, q2 = (), ()                                       # zero-length queries
        a1 = [ds1[u * wb + col] for u in range(h) for col in range(wb)]   # h reads at constant addresses
        a2 = [ds2[u * wb + col] for u in range(h) for col in range(wb)]
        xx = a1 + a2
        out.append(xx[i])
    return out


def small_case_test():
    checked = 0
    # (1) gate counts against the closed form
    count_cases = [(b, h) for b in range(1, 7) for h in range(1, 5)] + [(LOG_W, 1), (LOG_W, 2), (LOG_W, 3)]
    for b, h in count_cases:
        c = Circuit()
        n0 = 2 * h * (1 << b)
        l = (n0 - 1).bit_length()
        idx = [c.input() for _ in range(l)]
        a1 = [c.input() for _ in range(h << b)]
        a2 = [c.input() for _ in range(h << b)]
        o = build_reconstruct(c, idx, a1, a2, b, h)
        got = c.size([o])
        assert got == GR_formula(b, h), ("count", b, h, got, GR_formula(b, h))
        assert sum(1 for nd in c.nodes if nd[0] == "not") == 0, ("no NOT gates", b, h)
        checked += 1
    assert Dec(LOG_W) == 33236
    # (2) exhaustive: every index and every database, n0 <= 16
    for b, h in [(b, h) for b in range(1, 4) for h in range(1, 5) if 2 * h * (1 << b) <= 16]:
        n0 = 2 * h * (1 << b)
        l = (n0 - 1).bit_length()
        c = Circuit()
        idx = [c.input() for _ in range(l)]
        a1 = [c.input() for _ in range(h << b)]
        a2 = [c.input() for _ in range(h << b)]
        o = build_reconstruct(c, idx, a1, a2, b, h)
        nvec = 1 << n0                                      # test vector j = database x with bits of j
        mask = (1 << nvec) - 1
        xcols = []
        for k in range(n0):
            v = 0
            for j in range(nvec):
                if (j >> k) & 1:
                    v |= 1 << j
            xcols.append(v)
        for i in range(n0):
            icols = [mask if (i >> p) & 1 else 0 for p in range(l)]
            got = c.eval_sliced(icols + xcols, [o], mask)[0]
            assert got == xcols[i], ("exhaustive", b, h, i)
            checked += nvec
        # whole-protocol simulation on every database for this (b, h)
        for j in range(nvec):
            xb = [(j >> k) & 1 for k in range(n0)]
            assert _protocol_sim(b, h, xb) == xb, ("protocol", b, h, j)
            checked += n0
    # (3) real width b = 15: 8 rounds of 256 test vectors, each vector with its own index and its own
    #     pseudorandom database (bit-sliced); the indices include 0, n0 - 1 and every block boundary.
    for h in (1, 2):
        b = LOG_W
        n0 = 2 * h * W
        l = (n0 - 1).bit_length()
        c = Circuit()
        idx = [c.input() for _ in range(l)]
        a1 = [c.input() for _ in range(h * W)]
        a2 = [c.input() for _ in range(h * W)]
        o = build_reconstruct(c, idx, a1, a2, b, h)
        nvec = 256
        mask = (1 << nvec) - 1
        g = _lcg(0xC0FFEE + h)
        special = [0, n0 - 1] + [t * W + d for t in range(2 * h) for d in (0, W - 1)]
        for rnd in range(8):
            ivals = [special[j] if rnd == 0 and j < len(special) else next(g) % n0 for j in range(nvec)]
            xcols = [next(g) | (next(g) << 64) | (next(g) << 128) | (next(g) << 192) for _ in range(n0)]
            icols = [sum(((ivals[j] >> p) & 1) << j for j in range(nvec)) for p in range(l)]
            got = c.eval_sliced(icols + xcols, [o], mask)[0]
            want = sum(((xcols[ivals[j]] >> j) & 1) << j for j in range(nvec))
            assert got == want, ("width15", h, rnd)
            checked += nvec
    return checked


# ----------------------------------------------------------------------------- Yukon initial-run entrypoint
def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = p["servers"][0]
            print(p["params"], "n0=%d" % p["n0"], "W=%d" % (W * s["R"] + s["GA"]), "S=%d" % s["S"],
                  "C=%d" % (s["Cq"] + s["Ca"]), "L=%d" % (p["GQ"] + p["GR"]), "P=%d" % (s["S"] + s["GP"]))
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test()
        print(_json.dumps({"mode": "small_case_test", "passed": True, "checked": checked}))
    elif mode == "size":
        k = int(req["k"])
        out = []
        for p in native_points():
            s1, s2 = p["servers"][0], p["servers"][1]
            out.append({
                "id": "h%d" % p["params"]["h"],
                "n0": str(p["n0"]),
                "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                "gq": str(p["GQ"]), "gr": str(p["GR"]),
                "kc": "p" if p["kc"] == "perfect" else str(p["kc"]),
                "kp": "p" if p["kp"] == "perfect" else str(p["kp"]),
            })
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": nominations()}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
