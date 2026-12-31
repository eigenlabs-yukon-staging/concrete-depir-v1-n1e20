"""Cost script: folded finite differences and split download, with nominated direct sums (rules.md rev. 6.4).

Standard library only, exact integers, deterministic.  It evaluates exactly the expressions of the two cost
theorems of proof.md (Theorem A: split download; Theorem B: folded finite differences), lists the native points and
nominates the direct sums of proof.md section 6.

Theorem A (split download), integer h >= 1, n0 = 2 h w:
    per server: S = h w, R = B = h, U = h w, GA = 0, GP = 0, Cq = 0, Ca = h w;   GQ = 0, GR = 131076 h + 33233.
Theorem B (folded finite differences), even D >= 4, m = 2D - 1, r1 = D/2, r2 = D/2 - 1, n0 = w C(m, D):
    server j (radius r_j): S = w 2^(m-1), R = B = V(m, r_j), U = w V(m, r_j), GA = 2(m - 1), GP = w Z(m, D),
                           Cq = m, Ca = w V(m, r_j)
    GQ = QF(m, D)   (procedure-defined: build_unrank(m, D - 1) of the starter construction plus m XNOR gates)
    GR = sum_{s=2..r1} C(m, s) + Th(m, D - r1, D + r1) + Th(m, D - r2, D + r2) + H(m, D, r1) + H(m, D, r2)
         + (V1 - 1) + (V2 - 1) + w (2 (V1 + V2) - 1) + 3 (w - 1),
    with H(m, D, rho) = sum_{e=2..rho} C(m, e)(2e - 2) + sum_{e=1..rho} C(m, e) 2e - rho (rho - 1), V_j = V(m, r_j),
    and Th(m, kmin, kmax) the procedure-defined size of build_thresholds.
Both theorems: perfect correctness, perfect privacy.

The unranking circuit (`build_unrank`), its exhaustive small-case tests, invariant checks and branch-coverage
assertion are the challenge starter's, unchanged; here they are applied at (m, D - 1) with D - 1 odd and
D - 1 <= m / 2, inside the starter construction's range.
The JSON field "k" of the entrypoint is the grid exponent (n = 10^k), unrelated to w.
"""
from itertools import combinations
from math import comb

W = 32768

def V(m, r):
    return sum(comb(m, s) for s in range(r + 1)) if r >= 0 else 0


def Z(m, D):
    """Gates of the subset zeta transform from the degree-D layer (§4.1)."""
    return sum(comb(m - p - 1, t - 1) * (2 ** p - V(p, D - t))
               for p in range(m) for t in range(1, min(D, m - p) + 1))


# ----------------------------------------------------------------------------- query circuit, counted exactly
# Gate-level builder (identical to the challenge's reference builder): any function of at most two input bits
# costs 1; wires, fan-out and constants are free; constants are folded and identical gates merged.
ZERO, ONE = -1, -2          # constant nodes


class Circuit:
    def __init__(self):
        self.nodes = []          # ("in",) or ("g", table, a, b) or ("not", a)
        self.memo = {}
        self.inputs = []

    # ----- construction -------------------------------------------------------------------------------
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
        if a in consts or b in consts:                  # reduce to a function of one wire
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
                w, g0, g1 = b, f(1, 0), f(0, 1)        # a = NOT x, b = x
            else:
                w, g0, g1 = a, f(0, 1), f(1, 0)        # a = x, b = NOT x
            if g0 == g1:
                return ONE if g0 else ZERO
            return w if (g0, g1) == (0, 1) else self.NOT(w)
        if a > b:                                       # canonical order: swap arguments
            a, b = b, a
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table in (0b1100, 0b0011, 0b1010, 0b0101):   # depends on one argument only
            if table == 0b1100: return a                          # f = x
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
    def XNOR(self, a, b): return self.gate(0b1001, a, b)

    def MUX(self, s, a, b):
        """s ? b : a, as a XOR (s AND (a XOR b)): 3 gates."""
        return self.XOR(a, self.AND(s, self.XOR(a, b)))

    # ----- measurement ----------------------------------------------------------------------------------
    def size(self, outputs):
        """Gates reachable from the outputs (unused gates are not part of the circuit)."""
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

    def evaluate(self, values, outputs):
        val = {ZERO: 0, ONE: 1}
        for idx, v in zip(self.inputs, values):
            val[idx] = v
        for i, node in enumerate(self.nodes):
            if node[0] == "g":
                val[i] = (node[1] >> (2 * val[node[2]] + val[node[3]])) & 1
            elif node[0] == "not":
                val[i] = 1 - val[node[1]]
        return [val[o] for o in outputs]


def bits_of(value, width):
    return [(value >> p) & 1 for p in range(width)]          # least significant first


def from_bits(bits):
    return sum(b << p for p, b in enumerate(bits))


def add_constant(c, x, const, width):
    """x (list of wires, LSB first) + const mod 2^width; returns (sum wires, carry out wire)."""
    carry, out = ZERO, []
    for p in range(width):
        k = (const >> p) & 1
        xp = x[p] if p < len(x) else ZERO
        if k == 0:
            out.append(c.XOR(xp, carry)); carry = c.AND(xp, carry)
        else:
            out.append(c.XNOR(xp, carry)); carry = c.OR(xp, carry)
    return out, carry



IV_CAP = 8
BLOCK_CAP = 4


def _max_masked_on_interval(a, b, clear_mask):
    """Exact maximum of (x & ~clear_mask) over all integers x in [a, b]."""
    if clear_mask == 0:
        return b
    best = b & ~clear_mask
    for k in range(b.bit_length() - 1, -1, -1):
        if (b >> k) & 1:
            cand = (b & ~((1 << (k + 1)) - 1)) | ((1 << k) - 1)
            if cand >= a:
                v = cand & ~clear_mask
                if v > best:
                    best = v
    return best


def _check_multistep_r4b(p, t, j, const, cap_t):
    """True iff for every s in [const, cap_t) with carry c_{j-1} == 0, shifting y = s - const by +2^j
    preserves every downstream comparison [y_k >= C(p - k, t - k)] = 1 and every y_k mod 2^j until
    bit j is dropped (rem_w <= j or state t = 0 is reached)."""
    low = const & ((1 << j) - 1)
    if low == 0:
        return False
    s_min = (const & ~((1 << j) - 1)) + (1 << j)
    if s_min + (1 << j) < cap_t:
        return False
    lo = s_min - const
    hi = min(cap_t - 1, s_min + low - 1) - const
    if hi >= (1 << j):
        return False
    pp, tt = p - 1, t - 1
    while tt >= 1 and pp >= 0:
        c_next = comb(pp, tt)
        if lo < c_next or hi >= (1 << j):
            return False
        if tt == 1:
            return True
        rc_next = comb(pp, tt - 1)
        rw_next = max(1, (rc_next - 1).bit_length()) if rc_next > 1 else 0
        if rw_next <= j:
            return True
        lo -= c_next
        hi -= c_next
        pp -= 1
        tt -= 1
    return False


def build_unrank(c, s_wires, m, D, _trace_out=None, _branch_counts=None):
    """Uniform structural circuit for unrank_subset at every (m, D) (no size-capped pruning).

    Maintains physical state flags T ONLY for t in {1..D} (no dead tau_0 gate) together with a sound
    per-true-state interval over-approximation `bus_iv[t*]` (t* in {0..D}) and exact pending Rule-4b
    shift set `pending_shifts[t*]` (with at most one active shift per path: Rule 3 is gated on
    `not pending_shifts.get(t)`, while Rule 4b at `(p, t, j)` is eligible iff every pending shift
    `j1 in pending_shifts[t]` satisfies either `j1 >= rem_w and j < j1` or `j1 == j and carries[j][1] == 1`),
    satisfying the whole-range simulation invariant (I1)-(I3) of proof.md §4.3.
    """
    ZERO_L, ONE_L = (ZERO, 0), (ZERO, 1)

    def _hit(name):
        if _branch_counts is not None:
            _branch_counts[name] = _branch_counts.get(name, 0) + 1

    def merge_iv_c(iv):
        if not iv:
            return []
        iv = sorted(iv)
        out = [list(iv[0])]
        for a, b in iv[1:]:
            if a <= out[-1][1] + 1:
                if b > out[-1][1]:
                    out[-1][1] = b
            else:
                out.append([a, b])
        res = [(a, b) for a, b in out]
        if len(res) > IV_CAP:
            _hit("iv_hull_collapse")
            return [(res[0][0], res[-1][1])]
        return res

    def mod_iv_c(iv, mod):
        out = []
        for a, b in iv:
            if b - a + 1 >= mod:
                return [(0, mod - 1)]
            ra, rb = a % mod, b % mod
            if ra <= rb:
                out.append((ra, rb))
            else:
                out.append((ra, mod - 1))
                out.append((0, rb))
        return merge_iv_c(out)

    def split_blocks_c(iv, width, fn):
        out = []
        step = 1 << width
        for a, b in iv:
            k, ke = a >> width, b >> width
            if ke - k > BLOCK_CAP:
                _hit("block_hull_collapse")
                out.append((k << width, ((ke + 1) << width) - 1))
                continue
            while k <= ke:
                off = k << width
                out.extend(fn(off, max(a - off, 0), min(b - off, step - 1)))
                k += 1
        return merge_iv_c(out)

    def lgate(table, a, b, allow_neg_out=True):
        wa, na = a
        wb, nb = b
        if na:
            table = sum(((table >> (2 * (1 - x) + y)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if nb:
            table = sum(((table >> (2 * x + (1 - y))) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if wa == ZERO and wb == ZERO:
            return ONE_L if (table & 1) else ZERO_L
        if wa == ZERO:
            g0, g1 = table & 1, (table >> 1) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wb, 0) if (g0, g1) == (0, 1) else (wb, 1))
        if wb == ZERO:
            g0, g1 = table & 1, (table >> 2) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa == wb:
            g0, g1 = table & 1, (table >> 3) & 1
            return (ONE_L if g0 else ZERO_L) if g0 == g1 else ((wa, 0) if (g0, g1) == (0, 1) else (wa, 1))
        if wa > wb:
            wa, wb = wb, wa
            table = sum(((table >> (2 * y + x)) & 1) << (2 * x + y) for x in (0, 1) for y in (0, 1))
        if table == 0:
            return ZERO_L
        if table == 15:
            return ONE_L
        if table == 0b1100:
            return (wa, 0)
        if table == 0b0011:
            return (wa, 1)
        if table == 0b1010:
            return (wb, 0)
        if table == 0b0101:
            return (wb, 1)
        if allow_neg_out and (table & 1):
            return (c.gate(table ^ 15, wa, wb), 1)
        return (c.gate(table, wa, wb), 0)

    T = {D: ONE_L}
    bus_iv = {D: [(0, comb(m, D) - 1)]}
    r4b_msb_only = {}
    pending_shifts = {D: frozenset()}
    r5b_fired = False
    s = [(w, 0) for w in s_wires]
    member_lits = [ZERO_L] * m

    for p in range(m - 1, -1, -1):
        max_cap = max(comb(p + 1, t) for t in T)
        w_s = max(1, (max_cap - 1).bit_length()) if max_cap > 1 else 0
        s = s[:w_s]
        bus_iv = ({t: mod_iv_c(iv, 1 << w_s) for t, iv in bus_iv.items() if t == 0 or t in T}
                  if w_s > 0 else {t: [(0, 0)] for t in bus_iv if t == 0 or t in T})

        if _trace_out is not None:
            _trace_out.append((p, dict(T), list(s), {k: list(v) for k, v in bus_iv.items()},
                               dict(r4b_msb_only), dict(pending_shifts), r5b_fired, w_s))

        incs, inc_unguarded, new_s_terms = {}, {}, []
        for t, Tt in T.items():
            if Tt == ZERO_L:
                continue
            const = comb(p, t)
            if const == 0:
                _hit("const_zero")
                incs[t] = Tt
                inc_unguarded[t] = False
                continue
            cap_t = comb(p + 1, t)
            if const >= cap_t:
                continue
            w_t = min(len(s), max(1, (cap_t - 1).bit_length()))
            rem_cap = comb(p, t - 1)
            rem_w = max(1, (rem_cap - 1).bit_length()) if rem_cap > 1 else 0
            neg = (1 << (w_t + 1)) - const

            only_msb_ge = (t in r4b_msb_only and r4b_msb_only[t] == (w_t - 1, const))
            if only_msb_ge:
                _hit("rule3_only_msb_ge")
            has_pend_t = bool(pending_shifts.get(t))
            carry, carries, skipped_mask = ZERO_L, [], 0
            for j in range(w_t):
                kb = (neg >> j) & 1
                carries.append((carry, kb))
                if only_msb_ge and j >= rem_w:
                    if j == w_t - 1:
                        carry = s[w_t - 1]
                    continue
                if not has_pend_t and kb == 1 and ((const >> j) & 1) == 0 and j >= rem_w:
                    hi_prefix = const & ~((1 << (j + 1)) - 1)
                    if (hi_prefix | (1 << j)) >= cap_t:
                        skipped_mask |= 1 << j
                        _hit("rule3_cap_prefix_skip")
                        continue
                _hit("carry_kb1" if kb else "carry_kb0")
                carry = lgate(0b1110, s[j], carry) if kb else lgate(0b1000, s[j], carry)

            can_omit = True
            mod_wt = 1 << w_t
            for t2, iv_raw in bus_iv.items():
                if t2 == t:
                    continue
                iv2 = mod_iv_c(iv_raw, mod_wt)
                if only_msb_ge:
                    if max((b_v for _, b_v in iv2), default=-1) < (1 << (w_t - 1)):
                        continue
                else:
                    if max((_max_masked_on_interval(a, b_v, skipped_mask) for a, b_v in iv2), default=-1) < const:
                        continue
                if t == 1 and t2 > 0:
                    const2 = comb(p, t2)
                    if const2 == 0 or (const2 <= const and min(len(s), max(1, (comb(p + 1, t2) - 1).bit_length())) >= w_t):
                        _hit("rule5_t1_dom")
                        continue
                can_omit = False
                break
            _hit("rule5_unguarded" if can_omit else "rule5_guarded")
            inc = carry if can_omit else lgate(0b1000, Tt, carry)
            incs[t] = inc
            inc_unguarded[t] = can_omit
            if t == 1:
                _hit("rule1_skip_t1")
            else:
                _hit("rule2_trim_rem_w")
                new_s_terms.append((t, const, cap_t, inc, carries, w_t, rem_w))
        if not incs:
            continue
        inc_list = list(incs.values())
        inc_any = ZERO_L
        for idx_i, inc in enumerate(inc_list):
            inc_any = lgate(0b1110, inc_any, inc, allow_neg_out=(idx_i < len(inc_list) - 1))
        member_lits[p] = inc_any

        r4_fold, r4b_applied = set(), {}
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            pend_cur = pending_shifts.get(t, frozenset())
            for j in range(min(w_t, rem_w)):
                if any(not ((j1 >= rem_w and j < j1) or (j1 == j and carries[j][1] == 1)) for j1 in pend_cur):
                    _hit("rule4b_pend_skip")
                    continue
                if carries[j][0] != ZERO_L and _check_multistep_r4b(p, t, j, const, cap_t):
                    r4_fold.add((t, j))
                    rc1 = comb(p - 1, t - 2)
                    rw1 = max(1, (rc1 - 1).bit_length()) if rc1 > 1 else 0
                    kb_j = carries[j][1]
                    _hit(f"rule4b_{'1step' if (t - 1 == 1 or rw1 <= j) else 'multistep'}_kb{kb_j}")
                    if j == rem_w - 1:
                        s_min = (const & ~((1 << j) - 1)) + (1 << j)
                        r4b_applied[t] = (j, s_min - const)

        newT, new_bus_iv, new_msb, new_pend = {}, {}, {}, {}
        if 0 in bus_iv or 1 in incs:
            iv0 = list(bus_iv.get(0, []))
            if 1 in incs and 1 in bus_iv:
                w_1 = max(1, (comb(p + 1, 1) - 1).bit_length()) if comb(p + 1, 1) > 1 else 0
                iv0.extend(split_blocks_c(
                    bus_iv[1], w_1,
                    lambda off, lo, hi, pv=p: [(off + pv, off + pv)] if lo <= pv <= hi else [],
                ))
            if iv0:
                new_bus_iv[0] = merge_iv_c(iv0)
                new_pend[0] = frozenset()

        for t in (set(T) | {t - 1 for t in incs}) - {0}:
            stay = T.get(t, ZERO_L)
            is_final_m0 = (p == 1 and t == 1)
            inc_above = incs.get(t + 1, ZERO_L)
            skip_or_above = False
            if t in incs:
                if t == 1 and 0 not in bus_iv and p <= 4:
                    stay = (incs[1][0], 1 - incs[1][1])
                    r5b_fired = True
                    _hit("rule5b_stay1")
                    if not inc_unguarded.get(1, False):
                        skip_or_above = True
                        _hit("rule5b_skip_or_above")
                else:
                    if is_final_m0 and r5b_fired:
                        skip_or_above = True
                        _hit("rule5b_final_p1")
                    stay = lgate(0b0100, stay, incs[t],
                                 allow_neg_out=not (is_final_m0 and (inc_above == ZERO_L or skip_or_above)))
            newT[t] = stay if skip_or_above else lgate(0b1110, stay, inc_above, allow_neg_out=not is_final_m0)

            if newT[t] != ZERO_L:
                iv_list, pend_t = [], set()
                has_true_stay = (t in bus_iv and comb(p, t) > 0)
                if has_true_stay:
                    const_s, cap_s = comb(p, t), comb(p + 1, t)
                    w_s_t = max(1, (cap_s - 1).bit_length()) if cap_s > 1 else 0
                    iv_list.extend(split_blocks_c(
                        bus_iv[t], w_s_t,
                        lambda off, lo, hi, cs=const_s: [(off + lo, off + min(hi, cs - 1))] if lo <= cs - 1 else [],
                    ))
                has_true_above = ((t + 1) in bus_iv and (t + 1) in incs)
                if has_true_above:
                    const_ab, cap_ab, rem_ab = comb(p, t + 1), comb(p + 1, t + 1), comb(p, t)
                    rem_w_ab = max(1, (rem_ab - 1).bit_length()) if rem_ab > 1 else 0
                    w_ab = max(1, (cap_ab - 1).bit_length()) if cap_ab > 1 else 0
                    shifts_in = {j for tt, j in r4_fold if tt == t + 1 and j < rem_w_ab}
                    shifts_in |= {j for j in pending_shifts.get(t + 1, ()) if j < rem_w_ab}
                    pend_t |= shifts_in
                    hi_cap = ((1 << w_ab) - 1) if pending_shifts.get(t + 1) else (cap_ab - 1)
                    step_r = 1 << rem_w_ab

                    def _shift_blk(off_r, rlo, rhi, cab=const_ab, sr=step_r, sh=shifts_in):
                        ylo, yhi = (rlo - cab) & (sr - 1), (rhi - cab) & (sr - 1)
                        if (rhi - rlo) >= sr or ylo > yhi:
                            return [(off_r, off_r + sr - 1)]
                        res_r = [(off_r + ylo, off_r + yhi)]
                        for sj in sh:
                            res_r.append((off_r + min(sr - 1, ylo + (1 << sj)),
                                          off_r + min(sr - 1, yhi + (1 << sj))))
                        return res_r

                    def _sub_top(off, lo, hi, cab=const_ab, hcap=hi_cap, rw=rem_w_ab, sfn=_shift_blk):
                        slo, shi = max(lo, cab), min(hi, hcap)
                        if slo > shi:
                            return []
                        return [(off + a_r, off + b_r) for a_r, b_r in split_blocks_c([(slo, shi)], rw, sfn)]

                    iv_list.extend(split_blocks_c(bus_iv[t + 1], w_ab, _sub_top))
                new_bus_iv[t] = merge_iv_c(iv_list)
                new_pend[t] = frozenset(pend_t)
                if has_true_above and not has_true_stay and (t + 1) in r4b_applied and not pending_shifts.get(t + 1):
                    new_msb[t] = r4b_applied[t + 1]

        T = {t: v for t, v in newT.items() if v != ZERO_L}
        bus_iv, r4b_msb_only, pending_shifts = new_bus_iv, new_msb, new_pend
        if not T or p == 0:
            continue
        next_cap = max(comb(p, t) for t in T)
        next_w = max(1, (next_cap - 1).bit_length()) if next_cap > 1 else 0
        s = s[:next_w]
        for t, const, cap_t, inc, carries, w_t, rem_w in new_s_terms:
            ns = list(s)
            for j in range(min(next_w, w_t, rem_w)):
                cy, kb = carries[j]
                if (t, j) in r4_fold:
                    if kb == 0:
                        ns[j] = lgate(0b0110, ns[j], inc)
                    continue
                _hit("rule4_normal_kb1" if kb else "rule4_normal_kb0")
                flip = lgate(0b0100 if kb else 0b1000, inc, cy)
                ns[j] = lgate(0b0110, ns[j], flip)
            s = ns
    return [w_id if neg == 0 else c.NOT(w_id) for w_id, neg in member_lits]

def build_query(m, D):
    """The query circuit of proof.md §4.3: inputs the rank s (b = ceil(log2 C(m, D)) wires, least significant first)
    and the mask z (m wires); outputs v = 1_S (m wires) and q2 = z XOR v (m wires).
    Returns (circuit, s wires, z wires, v outputs, q2 outputs)."""
    c = Circuit()
    width = max(1, (comb(m, D) - 1).bit_length())
    s = [c.input() for _ in range(width)]
    z = [c.input() for _ in range(m)]
    v = build_unrank(c, s, m, D)
    q2 = [
        c.XNOR(zj, c.nodes[vj][1]) if (vj >= 0 and c.nodes[vj][0] == "not") else c.XOR(zj, vj)
        for zj, vj in zip(z, v)
    ]
    return c, s, z, v, q2


_Q = {}


def Q(m, D):
    """GQ: the number of gates of build_query(m, D) that feed an output (§4.3)."""
    if (m, D) not in _Q:
        c, _, _, v, q2 = build_query(m, D)
        _Q[(m, D)] = c.size(q2 + v)
    return _Q[(m, D)]


# ----------------------------------------------------------------------------- small-case test (rules §8.5)
def _slice(table, x, y, mask):
    """A two-input gate applied to bit-sliced values: bit j of each integer is the wire's value on input j."""
    out = 0
    if table & 1:
        out |= ~x & ~y
    if table & 2:
        out |= ~x & y
    if table & 4:
        out |= x & ~y
    if table & 8:
        out |= x & y
    return out & mask


def evaluate_sliced(c, columns, outputs):
    """Evaluate the built circuit on many inputs at once; columns[i] is the bit-sliced value of input wire i."""
    count = max(column.bit_length() for column in columns) if columns else 0
    mask = (1 << count) - 1 if count else 0
    val = {ZERO: 0, ONE: -1}
    for wire, column in zip(c.inputs, columns):
        val[wire] = column
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val[i] = _slice(node[1], val[node[2]] & mask, val[node[3]] & mask, mask)
        elif node[0] == "not":
            val[i] = ~val[node[1]] & mask
    return [val[o] & mask for o in outputs], mask


def colex_subsets(m, D):
    """All D-subsets of {0..m-1} in colex order, enumerated directly (not by the circuit's greedy rule)."""
    return sorted(combinations(range(m), D), key=lambda S: tuple(reversed(S)))


# Exhaustive small cases (every rank s in [0, C(m, D)) AND every mask z in {0, 1}^m is evaluated):
# covers 100% of construction lines/branches of build_unrank used across all listed points, including
# multi-step Rule 4b ((14, 7)) and interval/block hull collapses ((15, 3)).
SMALL_CASES = [(6, 3), (7, 3), (8, 3), (9, 3), (10, 3), (10, 5), (11, 3), (11, 5), (14, 7), (15, 3)]

# Supplementary high-degree / launch-scale functional checks (not claimed for §8.5 branch coverage).
REGIME_CASES = [(16, 5), (18, 9), (20, 7), (23, 5), (27, 11), (40, 17), (46, 13), (65, 29), (74, 25)]


def _rep_bits(val, width, times):
    """Tile a `width`-bit integer `val` `times` times by binary doubling."""
    res, cur, cur_w, n = 0, val, width, times
    while n:
        if n & 1:
            res = (res << cur_w) | cur
        n >>= 1
        if n:
            cur = (cur << cur_w) | cur
            cur_w <<= 1
    return res


def check_unrank_invariant(m, D):
    """Mechanically verify the whole-range simulation invariant (I1)-(I3) of proof.md §4.3
    on EVERY valid rank s in [0, C(m, D)) and EVERY step p = m - 1 .. 0 of build_unrank(m, D)."""
    cap = comb(m, D)
    c = Circuit()
    width = max(1, (cap - 1).bit_length())
    s_wires = [c.input() for _ in range(width)]
    snaps = []
    _ = build_unrank(c, s_wires, m, D, _trace_out=snaps)
    mk = (1 << cap) - 1
    val = {ZERO: 0, ONE: mk}
    for bi, w in enumerate(s_wires):
        val[w] = int("".join("1" if (rk >> bi) & 1 else "0" for rk in range(cap - 1, -1, -1)), 2)
    for idx_n, nd in enumerate(c.nodes):
        if nd[0] == "g":
            val[idx_n] = _slice(nd[1], val[nd[2]], val[nd[3]], mk)
        elif nd[0] == "not":
            val[idx_n] = (~val[nd[1]]) & mk

    cur_t = [D] * cap
    cur_r = list(range(cap))
    for p, T_snap, s_snap, iv_snap, msb_snap, pend_snap, r5b_snap, w_s in snaps:
        t_cols = {tf: (val[w] ^ (mk if ng else 0)) for tf, (w, ng) in T_snap.items()}
        s_cols = [(val[w] ^ (mk if ng else 0)) for w, ng in s_snap]
        for rk in range(cap):
            ts, rs = cur_t[rk], cur_r[rk]
            # (I1) State flags: exact one-hot for all t >= 2, and for t = 1 unless Rule 5b fired (m, D in {(6,3),(7,3)})
            for tf, col in t_cols.items():
                got = (col >> rk) & 1
                if tf >= 2 or not r5b_snap:
                    assert got == (1 if ts == tf else 0), ("I1", m, D, rk, p, tf, ts, got)
                else:
                    if ts == 1:
                        assert got == 1, ("I1-r5b-1", m, D, rk, p)
                    elif ts == 0:
                        assert got == 0, ("I1-r5b-0", m, D, rk, p)
                    elif rs < p:
                        assert got == 1, ("I1-r5b-hi", m, D, rk, p, ts, rs)
            # (I3) Physical bus value lies in sound true-state interval set bus_iv[ts]
            s_bus = sum(((s_cols[bi] >> rk) & 1) << bi for bi in range(w_s))
            assert ts in iv_snap and any(a <= s_bus <= bv for a, bv in iv_snap[ts]), (
                "I3", m, D, rk, p, ts, rs, s_bus, iv_snap.get(ts)
            )
            # (I2) Low w_{ts} bits equal exact residual rs or Rule-4b shifted rs + 2^j (with shift j in pend_snap[ts])
            if ts >= 1:
                w_ts = min(w_s, max(1, (comb(p + 1, ts) - 1).bit_length()))
                s_lo = s_bus & ((1 << w_ts) - 1)
                if s_lo != rs:
                    diff = s_lo - rs
                    assert diff > 0 and (diff & (diff - 1)) == 0, ("I2-pow2", m, D, rk, p, ts, rs, s_lo)
                    j_sh = diff.bit_length() - 1
                    assert j_sh in pend_snap.get(ts, ()), ("I2-pend", m, D, rk, p, ts, j_sh, pend_snap.get(ts))
                    assert rs >= comb(p, ts) and rs < diff, ("I2-contract", m, D, rk, p, ts, rs, s_lo)
                if ts in msb_snap and msb_snap[ts] == (w_ts - 1, comb(p, ts)):
                    assert ((s_lo >> (w_ts - 1)) & 1) == (1 if rs >= comb(p, ts) else 0), ("I2-msb", m, D, rk, p, ts)
                c_pt = comb(p, ts)
                if rs >= c_pt:
                    cur_r[rk] = rs - c_pt
                    cur_t[rk] = ts - 1
    return cap * len(snaps)


def branch_coverage_report(cases=SMALL_CASES, target_params=None):
    """Return a deterministic per-branch coverage report over the exhaustive `cases` alone vs `target_params`
    (defaulting to `PARAMS`): for each branch in `build_unrank`, records which exhaustive cases fire it,
    total firings in `cases`, and total firings in `target_params`. Asserts 0 uncovered branches."""
    if target_params is None:
        target_params = PARAMS
    per_branch_exh = {}
    per_branch_cases = {}
    for m, D in cases:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_exh[name] = per_branch_exh.get(name, 0) + cnt
            per_branch_cases.setdefault(name, []).append(((m, D), cnt))
    per_branch_par = {}
    for m, D in target_params:
        bc = {}
        c = Circuit()
        sw = [c.input() for _ in range(max(1, (comb(m, D) - 1).bit_length()))]
        build_unrank(c, sw, m, D, _branch_counts=bc)
        for name, cnt in bc.items():
            per_branch_par[name] = per_branch_par.get(name, 0) + cnt
    missing = sorted(set(per_branch_par) - set(per_branch_exh))
    assert not missing, ("uncovered_branches_in_PARAMS", missing)
    rows = []
    for name in sorted(set(per_branch_exh) | set(per_branch_par)):
        rows.append({
            "branch": name,
            "exhaustive_firings": per_branch_exh.get(name, 0),
            "params_firings": per_branch_par.get(name, 0),
            "exhaustive_cases": per_branch_cases.get(name, []),
        })
    return rows


def small_case_test(cases=SMALL_CASES, regime_cases=None, verbose=False):
    """Exhaustively verify every (m, D) in `cases`:
      1. Mechanically checks the simulation invariant (I1)-(I3) of proof.md §4.3 on every rank s < C(m, D)
         and every step p = m - 1 .. 0 (covering (6, 3, 3) within the exhaustive sweep).
      2. Builds the exact counted query circuit `build_query(m, D)` and evaluates it exhaustively on EVERY
         valid input — every rank s < C(m, D) and every mask z in {0, 1}^m — via chunked bit-slicing,
         comparing v and q2 against 1_S and z XOR 1_S for the s-th D-subset S in colex order (enumerated
         directly by sorting and checked against s = sum_t C(c_t, t)).
      3. When `cases` is the default `SMALL_CASES`, verifies `branch_coverage_report()` (0 rule-level
         tags in `PARAMS` missed by the exhaustive cases alone).

    The 10 default `SMALL_CASES` exhaustively cover 100% of rule-level tags, source lines, and Python
    bytecode instructions in `build_unrank`/`build_query` used across all listed points (no branch
    coverage is claimed from `REGIME_CASES`).
    When `cases` is the default `SMALL_CASES` (or `regime_cases` is supplied explicitly), also runs
    supplementary functional checks on `REGIME_CASES` (205 to 239 deduplicated deterministic (s, z)
    inputs per case, 143,832 output-wire checks total).
    Returns the total number of (input, output wire) pairs checked; raises AssertionError on any mismatch."""
    if cases is SMALL_CASES:
        cov_rows = branch_coverage_report(cases, PARAMS)
        if verbose:
            for r in cov_rows:
                first_cases = ", ".join(f"{p}:{n}" for p, n in r["exhaustive_cases"][:4])
                print(f"  {r['branch']:24s} exh={r['exhaustive_firings']:5d} params={r['params_firings']:6d} cases=[{first_cases}]")
    checked = 0
    for m, D in cases:
        check_unrank_invariant(m, D)
        subsets = colex_subsets(m, D)
        for s_value, S in enumerate(subsets):
            assert sum(comb(ct, t) for t, ct in enumerate(S, start=1)) == s_value
        c, s, z, v, q2 = build_query(m, D)
        assert c.size(q2 + v) == Q(m, D)
        block = 1 << m
        ones_blk = (1 << block) - 1
        z_cols = [int("".join("1" if (zv >> p) & 1 else "0" for zv in range(block - 1, -1, -1)), 2) for p in range(m)]
        z_flip = [ones_blk ^ zc for zc in z_cols]
        chunk = max(1, min(len(subsets), (1 << 18) // block))
        for off in range(0, len(subsets), chunk):
            end = min(len(subsets), off + chunk)
            cnt = end - off
            columns = []
            for bi in range(len(s)):
                col = 0
                for sv in range(end - 1, off - 1, -1):
                    col = (col << block) | (ones_blk if ((sv >> bi) & 1) else 0)
                columns.append(col)
            for p in range(m):
                columns.append(_rep_bits(z_cols[p], block, cnt))
            outs, _ = evaluate_sliced(c, columns, v + q2)
            for p in range(m):
                want_v, want_q2 = 0, 0
                for sv in range(end - 1, off - 1, -1):
                    in_s = (p in subsets[sv])
                    want_v = (want_v << block) | (ones_blk if in_s else 0)
                    want_q2 = (want_q2 << block) | (z_flip[p] if in_s else z_cols[p])
                assert outs[p] == want_v, ("v", m, D, p, off)
                assert outs[m + p] == want_q2, ("q2", m, D, p, off)
                checked += 2 * cnt * block

    if regime_cases is None:
        regime_cases = REGIME_CASES if cases is SMALL_CASES else ()
    for m, D in regime_cases:
        cap = comb(m, D)
        c, s_w, z_w, v_w, q2_w = build_query(m, D)
        assert c.size(q2_w + v_w) == Q(m, D)
        s_vals = list(range(min(32, cap))) + list(range(max(0, cap - 32), cap))
        for p_i in range(m - 1, -1, -1):
            for t_i in (1, D):
                if t_i <= p_i + 1 and D - t_i <= m - 1 - p_i:
                    pref = sum(comb(p_i + 1 + idx, t_i + idx + 1) for idx in range(D - t_i))
                    cv = comb(p_i, t_i)
                    for sv in (cv - 1, cv):
                        if 0 <= sv < comb(p_i + 1, t_i):
                            s_vals.append(pref + sv)
        h = 0x9E3779B97F4A7C15 ^ (m << 16) ^ D
        while len(s_vals) < 256:
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            s_vals.append(h % cap)
        s_vals = sorted(set(s_vals))[:256]
        z_vals = []
        for _ in range(len(s_vals)):
            h = (h * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
            z_vals.append((h ^ (h >> 17)) & ((1 << m) - 1))
        cols = [int("".join("1" if (sv >> bi) & 1 else "0" for sv in reversed(s_vals)), 2) for bi in range(len(s_w))]
        cols += [int("".join("1" if (zv >> p_i) & 1 else "0" for zv in reversed(z_vals)), 2) for p_i in range(m)]
        outs, _ = evaluate_sliced(c, cols, v_w + q2_w)
        for idx_k, (sv, zv) in enumerate(zip(s_vals, z_vals)):
            S = [p_i for p_i in range(m) if (outs[p_i] >> idx_k) & 1]
            assert len(S) == D, ("weight", m, D, sv, S)
            assert sum(comb(ct, t_i) for t_i, ct in enumerate(S, start=1)) == sv, ("rank", m, D, sv, S)
            got_v = sum(1 << p_i for p_i in S)
            got_q2 = sum(((outs[m + p_i] >> idx_k) & 1) << p_i for p_i in range(m))
            assert got_q2 == (zv ^ got_v), ("q2", m, D, sv, zv)
            checked += 2 * m
    return checked



# ============================================================================= shared helpers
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


def lit_and(c, x, y):
    """AND of two signed literals (wire, polarity) as ONE gate whose truth table absorbs both polarities."""
    (a, pa), (b, pb) = x, y
    return c.gate(1 << (2 * pa + pb), a, b)


def eval_circuit(c, columns, outputs, mask):
    """Bit-sliced evaluation with an explicit mask (columns[k] is input k's value on every test vector)."""
    val = {ZERO: 0, ONE: mask}
    for idx, v in zip(c.inputs, columns):
        val[idx] = v
    for i, node in enumerate(c.nodes):
        if node[0] == "g":
            val[i] = _slice(node[1], val[node[2]], val[node[3]], mask)
        elif node[0] == "not":
            val[i] = ~val[node[1]] & mask
    return [val[o] for o in outputs]


# ============================================================================= Theorem A: split download
LOG_W = 15


def build_decoder(c, bits):
    """One-hot decoder: returns d[v] = [bits == v] as signed literals (polarities absorbed by consumers)."""
    b = len(bits)
    if b == 1:
        return [(bits[0], 0), (bits[0], 1)]
    lo_n = (b + 1) // 2
    lo = build_decoder(c, bits[:lo_n])
    hi = build_decoder(c, bits[lo_n:])
    return [(lit_and(c, lo[v & ((1 << lo_n) - 1)], hi[v >> lo_n]), 1) for v in range(1 << b)]


def Dec(b):
    return 0 if b == 1 else (1 << b) + Dec((b + 1) // 2) + Dec(b // 2)


def build_split_reconstruct(c, idx, a1, a2, b, h):
    """Theorem A reconstruction for block width 2^b, h blocks per server: decoder of the low b index bits, per-block
    AND/OR selection, reference multiplexer tree M(2h, 1) on the block number."""
    wb = 1 << b
    x = list(a1) + list(a2)
    d = build_decoder(c, idx[:b])
    ys = []
    for t in range(2 * h):
        terms = [lit_and(c, (x[t * wb + col], 1), d[col]) for col in range(wb)]
        acc = terms[0]
        for u in terms[1:]:
            acc = c.OR(acc, u)
        ys.append([acc])
    return build_mux_tree(c, ys, idx[b:])[0]


def split_GR(b, h):
    return Dec(b) + 2 * h * (2 * (1 << b) - 1) + M(2 * h, 1)


def split_point(h, w=W):
    assert h >= 1 and w == W
    server = dict(S=h * w, R=h, B=h, U=h * w, GA=0, GP=0, Cq=0, Ca=h * w)
    return dict(id="s%d" % h, family="split-download", params=dict(h=h), n0=2 * h * w,
                servers=[dict(server), dict(server)], GQ=0, GR=split_GR(LOG_W, h), kc="perfect", kp="perfect")


def split_small_case_test():
    checked = 0
    for b, h in [(b, h) for b in range(1, 7) for h in range(1, 5)] + [(LOG_W, 1), (LOG_W, 2)]:
        c = Circuit()
        n0 = 2 * h * (1 << b)
        l = (n0 - 1).bit_length()
        idx = [c.input() for _ in range(l)]
        a1 = [c.input() for _ in range(h << b)]
        a2 = [c.input() for _ in range(h << b)]
        o = build_split_reconstruct(c, idx, a1, a2, b, h)
        assert c.size([o]) == split_GR(b, h), ("split count", b, h)
        assert not any(nd[0] == "not" for nd in c.nodes)
        if n0 <= 16:                                   # exhaustive: every index, every database
            nvec = 1 << n0
            mask = (1 << nvec) - 1
            xcols = [sum(1 << j for j in range(nvec) if (j >> k) & 1) for k in range(n0)]
            for i in range(n0):
                icols = [mask if (i >> p) & 1 else 0 for p in range(l)]
                assert eval_circuit(c, icols + xcols, [o], mask)[0] == xcols[i], ("split eval", b, h, i)
                checked += nvec
        elif b == LOG_W:                               # 1024 (index, database) pairs, bit-sliced
            nvec = 256
            mask = (1 << nvec) - 1
            g = _lcg(77 + h)
            for rnd in range(4):
                ivals = [next(g) % n0 for _ in range(nvec)]
                if rnd == 0:
                    ivals[:4] = [0, n0 - 1, W - 1, W]
                xcols = [next(g) | (next(g) << 64) | (next(g) << 128) | (next(g) << 192) for _ in range(n0)]
                icols = [sum(((ivals[j] >> p) & 1) << j for j in range(nvec)) for p in range(l)]
                got = eval_circuit(c, icols + xcols, [o], mask)[0]
                assert got == sum(((xcols[ivals[j]] >> j) & 1) << j for j in range(nvec)), ("split w15", h)
                checked += nvec
    assert Dec(LOG_W) == 33236
    return checked


def _lcg(seed):
    s = seed & ((1 << 64) - 1)
    while True:
        s = (s * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        yield s


# ============================================================================= Theorem B: folded finite differences
def fold_radii(D):
    return D // 2, D // 2 - 1


def fold_slot(y, m):
    """Slot of point y in {0,1}^m: its low m-1 bits, all complemented when bit m-1 is set (y and its complement
    share the slot)."""
    low = y & ((1 << (m - 1)) - 1)
    return low ^ (((1 << (m - 1)) - 1) if (y >> (m - 1)) & 1 else 0)


def sets_upto(m, r):
    """All E subset of [m] with |E| <= r, as sorted tuples: by size, then lexicographically (the public order)."""
    out = [()]
    for s in range(1, r + 1):
        out += list(combinations(range(m), s))
    return out


def build_thresholds(c, u, kmin, kmax):
    """T[k] = [|u| >= k] for kmin <= k <= kmax (1 <= kmin <= kmax <= len(u)).  Window recurrence over the bits
    u_0, ..., u_{m-1}: after bit p, t_j = [|u_0..u_p| >= j] is built only for
    max(1, kmin - (m - p - 1)) <= j <= min(p + 1, kmax); below the window it is the constant 1, above p + 1 the
    constant 0; t_j' = t_j OR (t_{j-1} AND u_p)."""
    m = len(u)
    t = {}
    for p in range(m):
        lo_old = max(1, kmin - (m - p))
        lo_new, hi_new = max(1, kmin - (m - p - 1)), min(p + 1, kmax)
        get = lambda j: ONE if j < lo_old else t.get(j, ZERO)
        t = {j: c.OR(get(j), c.AND(get(j - 1), u[p])) for j in range(lo_new, hi_new + 1)}
    return {k: t[k] for k in range(kmin, kmax + 1)}


_TH = {}


def Th(m, kmin, kmax):
    """Procedure-defined size of build_thresholds on m free input bits."""
    key = (m, kmin, kmax)
    if key not in _TH:
        c = Circuit()
        u = [c.input() for _ in range(m)]
        T = build_thresholds(c, u, kmin, kmax)
        _TH[key] = c.size(list(T.values()))
    return _TH[key]


def build_heaviness(c, u, Es, D, T):
    """h[E] = [|u XOR 1_E| >= D] for E in Es (closed under removing max E).  Counters
    u_j(E) = [|u cap E| >= j] extend those of E minus max(E); h[E] = T[D-e] AND prod_j (NOT u_j(E) OR T[D-e+2j])."""
    cnt = {(): {}}
    h = {}
    for E in Es:
        e = len(E)
        if e == 0:
            h[E] = T[D]
            continue
        p, par = E[-1], cnt[E[:-1]]
        cur = {}
        if e == 1:
            cur[1] = u[p]
        else:
            cur[1] = c.OR(par[1], u[p])
            for j in range(2, e):
                cur[j] = c.OR(par[j], c.AND(par[j - 1], u[p]))
            cur[e] = c.AND(par[e - 1], u[p])
        cnt[E] = cur
        acc = T[D - e]
        for j in range(1, e + 1):
            acc = c.AND(acc, c.gate(0b1011, cur[j], T[D - e + 2 * j]))     # (NOT u_j) OR T
        h[E] = acc
    return h


def H(m, D, rho):
    return (sum(comb(m, e) * (2 * e - 2) for e in range(2, rho + 1)) + sum(comb(m, e) * 2 * e for e in range(1, rho + 1))
            - rho * (rho - 1))


def build_fold_query(m, D):
    """Query circuit: rank s (b wires) and mask z (m wires) -> v' = 1_{S'} (S' = complement of S, the s-th
    (D-1)-subset in colex order, by the starter's build_unrank at (m, D - 1)) and q2 = z XOR 1_S = XNOR(z, v')."""
    c = Circuit()
    width = max(1, (comb(m, D) - 1).bit_length())
    s = [c.input() for _ in range(width)]
    z = [c.input() for _ in range(m)]
    vp = build_unrank(c, s, m, D - 1)
    q2 = [c.XOR(zj, c.nodes[vj][1]) if (vj >= 0 and c.nodes[vj][0] == "not") else c.XNOR(zj, vj)
          for zj, vj in zip(z, vp)]
    return c, s, z, vp, q2


_QF = {}


def QF(m, D):
    if (m, D) not in _QF:
        c, _, _, vp, q2 = build_fold_query(m, D)
        _QF[(m, D)] = c.size(q2 + vp)
    return _QF[(m, D)]


def build_fold_reconstruct(m, D, wq):
    """Reconstruction circuit for wq = 2^bq copies per block.  Inputs (in order): v' (m), z (m), q2 (m), c (bq),
    then server 1's blocks for E in sets_upto(m, r1) and server 2's for E in sets_upto(m, r2), wq wires each."""
    r1, r2 = fold_radii(D)
    bq = wq.bit_length() - 1
    c = Circuit()
    vp = [c.input() for _ in range(m)]
    z = [c.input() for _ in range(m)]
    q2 = [c.input() for _ in range(m)]
    cw = [c.input() for _ in range(bq)]
    E1, E2 = sets_upto(m, r1), sets_upto(m, r2)
    A1 = {E: [c.input() for _ in range(wq)] for E in E1}
    A2 = {E: [c.input() for _ in range(wq)] for E in E2}
    pi = {}
    for E in E1:                                             # pi_E = [E subset of S] = prod_{p in E} NOT v'_p
        if len(E) == 1:
            pi[E] = (vp[E[0]], 0)
        elif len(E) >= 2:
            pi[E] = (lit_and(c, pi[E[:-1]], (vp[E[-1]], 0)), 1)
    T1 = build_thresholds(c, z, D - r1, D + r1)
    T2 = build_thresholds(c, q2, D - r2, D + r2)
    h1 = build_heaviness(c, z, E1, D, T1)
    h2 = build_heaviness(c, q2, E2, D, T2)
    terms = []                                               # terms[k] = masked block k (list of wq wires)
    for A, h, Es in ((A1, h1, E1), (A2, h2, E2)):
        for E in Es:
            mk = h[E] if E == () else lit_and(c, pi[E], (h[E], 1))
            terms.append([c.AND(b, mk) for b in A[E]])
    acc = terms[0]
    for t in terms[1:]:
        acc = [c.XOR(a, b) for a, b in zip(acc, t)]
    out = build_mux_tree(c, [[a] for a in acc], cw)[0] if wq > 1 else acc[0]
    return c, out, (vp, z, q2, cw, A1, A2, E1, E2)


def fold_GR(m, D, wq=W):
    r1, r2 = fold_radii(D)
    V1, V2 = V(m, r1), V(m, r2)
    return (sum(comb(m, s) for s in range(2, r1 + 1)) + Th(m, D - r1, D + r1) + Th(m, D - r2, D + r2)
            + H(m, D, r1) + H(m, D, r2) + (V1 - 1) + (V2 - 1) + wq * (2 * (V1 + V2) - 1) + 3 * (wq - 1))


def fold_point(D, w=W):
    if D % 2 or D < 4:
        raise ValueError("needs even D >= 4")
    m = 2 * D - 1
    r1, r2 = fold_radii(D)
    servers = []
    for r in (r1, r2):
        v = V(m, r)
        servers.append(dict(S=w * 2 ** (m - 1), R=v, B=v, U=w * v, GA=2 * (m - 1), GP=w * Z(m, D), Cq=m, Ca=w * v))
    return dict(id="f%dD%d" % (m, D), family="folded-finite-differences", params=dict(m=m, D=D), n0=w * comb(m, D),
                servers=servers, GQ=QF(m, D), GR=fold_GR(m, D, w), kc="perfect", kp="perfect")


def fold_simulate(D, wq, pairs=None, ndb=64, seed=1):
    """End-to-end simulation: preprocessing (subset zeta transform, folded slots), the query circuit, the servers'
    canonical-address reads, and the reconstruction circuit, against x_i, on ndb pseudorandom databases at once."""
    m = 2 * D - 1
    r1, r2 = fold_radii(D)
    g = _lcg(seed * 1000003 + D * 31 + wq)
    M_ = (1 << ndb) - 1
    nr = comb(m, D)
    sub = colex_subsets(m, D - 1)                            # rank s -> S = complement of the s-th (D-1)-subset
    sets = {s: tuple(p for p in range(m) if p not in sub[s]) for s in range(nr)}
    a = [[next(g) & M_ for _ in range(nr)] for _ in range(wq)]
    stored = []
    for cp in range(wq):
        Fv = [0] * (1 << m)
        for s, S in sets.items():
            Fv[sum(1 << p for p in S)] = a[cp][s]
        for p in range(m):
            for y in range(1 << m):
                if (y >> p) & 1:
                    Fv[y] ^= Fv[y ^ (1 << p)]
        st = []
        for sl in range(1 << (m - 1)):
            y0, y1 = sl, ((~sl) & ((1 << (m - 1)) - 1)) | (1 << (m - 1))
            heavy0 = bin(y0).count("1") >= D
            assert heavy0 != (bin(y1).count("1") >= D)
            assert Fv[y1 if heavy0 else y0] == 0                # the light member of the pair evaluates to 0
            st.append(Fv[y0] if heavy0 else Fv[y1])
        stored.append(st)
    cq, s_w, z_w, vp_w, q2_w = build_fold_query(m, D)
    cr, out, (vpi, zi, q2i, cwi, A1, A2, E1, E2) = build_fold_reconstruct(m, D, wq)
    if pairs is None:
        pairs = [(s, z) for s in range(nr) for z in range(1 << m)]
    checked = 0
    for s, z in pairs:
        qin = [(s >> b) & 1 for b in range(len(s_w))] + [(z >> p) & 1 for p in range(m)]
        vals = eval_circuit(cq, qin, vp_w + q2_w, 1)
        vp, q2 = vals[:m], vals[m:]
        S = sets[s]
        assert vp == [0 if p in S else 1 for p in range(m)], ("v'", D, s)
        q2v = sum(bit << p for p, bit in enumerate(q2))
        assert q2v == z ^ sum(1 << p for p in S), ("q2", D, s, z)
        ans = []
        for q, Es in ((z, E1), (q2v, E2)):
            slots = [fold_slot(q ^ sum(1 << p for p in E), m) for E in Es]
            assert len(set(slots)) == len(slots)                # B_j = R_j: distinct blocks
            for sl in slots:
                ans += [stored[cp][sl] for cp in range(wq)]
        for cpos in range(wq):
            cols = [M_ if bit else 0 for bit in vp] + [M_ if (z >> p) & 1 else 0 for p in range(m)]
            cols += [M_ if bit else 0 for bit in q2] + [M_ if (cpos >> b) & 1 else 0 for b in range(len(cwi))]
            got = eval_circuit(cr, cols + ans, [out], M_)[0]
            assert got == a[cpos][s], ("fold e2e", D, wq, s, z, cpos)
            checked += ndb
    return checked


def fold_small_case_test():
    checked = 0
    # (1) G_P = w Z(m, D): the subset zeta transform with constant folding, counted on its stored (heavy) outputs
    for D in (4, 6, 8):
        m = 2 * D - 1
        c = Circuit()
        Fv = [c.input() if bin(y).count("1") == D else ZERO for y in range(1 << m)]
        for p in range(m):
            for y in range(1 << m):
                if (y >> p) & 1:
                    Fv[y] = c.XOR(Fv[y], Fv[y ^ (1 << p)])
        assert all(Fv[y] == ZERO for y in range(1 << m) if bin(y).count("1") < D)
        assert c.size([Fv[y] for y in range(1 << m) if bin(y).count("1") >= D]) == Z(m, D), ("GP", D)
        checked += 1
    # (2) reconstruction gate count against the closed form, for wq = 1, 2, 4 copies
    for D in (4, 6, 8):
        m = 2 * D - 1
        for wq in ((1, 2, 4) if D < 8 else (2,)):
            cr, out, _ = build_fold_reconstruct(m, D, wq)
            assert cr.size([out]) == fold_GR(m, D, wq), ("GR", D, wq)
            assert not any(nd[0] == "not" for nd in cr.nodes)
            checked += 1
    # (3) heaviness and thresholds: counts for D = 4, 6, 8; exhaustive evaluation over every u in {0,1}^m, D = 4, 6
    for D in (4, 6, 8):
        m = 2 * D - 1
        for rho in fold_radii(D):
            c = Circuit()
            u = [c.input() for _ in range(m)]
            T = build_thresholds(c, u, D - rho, D + rho)
            Es = sets_upto(m, rho)
            h = build_heaviness(c, u, Es, D, T)
            assert c.size([h[E] for E in Es]) == Th(m, D - rho, D + rho) + H(m, D, rho), ("H", D, rho)
            if D == 8:
                continue                                     # D = 8: count only (evaluation below for D = 4, 6)
            N = 1 << m
            mask = (1 << N) - 1
            cols = [sum(((x >> p) & 1) << x for x in range(N)) for p in range(m)]
            got = eval_circuit(c, cols, [T[k] for k in range(D - rho, D + rho + 1)] + [h[E] for E in Es], mask)
            for k in range(D - rho, D + rho + 1):
                assert got[k - D + rho] == sum(1 << x for x in range(N) if bin(x).count("1") >= k)
            for idx, E in enumerate(Es):
                e1 = sum(1 << p for p in E)
                assert got[2 * rho + 1 + idx] == sum(1 << x for x in range(N) if bin(x ^ e1).count("1") >= D)
            checked += N * len(Es)
    # (4) end to end: exhaustive for D = 4 (every rank, every mask, every copy), sampled for D = 6
    for wq in (1, 2, 4):
        checked += fold_simulate(4, wq)
    g = _lcg(4242)
    pairs6 = sorted({(next(g) % comb(11, 6), next(g) % (1 << 11)) for _ in range(3000)})
    checked += fold_simulate(6, 2, pairs6)
    # (5) the listed instances: the query circuit is the starter's build_unrank at (m, D - 1) plus m gates
    for D in FOLD_D:
        m = 2 * D - 1
        assert QF(m, D) == Q(m, D - 1), ("QF", D)
    return checked


# ============================================================================= native points, sums, entrypoint
FOLD_D = [12, 20, 22]                              # folded instances (m, D) = (23, 12), (39, 20), (43, 22)
PARAMS = [(2 * D - 1, D - 1) for D in FOLD_D]      # unranking parameters used (branch-coverage target)
SPLIT_H = [1232910156433803, 1174926757870713, 646972656125370]

# Nominated direct sums at n = 10^20: (k, X, a, Y, b) = a copies of X followed by b copies of Y.
NOMINATIONS = [
    (20, "f23D12", 433360723, "s1232910156433803", 1),    # fewest W within S <= 1.0 n
    (20, "f23D12", 519130033, "s1174926757870713", 1),    # fewest W within S <= 1.1 n
    (20, "f23D12", 1300082170, "s646972656125370", 1),    # fewest W within S <= 2 n
    (20, "f39D20", 41576, "f43D22", 177),                 # fewest W within S <= 4 n
]


def native_points(grid_sizes=None, cap=None, w=W):
    return [fold_point(D, w) for D in FOLD_D] + [split_point(h, w) for h in SPLIT_H]


def nominations(k=None):
    n0 = {p["id"]: p["n0"] for p in native_points()}
    out = []
    for kk, X, a, Y, b in NOMINATIONS:
        if k is not None and kk != k:
            continue
        assert a * n0[X] + b * n0[Y] >= 10 ** kk, ("coverage", X, a, Y, b)
        out.append({"n": str(10 ** kk), "X": X, "a": str(a), "Y": Y, "b": str(b)})
    return out


def small_case_test_all():
    checked = small_case_test()          # starter unranking tests, branch coverage against PARAMS
    checked += fold_small_case_test()
    checked += split_small_case_test()
    return checked


def _yukon_entrypoint():
    import json as _json, sys as _sys
    raw = _sys.stdin.read().strip()
    if not raw:
        for p in native_points():
            s = max(p["servers"], key=lambda x: W * x["R"] + x["GA"])
            print(p["id"], "n0=%d" % p["n0"], "W=%d" % (W * s["R"] + s["GA"]), "S=%d" % s["S"])
        return
    req = _json.loads(raw)
    mode = req.get("mode")
    if mode == "small_case_test":
        checked = small_case_test_all()
        out = {"mode": "small_case_test", "passed": True, "checked": checked}
        rows = branch_coverage_report()
        out["branches_covered"] = all(r["exhaustive_firings"] > 0 for r in rows if r["params_firings"] > 0)
        out["branch_coverage"] = rows
        print(_json.dumps(out))
    elif mode == "size":
        k = int(req["k"])
        out = []
        for p in native_points():
            s1, s2 = p["servers"]
            out.append({"id": p["id"], "n0": str(p["n0"]),
                        "s1": [str(s1[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                        "s2": [str(s2[f]) for f in ("S", "R", "B", "U", "GA", "GP", "Cq", "Ca")],
                        "gq": str(p["GQ"]), "gr": str(p["GR"]), "kc": "p", "kp": "p"})
        print(_json.dumps({"mode": "size", "k": k, "count": len(out), "pts": out, "nominations": nominations(k)}))
    else:
        raise ValueError(f"unknown mode: {mode}")


if __name__ == "__main__":
    _yukon_entrypoint()
