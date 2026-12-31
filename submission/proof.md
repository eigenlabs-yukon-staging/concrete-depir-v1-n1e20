# Split download: the minimum-storage two-server scheme

> Written against `rules.md` revision 6.4, sections 2 to 8. One theorem, one native point (`n0 = 10^20`), no
> nominated direct sums. Every quantity below is exact (no upper bounds are used). `costs.py` evaluates the
> theorem's expressions and builds the client's reconstruction circuit to confirm its gate count.

Notation. `w = 32768 = 2^15` (one block). Bits of the database are `x_0, …, x_{n0−1}`. For an index `i` we write
`c = i mod w` (its low 15 bits) and `t = ⌊i / w⌋` (its remaining bits). Because `w` is a power of two, both are
wiring. `M(k, b) = 3(k − 1)b` is the reference multiplexer tree of `reference_circuits.py` (rules §5).

## 0. The theorem

**Theorem.** Let `h ≥ 1` be an integer and `n0 = 2·h·w`. There is a two-server PIR scheme for databases of
`n0` bits, with perfect correctness and perfect one-server privacy (`ε_c = ε_p = 0`), whose circuits have, for each
server `j ∈ {1, 2}`,

| Quantity | Value |
|---|---|
| `S_j` (bits stored) | `h·w` |
| `R_j` (read nodes) | `h` |
| `B_j` (distinct blocks read) | `h` |
| `U_j` (distinct stored bits used) | `h·w` |
| `G_A,j` (answer gates) | `0` |
| `G_P,j` (preprocessing gates) | `0` |
| `C_q,j` (query bits) | `0` |
| `C_a,j` (answer bits) | `h·w` |

and, for the client,

    G_Q = 0,
    G_R = Dec(15) + 2h·(2w − 1) + M(2h, 1) = 33236 + 2h·(2w − 1) + 3·(2h − 1) = 131076·h + 33233,

where `Dec(b)` is the number of gates of the `b`-bit one-hot decoder of §4.3:
`Dec(1) = 0` and `Dec(b) = 2^b + Dec(⌈b/2⌉) + Dec(⌊b/2⌋)` for `b ≥ 2`, so that
`Dec(2) = 4, Dec(3) = 12, Dec(4) = 24, Dec(7) = 164, Dec(8) = 304, Dec(15) = 32768 + 304 + 164 = 33236`.

Hence the scored costs (both servers have the same numbers) are

    W = w·h,   S = h·w,   C = h·w,   L = 131076·h + 33233,   P = h·w,

that is `W = S = C = P = n0/2`. The theorem holds for every integer `h ≥ 1`; nothing else is assumed.

**Listed native point** (`costs.py`, `PARAMS`): `h = 10^20 / (2w) = 1,525,878,906,250,000`, so `n0 = 10^20`
exactly and the point serves `n = 10^20` with the identity padding conversion (rules §5.1, `n_X = n`):

| Cost | Value |
|---|---|
| `W` | `50,000,000,000,000,000,000` (`= 32768 · 1,525,878,906,250,000`) |
| `S` | `50,000,000,000,000,000,000` |
| `C` | `50,000,000,000,000,000,000` |
| `L` | `200,006,103,515,625,033,233` (`= 131076 · 1,525,878,906,250,000 + 33233`) |
| `P` | `50,000,000,000,000,000,000` |

Per server: `S = U = C_a = 5·10^19`, `R = B = 1,525,878,906,250,000`, `G_A = G_P = C_q = 0`; client
`G_Q = 0`, `G_R = 200,006,103,515,625,033,233`; `kc = kp = perfect`. The storage `S = n/2 = ⌈n/2⌉` is the floor of
rules §4.3, so the candidate satisfies `⌈n/2⌉ ≤ S ≤ max(1000n, 10^14)`.

## 1. The scheme

**Preprocessing (both servers, different contents).** Server 1 keeps the first half of the database and server 2
the second half, unchanged:

    DS_1 = (x_0, x_1, …, x_{hw−1}),        DS_2 = (x_{hw}, x_{hw+1}, …, x_{2hw−1}).

**Layout.** Bit position `p` of `DS_j` holds `x_{(j−1)hw + p}`. Block `u ∈ [0, h)` of `DS_j` is positions
`[u·w, (u+1)·w)`, i.e. database bits `x_{(j−1)hw + uw}, …, x_{(j−1)hw + uw + w − 1}`; it is the database's block
number `(j−1)h + u`. `S_j = h·w` is a multiple of `w`, so there is no partial block, no alignment gap and no
unused tail. Server 1's preprocessing circuit outputs its first `hw` input wires and server 2's its last `hw` input
wires: wiring only, `G_P,j = 0`, and the preprocessing cost is `S_j + G_P,j = h·w`.

**Query.** The client sends nothing: `q_1` and `q_2` are the empty string (`C_q,j = 0`). The query circuit has no
gates and uses no coins (`G_Q = 0`). It keeps `i` as its state.

**Answer.** Server `j` has `h` read nodes; read node `u` (`u = 0, …, h−1`) has the empty offset vector and the
constant base `u`, i.e. it reads block `u` (rules §3 allows reads at constant addresses). Its answer `a_j` is the
concatenation of the outputs of read nodes `0, …, h−1` in this order: `a_j = DS_j`, `C_a,j = h·w` bits, and the
answer circuit has no gates (`G_A,j = 0`).

**Reconstruction.** The client forms `y = a_1 ‖ a_2` (wiring); by the layout `y = x`, block `t` of `y` being database
block `t`. It outputs `y_i = x_i` by the selection circuit of §4.3: a decoder of `c`, one AND/OR selection per block
choosing bit `c` of that block, and the reference multiplexer tree `M(2h, 1)` choosing block `t`.

## 2. Correctness

For every database `x` and index `i < n0`: by the layout and the answer circuits, `a_1 = (x_0, …, x_{hw−1})` and
`a_2 = (x_{hw}, …, x_{2hw−1})`, so `y = a_1 ‖ a_2 = x`. The selection circuit outputs `y_i` (§4.3, Lemma). Hence
the output is `x_i` on every execution: there are no coins at all, and the correctness error is exactly `0`
(declared `perfect`).

## 3. Privacy

Server `j`'s view is its structure `DS_j` (a fixed function of `x`), its coins (none), its query (the empty
string, for every index), the blocks it reads (always blocks `0, …, h−1`) and its answer (`DS_j`). None of these
depends on `i`, so for every database and every two indices `i, i'` the views are identical, and the statistical
distance is exactly `0` (declared `perfect`). Equivalently (rules §7), the two query distributions are both the
point mass on the empty string.

## 4. Circuits and exact gate counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free (rules §3).

### 4.1 Preprocessing: `G_P,j = 0`

Wiring only (§1). Every stored bit is read by the answer circuit and is an answer output (§4.2), so no stored bit is
padding (rules §5 kind 1); `U_j = S_j`.

### 4.2 Answer: `G_A,j = 0`, `R_j = B_j = h`, `U_j = h·w`

There are exactly `h` read nodes, at the `h` distinct constant addresses `0, …, h−1`, all in `[0, ⌈S_j/w⌉) =
[0, h)`. So `R_j = h`, the distinct blocks read are `B_j = h` on every execution (no two read nodes share an address,
so there is no static duplicate read, rules §5 kind 4), and every one of the `h·w` stored positions is a read-node
output wire that is an answer output, so `U_j = h·w`. The answer is the concatenation of the read outputs (wiring),
`G_A,j = 0`, and `W_j = w·R_j + G_A,j = w·h`.

### 4.3 Reconstruction: `G_R = Dec(15) + 2h·(2w − 1) + 3·(2h − 1)`

The circuit's inputs are the index wires `i_0, …, i_{ℓ−1}` (`ℓ = ⌈log₂ n0⌉ = 15 + ⌈log₂(2h)⌉`), the `hw` wires of
`a_1` and the `hw` wires of `a_2`; `y = a_1 ‖ a_2`, with `y_{tw + c}` the bit `c` of block `t`, `t ∈ [0, 2h)`.
Internally every literal is a signed wire `(wire, polarity)`; a negation is always absorbed into the 4-bit truth
table of the two-input gate that consumes it, so the circuit contains no NOT gate.

1. **Decoder of `c`** (`build_decoder`, `Dec(15)` gates). For a list of `b` index bits it returns the `2^b` signed
   literals `d_v = [bits = v]`, `v ∈ [0, 2^b)`. For `b = 1` these are the literals `(bit, 0)` and `(bit, 1)`, with no
   gate. For `b ≥ 2` it decodes the low `⌈b/2⌉` bits and the high `⌊b/2⌋` bits recursively and outputs
   `d_v = d^lo_{v mod 2^⌈b/2⌉} ∧ d^hi_{⌊v / 2^⌈b/2⌉⌋}`, one gate per `v` (its table absorbs the polarities of
   literal inputs), `2^b` gates at that level. The `2^b` gates at a level compute `2^b` distinct minterms, so no two
   coincide, and none is constant. This gives `Dec(1) = 0`, `Dec(b) = 2^b + Dec(⌈b/2⌉) + Dec(⌊b/2⌋)`. The decoder is
   applied to `c = (i_0, …, i_14)`: `15 → (8, 7)`, `8 → (4, 4)`, `7 → (4, 3)`, `4 → (2, 2)`, `3 → (2, 1)`,
   `2 → (1, 1)`, so `Dec(15) = 2^15 + Dec(8) + Dec(7) = 32768 + 304 + 164 = 33236`.
2. **Bit selection within each block** (`2h·(2w − 1)` gates). For each block `t ∈ [0, 2h)`: `w` gates
   `e_{t,c'} = y_{tw + c'} ∧ d_{c'}` (`c' ∈ [0, w)`; for `b = 15` every `d_{c'}` is a gate output, so these are plain
   ANDs), and a chain of `w − 1` OR gates `s_t = e_{t,0} ∨ e_{t,1} ∨ … ∨ e_{t,w−1}`. Since exactly one `d_{c'}` is `1`
   (the one with `c' = c`), `s_t = y_{tw + c}`. Per block `2w − 1` gates; all `2h·w` AND gates have distinct input
   pairs (distinct `y` wires) and all OR gates have distinct inputs, so none merge.
3. **Block selection** (`M(2h, 1) = 3·(2h − 1)` gates). The reference multiplexer tree `build_mux_tree` of
   `reference_circuits.py` selects `s_t` among `s_0, …, s_{2h−1}` using the index wires `t = (i_15, …, i_{ℓ−1})`;
   `t < 2h` for every valid index `i < n0`, so its output is `s_t` (rules §5: on `t < k` the output is specified).
   It is charged at its exact reference size `3(k − 1)·1` with `k = 2h` (for `h = 1` it is one 3-gate multiplexer).

**Lemma.** The output equals `y_i = x_i` for every index `i < n0` and every pair of answers.

*Proof.* By step 1, `d_{c'} = [c' = c]`. By step 2, `s_t = ⋁_{c'} (y_{tw+c'} ∧ [c' = c]) = y_{tw + c}` for every
`t`. By step 3, the output is `s_t = y_{tw + c} = y_i`. ∎

**Count.** `G_R = Dec(15) + 2h·(2w − 1) + 3·(2h − 1) = 33236 + 131070·h + 6h − 3 = 131076·h + 33233`. The query
circuit is empty, so `L = G_Q + G_R = 131076·h + 33233`.

**No removable gate (rules §5 kind 3).** Every decoder gate feeds a step-2 AND; every step-2 AND feeds its block's OR
chain; every OR feeds the next OR or the multiplexer tree, which feeds the output. No gate is constant on all
executions and none equals another existing wire or its negation on all executions: an AND `y_{tw+c'} ∧ d_{c'}`
differs from `y_{tw+c'}` when `c ≠ c'` and `y_{tw+c'} = 1`, and from `d_{c'}` when `c = c'` and `y_{tw+c'} = 0`, and
replacing any decoder, AND or OR gate by a constant or another wire changes the output for a suitable index and pair
of answers (the output reads exactly the selected answer bit). There are no NOT gates (all negations are absorbed),
no dead gates, and no gate whose effect cancels. As a mechanical sanity check (not a substitute for this argument),
the shipped scanner `checkers/odc_scan.py` (`scan_circuit_odc`, all index values and all answer bits enumerated as
free inputs) reports `0` constant-replaceable, `0` wire-replaceable and `0` absorbable-NOT gates on the
`build_reconstruct` circuits for `(b, h) = (1, 1), (1, 2), (1, 3), (2, 1)` (`9, 21, 33, 21` gates).

**No padding of messages (rules §5 kind 2).** Queries are empty. Every answer bit is the input of a step-2 AND gate of
the client, which changes the output for the index that selects it; no answer bit is ignored on every execution,
and no two answer bits are equal on every execution (they are distinct database bits, and the database is
arbitrary). No subcircuit adds error or leakage (kind 5); the scheme has no coins.

### 4.4 Small-case test and code (rules §8.5)

`G_R` is stated as the closed form above; nevertheless `costs.py` builds the reconstruction circuit with the same
procedure `build_reconstruct(c, idx, a1, a2, b, h)` for a general block width `2^b` (the theorem uses `b = 15`) and,
inside `small_case_test()`:

1. checks the built gate count against `Dec(b) + 2h·(2^{b+1} − 1) + 3·(2h − 1)` for all `b = 1..6`, `h = 1..4`, and
   for the real width `b = 15` with `h = 1, 2, 3` (`131076h + 33233 = 164309, 295385, 426461`), and checks
   that no NOT node is built;
2. evaluates the circuit **exhaustively** — every index `i < n0` and every database `x ∈ {0,1}^{n0}` — for every
   `(b, h)` with `n0 = 2h·2^b ≤ 16`, against `x_i`, and also simulates the full protocol (preprocessing, empty
   queries, constant-address reads, reconstruction) on every database for those cases;
3. evaluates the real-width circuits (`b = 15`, `h = 1, 2`) on `2048` (index, database) pairs each, bit-sliced,
   including the indices `0`, `n0 − 1` and both ends of every block, against `x_i`.

`point(h)` evaluates exactly the theorem's expressions; `native_points()` lists the single point `h =
1,525,878,906,250,000`. The stdin entrypoint prints `{"mode": "small_case_test", "passed": true, …}` and, for
`{"mode": "size", "k": 20}`, the native point as decimal strings in the `depir_point` checker format. The run takes
about 7 seconds.

## 5. The cost theorem (summary)

Collecting §4: per server `S_j = h·w`, `R_j = B_j = h`, `U_j = h·w`, `G_A,j = 0`, `G_P,j = 0`, `C_q,j = 0`,
`C_a,j = h·w`; client `G_Q = 0`, `G_R = 131076·h + 33233`; perfect correctness and perfect privacy. The servers'
numbers are equal, so each maximum in the scored costs is that common value:

    W = 32768·h,  S = 32768·h,  C = 32768·h,  L = 131076·h + 33233,  P = 32768·h.

At `h = 1,525,878,906,250,000`: `(W, S, C, L, P) = (5·10^19, 5·10^19, 5·10^19, 200006103515625033233, 5·10^19)`.

## 6. Native points and conversions

One native point, `n0 = 10^20 = n`, used at `n = 10^20` via the identity case of the padding conversion
(rules §5.1, `n_X ≥ n`, same per-server values and errors). No direct sums are nominated. (At other grid sizes the
same theorem gives `n0 = 2hw` for any `h ≥ 1`; only the `10^20` point is listed here.)

## 7. Relation to published work, and what is new

- This is the folklore "trivial" PIR distributed over two servers: each server holds and returns a disjoint half of
  the database, the client asks nothing, and privacy is perfect because no message depends on the index. Its
  per-server storage `n/2` meets the information-theoretic floor `S_1 + S_2 ≥ n` that rules §4.3 cites as the lower
  storage limit. It is the two-server analogue of the full-download scheme mentioned in rules §4.2 (which costs
  `W = S = C = P = n`, `L = 3(n − 1)`); splitting halves `W`, `S`, `C`, `P`.
- **What is new here.** The exact concrete costs in the rules' model, the block layout, and an explicit
  near-optimal client selection circuit (decoder plus AND/OR selection, about `2n` gates instead of the `3(n − 1)`
  of a plain multiplexer tree; this is within a factor `1 + 3·10^{−5}` of `2n`, the classical order of the
  storage-access function's circuit size — a remark given as context only, on which no claim depends).
- **Why it matters for the board.** It is the first point with `S ≤ σn` for `σ ∈ {1, 1.1, 2, 4}` (the starter's
  finite-difference points all have `S ≥ 10.27n` at `n = 10^20`), and it lowers the `S` and `P` records from
  `≈ 7.6·10^22`/`1.5·10^24` (starter headline) to `5·10^19`. It trades much larger `W`, `C` and `L` for that.
