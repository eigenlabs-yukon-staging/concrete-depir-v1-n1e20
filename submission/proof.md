# Folded finite differences and split download: low-storage points at n = 10^20

> Written against `rules.md` revision 6.4, sections 2 to 8. Two theorems. **Theorem A** (split download) is the
> two-server trivial scheme with half the database per server. **Theorem B** (folded finite differences) is a
> variant of Henzinger–Ragavan's two-server finite-difference scheme for *even* degree `D` with `m = 2D − 1`
> variables, in which a point `y` and its complement `ȳ` share one stored block. This halves storage, at the price of
> client-side masking of "light" reads. `costs.py` evaluates both theorems exactly, lists 6 native points and
> nominates 4 direct sums at `n = 10^20` that sit in the storage budgets `S ≤ 1n, 1.1n, 2n, 4n` (§C).
> Every cost below is exact for the circuits described; nothing is an upper bound.

Notation. `w = 32768 = 2^15` (one block, one 4 KiB record). `C(a, b)` is a binomial coefficient (zero when `b < 0` or
`b > a`); `V(m, r) = Σ_{s=0..r} C(m, s)`; `[m] = {0, …, m−1}`. For `U ⊆ [m]`, `1_U ∈ {0,1}^m` is its indicator,
`|y|` is the Hamming weight, `ȳ = y ⊕ 1_[m]` is the complement, and `int(y) = Σ_p y_p 2^p`. Arithmetic on bits is over
F₂ (⊕ = XOR). `M(k, b) = 3(k − 1)b` is the reference multiplexer tree (rules §5, `reference_circuits.py`).
A gate is any function of at most two bits (cost 1); wires, fan-out and constants are free (rules §3). In `costs.py`'s JSON interface and in the `depir_point` check, `k` is the grid exponent (`n = 10^k`, here `k = 20`); it is unrelated to `w`.

## 0. The theorems and the points

**Theorem A (split download).** For every integer `h ≥ 1` and `n0 = 2hw` there is a two-server PIR scheme with
perfect correctness and perfect privacy with, for each server `j`: `S_j = hw`, `R_j = B_j = h`, `U_j = hw`,
`G_A,j = 0`, `G_P,j = 0`, `C_q,j = 0`, `C_a,j = hw`; and client `G_Q = 0`,

    G_R = Dec(15) + 2h·(2w − 1) + M(2h, 1) = 131076·h + 33233,

where `Dec(1) = 0`, `Dec(b) = 2^b + Dec(⌈b/2⌉) + Dec(⌊b/2⌋)`, so `Dec(15) = 33236`.

**Theorem B (folded finite differences).** Let `D ≥ 4` be even, `m = 2D − 1`, `r1 = D/2`, `r2 = D/2 − 1`,
`V1 = V(m, r1)`, `V2 = V(m, r2)`. There is a two-server PIR scheme for `n0 = w·C(m, D)` bits, perfectly correct and
perfectly private, with

| Quantity | Server 1 | Server 2 |
|---|---|---|
| `S_j` | `w·2^{m−1}` | `w·2^{m−1}` |
| `R_j = B_j` | `V1` | `V2` |
| `U_j` | `w·V1` | `w·V2` |
| `G_A,j` | `2(m − 1)` | `2(m − 1)` |
| `G_P,j` | `w·Z(m, D)` | `w·Z(m, D)` |
| `C_q,j` | `m` | `m` |
| `C_a,j` | `w·V1` | `w·V2` |

and, for the client,

    G_Q = QF(m, D) = Q(m, D − 1),
    G_R = Σ_{s=2..r1} C(m, s) + Th(m, D − r1, D + r1) + Th(m, D − r2, D + r2) + H(m, D, r1) + H(m, D, r2)
          + (V1 − 1) + (V2 − 1) + w·(2(V1 + V2) − 1) + 3(w − 1),

where `Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m−p−1, t−1)·(2^p − V(p, D−t))` (the starter's preprocessing
count), `H(m, D, ρ) = Σ_{e=2..ρ} C(m, e)(2e − 2) + Σ_{e=1..ρ} C(m, e)·2e − ρ(ρ − 1)`, `Th(m, k_min, k_max)` is the
size of the threshold circuit of §B.4.4 (procedure-defined, computed by `costs.py` by building it on `m` inputs), and
`Q(m, D − 1)` is the size of the challenge starter's query circuit at `(m, D − 1)` (procedure-defined, built by the
unchanged starter code; `D − 1` is odd with `3 ≤ D − 1 ≤ m/2`, inside the starter construction's range).

**Native points** (`costs.py`, `native_points()`; per-server vectors `[S, R, B, U, G_A, G_P, C_q, C_a]`):

| id | theorem | `n0` | server 1 | server 2 | `G_Q` | `G_R` |
|---|---|---:|---|---|---:|---:|
| `f23D12` | B, `(m, D) = (23, 12)` | 44,304,891,904 | `[137438953472, 145499, 145499, 4767711232, 44, 1117608738816, 23, 4767711232]` | `R = B = 44552`, `U = C_a = 1459879936`, rest equal | 2,796 | 12,459,302,919 |
| `f39D20` | B, `(39, 20)` | 2,258,477,528,186,880 | `[9007199254740992, 928495764, 928495764, 30424949194752, 76, 134974434531082240, 39, 30424949194752]` | `R = B = 292750368`, `U = C_a = 9592844058624` | 14,014 | 80,080,962,881,727 |
| `f43D22` | B, `(43, 22)` | 34,473,557,421,588,480 | `[144115188075855872, 8417689504, 8417689504, 275830849667072, 84, 2412115874393882624, 43, 275830849667072]` | `R = B = 2665685155`, `U = C_a = 87349171159040` | 18,901 | 726,815,873,882,190 |
| `s1232910156433803` | A, `h = 1232910156433803` | 80,800,000,012,045,713,408 | `S = U = C_a = 40400000006022856704`, `R = B = h`, `G_A = G_P = C_q = 0` | same | 0 | 161,604,931,664,717,195,261 |
| `s1174926757870713` | A, `h = 1174926757870713` | 77,000,000,003,815,047,168 | `S = U = C_a = 38500000001907523584`, `R = B = h` | same | 0 | 154,004,699,714,661,610,421 |
| `s646972656125370` | A, `h = 646972656125370` | 42,399,999,991,832,248,320 | `S = U = C_a = 21199999995916124160`, `R = B = h` | same | 0 | 84,802,587,874,289,031,353 |

`G_R` breakdown for `f23D12` (`r1 = 6`, `r2 = 5`, `V1 = 145499`, `V2 = 44552`): predicates `145475`, thresholds
`456 + 434`, heaviness `H(23,12,6) = 2969730`, `H(23,12,5) = 748906`, masks `190049`, block terms
`w·(2·190051 − 1) = 12455149568`, selection `98301`; total `12459302919`.

**Nominated direct sums at `n = 10^20`** (rules §5.3; `a` copies of `X` placed before `b` copies of `Y`). Every part
is perfect, so every sum has `ε_c = ε_p = 0`. The costs were computed by the protected checker `depir_point` from the
per-point values above (all four pass locally; the headline's witness is the `depir_point` check in `submission.json`).

| Nomination `(X, a, Y, b)` | `a·n_X + b·n_Y` | `W` | `S` (`S/n`) | `C` | `L` | `P` |
|---|---|---:|---:|---:|---:|---:|
| `(f23D12, 433360723, s1232910156433803, 1)` | `10^20` exactly | 42,466,138,811,645,469,252 | 99,960,644,251,012,136,960 (0.99961) | 42,466,138,792,577,597,463 | 167,004,304,187,071,132,770 | 584,288,375,335,432,060,928 |
| `(f23D12, 519130033, s1174926757870713, 1)` | `10^20` exactly | 40,975,062,113,951,875,692 | 109,848,688,453,312,348,160 (1.09849) | 40,975,062,091,110,154,263 | 160,472,698,051,716,471,750 | 690,032,949,915,950,809,088 |
| `(f23D12, 1300082170, s646972656125370, 1)` | `10^20` exactly | 27,398,416,417,551,673,080 | 199,881,932,868,322,918,400 (1.99882) | 27,398,416,360,348,057,623 | 101,000,705,453,810,137,134 | 1,652,865,127,239,191,429,120 |
| `(f39D20, 41576, f43D22, 177)` | `100000281375518883840` | 1,313,769,748,115,255,540 | 399,991,704,504,537,972,736 (3.99992) | 1,313,769,748,112,080,978 | 3,458,092,522,447,990,808 | 6,438,633,304,336,530,407,424 |

The last one is the headline candidate of `submission.json` (claims 1–5). Worked example for it: per server 1,
`R = 41576·928495764 + 177·8417689504 = 40093070926272`, `G_A = 41576·76 + 177·84 = 3174644`, so
`W = 32768·40093863216672 + 3174644 = 1313769748115255540` (server 1 dominates server 2);
`S = 41576·w·2^38 + 177·w·2^42 = 399991704504537972736`.

All four have `⌈n/2⌉ ≤ S ≤ max(1000n, 10^14)`. Together they are the first candidates with `S ≤ σn` for
`σ ∈ {1, 1.1, 2, 4}` that have `W`, `C`, `L` far below the trivial `n/2` scale of split download alone
(at `σ = 4`: `W ≈ 1.31·10^18 = 0.0131n`).

---

# Part A — split download (Theorem A)

**Scheme.** Server 1 stores `DS_1 = (x_0, …, x_{hw−1})`, server 2 stores `DS_2 = (x_{hw}, …, x_{2hw−1})`, unchanged
(preprocessing is wiring, `G_P,j = 0`; `S_j = hw`, a multiple of `w`, so there is no partial block). Block `u ∈ [0, h)`
of `DS_j` holds database block `(j − 1)h + u`. The query is empty (`C_q,j = 0`, `G_Q = 0`, no coins); the client
keeps `i`. Server `j` has `h` read nodes at the constant addresses `0, …, h − 1` (empty offset vector, constant base
`u`); its answer is the concatenation of their outputs, `a_j = DS_j` (`C_a,j = hw`, `G_A,j = 0`). The client forms
`y = a_1 ‖ a_2 = x` (wiring) and outputs `y_i` by the selection circuit below.

**Correctness and privacy.** `y = x` on every execution, and the selection circuit outputs `y_i`, so the error is
exactly `0`. Each server's view (its structure, the empty query, the fixed reads, its answer) does not depend on `i`,
so privacy is perfect.

**Answer costs.** `h` read nodes at `h` distinct constant addresses in `[0, h)`: `R_j = B_j = h`; every stored bit is
an answer output: `U_j = hw`; `W_j = w·h`.

**Reconstruction, `G_R = Dec(15) + 2h(2w − 1) + 3(2h − 1)`.** Write `c = i mod w` (low 15 index bits) and
`t = ⌊i/w⌋` (the rest); both are wiring. Literals are signed wires `(wire, polarity)`; every negation is absorbed in
the truth table of the consuming gate, so no NOT gate is built.
1. *Decoder of `c`* (`build_decoder`): for `b` bits it returns the `2^b` literals `d_v = [bits = v]`. For `b = 1`
   they are `(bit, 0)`, `(bit, 1)`, no gate; for `b ≥ 2` it decodes the low `⌈b/2⌉` and high `⌊b/2⌋` bits recursively
   and outputs `d_v = d^lo ∧ d^hi`, one gate per `v` (distinct minterms, none constant). `Dec(15) = 2^15 + Dec(8) +
   Dec(7) = 32768 + 304 + 164 = 33236`.
2. *Bit selection in each block*: for every block `t' ∈ [0, 2h)`, `w` gates `e_{t',c'} = y_{t'w+c'} ∧ d_{c'}` and an
   OR chain of `w − 1` gates, `s_{t'} = ⋁_{c'} e_{t',c'} = y_{t'w + c}` (exactly one `d_{c'}` is 1): `2h(2w − 1)` gates,
   all with distinct input pairs.
3. *Block selection*: the reference tree `M(2h, 1) = 3(2h − 1)` on the wires of `t` (`t < 2h` for every valid `i`).
So the output is `y_{tw + c} = y_i = x_i`, and `G_R = 33236 + 131070h + 6h − 3 = 131076h + 33233`.

**No padding.** No NOT gates. Each decoder gate feeds a step-2 AND, each AND feeds its block's OR chain, each OR
feeds the next OR or the tree. An AND `y ∧ d_{c'}` differs from `y` when `c ≠ c'`, `y = 1`, and from `d_{c'}` when
`c = c'`, `y = 0`; replacing any decoder, AND or OR gate by a constant, an input or its negation changes the output for
a suitable index and database (the output reads exactly the selected bit). Every answer bit feeds a step-2 AND that
is observable for the index selecting it; answer bits are distinct database bits. The shipped `odc_scan.py`
(`scan_circuit_odc`, all indices, answer bits as free inputs) reports 0 removable gates on `(b, h) = (1,1), (1,2),
(1,3), (2,1)`. Every stored bit is read and is an answer output (kind 1).

**Tests** (`split_small_case_test()`): the built gate count equals `Dec(b) + 2h(2^{b+1} − 1) + 3(2h − 1)` for all
`b = 1..6`, `h = 1..4` and for `b = 15`, `h = 1, 2`; no NOT node is built; exhaustive evaluation over every index and
every database for all `(b, h)` with `n0 ≤ 16`; and `1024` bit-sliced (index, database) pairs per case at `b = 15`
(including indices `0`, `n0 − 1`, `w − 1`, `w`), all against `x_i`.

---

# Part B — folded finite differences (Theorem B)

Fix even `D ≥ 4`, `m = 2D − 1`, `r1 = D/2`, `r2 = D/2 − 1`.

## B.1 The scheme

**Index.** `i ∈ [n0]`, `n0 = w·C(m, D)`. The low 15 bits are the copy number `c = i mod w`, the others the rank
`s = ⌊i/w⌋ ∈ [C(m, D)]` (wiring). Since `C(m, D) = C(m, D − 1)`, the rank names the `s`-th `(D − 1)`-subset `S'` of `[m]`
in colex order, and through it the `D`-subset `S = [m] \ S'`. This is a bijection between ranks and `D`-subsets.

**Polynomials.** Copy `c` of the database defines `f_c(y) = ⊕_{|T| = D} a^c_T Π_{p∈T} y_p` over `y ∈ {0,1}^m`,
with `a^c_T = x_{w·s(T) + c}` where `s(T)` is the rank of `T` above. Each `f_c` is homogeneous of degree `D`.

**Fact 1 (light points vanish).** If `|y| < D`, then `f_c(y) = 0`: every monomial needs `D` coordinates equal to 1.

**Fact 2 (complement pairs).** For every `y`, `|y| + |ȳ| = m = 2D − 1`, so exactly one of `y`, `ȳ` is *heavy*
(weight `≥ D`) and the other is *light*.

**Stored structure (both servers identical).** The *slot* of `y` is `slot(y) = (y_0, …, y_{m−2}) ⊕ y_{m−1}·1^{m−1}`
(the low `m − 1` bits, all complemented when `y_{m−1} = 1`). Then `slot(y) = slot(y')` iff `y' ∈ {y, ȳ}`, so the
`2^{m−1}` slots are in bijection with complement pairs. Block number `int(σ)` (`σ ∈ {0,1}^{m−1}`) holds the `w` bits
`f_0(y*), …, f_{w−1}(y*)`, where `y*` is the heavy member of the pair with slot `σ`. So `S_j = w·2^{m−1}`, one record
per block, no partial block. Reading the block at `slot(y)` returns `f(y)` if `y` is heavy and `f(ȳ)` (unrelated
data) if `y` is light, where by Fact 1 the true value is `f(y) = 0`.

**Query.** The client computes `v' = 1_{S'}` from `s` (so `1_S = ¬v'` coordinatewise), draws `z` uniform on `{0,1}^m`
(`m` fair coins), and sends `q_1 = z` to server 1 and `q_2 = z ⊕ 1_S` to server 2. It keeps `v'`, `z`, `q_2`, `c`.

**Answer.** Server `j` receives `q_j`. For each `E ⊆ [m]` with `|E| ≤ r_j` in the public order (by size, then
lexicographic), it reads the block at `slot(q_j ⊕ 1_E)` and sends it. Server 1's answer has `V1` blocks, server 2's
`V2` blocks.

**Reconstruction.** For each block, the client computes the mask `μ^1_E = [E ⊆ S] ∧ [|z ⊕ 1_E| ≥ D]` (server 1) or
`μ^2_E = [E ⊆ S] ∧ [|q_2 ⊕ 1_E| ≥ D]` (server 2). It XORs bitwise all masked blocks, `⊕_E μ^1_E A^1_E ⊕ ⊕_E μ^2_E A^2_E`,
and outputs bit `c` of the result.

## B.2 Correctness

Fix the database, the index (`c`, `S` with `|S| = D`) and `z`.

**Lemma 1 (finite difference).** `⊕_{U ⊆ S} f_c(z ⊕ 1_U) = a^c_S`. *Proof.* By linearity, take one monomial
`g = Π_{p∈T} y_p`, `|T| = D`. If some `p ∈ S \ T`, pairing `U` with `U △ {p}` cancels all terms. Otherwise `S ⊆ T`,
so `S = T`, and the sum is `Π_{p∈S}(z_p ⊕ (z_p ⊕ 1)) = 1`. ∎

**Lemma 2 (masked reads give true values).** For every `y`, `[|y| ≥ D]·(block at slot(y)) = f(y)`, bitwise over the
`w` copies. *Proof.* If `y` is heavy, the block at `slot(y)` is `f(y)`. If `y` is light, the left side is `0`, which
is `f(y)` by Fact 1. ∎

**Lemma 3 (coverage).** `{E : E ⊆ S, |E| ≤ r1}` (server 1, point `z ⊕ 1_E`) and `{S \ E : E ⊆ S, |E| ≤ r2}`
(server 2, point `q_2 ⊕ 1_E = z ⊕ 1_{S \ E}`) partition the subsets `U ⊆ S`. *Proof.* Server 1 covers `|U| ≤ D/2`;
server 2 covers `|U| = D − |E| ≥ D − r2 = D/2 + 1`. Distinct `E` on one server give distinct `U`. ∎

By Lemmas 2 and 3, `⊕_E μ^1_E A^1_E ⊕ ⊕_E μ^2_E A^2_E = ⊕_{U ⊆ S} f(z ⊕ 1_U)` bitwise, and bit `c` of this is
`a^c_S = x_i` by Lemma 1. This holds for every database, index and coin string: correctness is perfect. (The
`E ⊆ S` factor of the mask selects the Lemma 3 terms; the heaviness factor applies Lemma 2.)

## B.3 Privacy

Server `j`'s view is `DS_j` (a fixed function of the database) and `q_j`; its reads and answer are deterministic
functions of these, and servers use no coins. `q_1 = z` is uniform, and for every fixed `S`, `q_2 = z ⊕ 1_S` is
uniform. So each server's view has the same distribution for every two indices: privacy is perfect.

## B.4 Circuits and exact gate counts

The gate builder (`Circuit.gate`, unchanged from the starter) folds constant inputs, single-argument tables, equal
and complementary inputs, cancels double negations, canonicalizes argument order and merges identical gates. A
count is the number of gates feeding an output.

### B.4.1 Preprocessing: `G_P,j = w·Z(m, D)`

Per copy, start from `F(y) = a_y` for `|y| = D` (input wire) and `F(y) = 0` otherwise (constant); for `p = 0, …, m − 1`
and every `y` with `y_p = 1`, set `F(y) ← F(y) ⊕ F(y ⊕ e_p)`. This is the subset zeta transform; finally
`F(y) = ⊕_{T ⊆ y, |T| = D} a_T = f(y)`. As in the starter's proof, before step `p` the value `F(y)` is non-constant iff,
with `t = |y ∩ {p, …, m−1}|` and `a = |y ∩ {0, …, p−1}|`, `t ≤ D` and `a ≥ D − t`; a step charges a gate iff both its
inputs are non-constant, which gives `Z(m, D)` gates per copy with distinct input pairs. Every non-constant value
lives at a point of weight `a + t ≥ D`, i.e. at a heavy point, and each such value flows (through later steps at the
same `y`) to the final `F(y)`; the stored outputs are exactly the final `F(y*)` at the `2^{m−1}` heavy points (the
light points are the constant 0 and are not stored). So all `Z(m, D)` gates feed stored outputs, and
`G_P,j = w·Z(m, D)`; `P_j = S_j + G_P,j`. The light/heavy split and this count are checked by building the circuit
(`fold_small_case_test` (1): `c.size(heavy outputs) = Z(m, D)` and every light `F(y)` is the constant 0, for
`D = 4, 6, 8`).

**No stored padding (kind 1).** Each stored bit `f_c(y*)` is the XOR of the coefficients `a^c_T` over the
`C(|y*|, D) ≥ 1` sets `T ⊆ y*`, a non-constant function of the database, and every slot is read for some query
(`E = ∅`, `q_j` with `slot(q_j) = σ`) and its bits are answer outputs.

### B.4.2 Answer: `G_A,j = 2(m − 1)`, `R_j = B_j = V_j`, `U_j = w·V_j`

For `y = q ⊕ 1_E`, bit `p < m − 1` of `slot(y)` is `q_p ⊕ [p ∈ E] ⊕ q_{m−1} ⊕ [m − 1 ∈ E] = κ_p ⊕ [p ∈ E] ⊕ [m−1 ∈ E]`
with `κ_p = q_p ⊕ q_{m−1}`. The circuit computes `κ_p` (`m − 1` XOR gates) and `¬κ_p` (`m − 1` NOT gates); each read
address is a vector of literals `κ_p` or `¬κ_p` (constant base 0), so `G_A,j = 2(m − 1)`. All gates are used: `E = ∅`
uses every `κ_p`, and `E = {p}` (`r_j ≥ 1` since `D ≥ 4`) uses `¬κ_p`. NOT gates feeding read addresses are exempt
from NOT absorption (`odc_scan.py` (a)), and each `κ_p` is a non-constant function of `q` that differs from every
input wire and its negation. There are `V_j` read nodes. **Distinct blocks:** two reads `E ≠ E'` hit the same slot
iff `q ⊕ 1_E = ¬(q ⊕ 1_{E'})`, i.e. `E △ E' = [m]`, which needs `|E| + |E'| ≥ m = 2D − 1 > 2r1`: impossible. So
`B_j = R_j = V_j` on every execution (also asserted in the end-to-end simulation). Every bit of every read block is
an answer output: `U_j = C_a,j = w·V_j`, `C_q,j = m`.

### B.4.3 Query: `G_Q = QF(m, D) = Q(m, D − 1)`

The circuit (`build_fold_query`) takes the rank `s` (`⌈log₂ C(m, D)⌉` wires) and the coins `z`, and outputs
`v' = 1_{S'}` and `q_2 = z ⊕ 1_S`. Write `D' = D − 1` (odd, `3 ≤ D' ≤ m/2` because `m = 2D' + 1`).

- `v'` is produced by the challenge starter's unranking circuit `build_unrank(c, s, m, D')`, **unchanged** (same
  code, same gate builder), which outputs the indicator of the `s`-th `D'`-subset in colex order. Its construction
  and its correctness proof for every odd `D'` with `3 ≤ D' ≤ m/2` are reproduced below from the starter's proof
  (there the subset size is called `D`; read it as `D'` here).
- `q_{2,p} = z_p ⊕ [p ∈ S] = z_p ⊕ ¬v'_p = XNOR(z_p, v'_p)`: one gate per coordinate, `m` gates. (If an output
  `v'_p` were a NOT node, the gate absorbs it as `XOR(z_p, ·)` of the NOT's input; the starter construction emits
  non-negated outputs.)

So the query circuit is the starter's query circuit at `(m, D')` with each `XOR(z_p, v_p)` replaced by
`XNOR(z_p, v'_p)`, the same number of gates: `G_Q = Q(m, D')`. `costs.py` builds it (`QF`) and asserts
`QF(m, D) = Q(m, D − 1)` for every listed `D`: `QF(23, 12) = 2796`, `QF(39, 20) = 14014`, `QF(43, 22) = 18901`.

**Starter unranking construction (verbatim from the starter's proof, `D` ↦ `D'`):**

- **Unranking (uniform structural construction for all `(m, D)`).** Keep physical state flags `τ_1, …, τ_D`
  only for the non-zero remaining counts `t ∈ {1, …, D}` (initially `τ_D = 1`; the absorbing done state `t = 0`
  emits no gate and is tracked only at compile time) and a residual bus `s` on `b = ⌈log₂ C(m, D)⌉` wires.
  All internal wires are tracked as signed literals `(wire, polarity)` so every internal negation is absorbed into
  the 4-bit truth table of its consuming two-input gate (and outputs `v_p` are emitted non-negated, producing zero
  absorbable standalone NOT gates). At compile time the builder maintains, for each reachable *true* remaining
  count `t* ∈ {0, 1, …, D}`:
  - a union `I_{t*}` of closed integer intervals (merged via `merge_iv_c`, collapsing to the enclosing hull
    `[(res[0][0], res[-1][1])]` whenever `len(res) > IV_CAP = 8`, i.e., at least nine disjoint merged intervals;
    block splits via `split_blocks_c` over `width`-bit blocks collapse soundly to the enclosing block hull
    `[(k << width, ((ke + 1) << width) - 1)]` whenever the first and last block indices `k = a >> width`,
    `ke = b >> width` satisfy `ke − k > BLOCK_CAP = 4`, i.e., at least six blocks),
  - a set `P_{t*}` of bit indices `j` where a Rule-4b shift `+2^j` may currently be pending, and
  - an optional flag `msb_only[t*] = (w_{t*} − 1, C(p, t*))` recording when `t*` was entered solely via a 1-step
    Rule-4b shift that placed `[r* ≥ C(p, t*)]` directly on wire `s_{w_{t*} − 1}`.

  At each step `p = m − 1` down to `0`, the builder executes five uniform structural rules:
  - **Per-step bus trim.** Truncate `s` to `b_p = ⌈log₂ max_{t ∈ T} C(p + 1, t)⌉` wires (`0` if the maximum is `1`),
    and replace each `I_{t*}` (`t* ∈ {0} ∪ T`) by `I_{t*} mod 2^{b_p}`.
  - **Per-state comparison and Rule 3 (cap-prefix carry folding).** For each active `t ∈ T` (`t ≥ 1`):
    - If `C(p, t) = 0` (`p < t`), set `ι_t = τ_t`.
    - If `C(p, t) ≥ C(p + 1, t)`, element `p` is never taken at state `t`.
    - Otherwise let `w_t = min(b_p, ⌈log₂ C(p + 1, t)⌉)` and `r_t = ⌈log₂ C(p, t − 1)⌉` (`0` if `C(p, t − 1) ≤ 1`),
      and form the ripple carry chain of `s[:w_t] + (2^{w_t + 1} − C(p, t))`: `c_0 = 0`, `c_{j+1} = s_j ∨ c_j` if
      `k_j = 1` else `s_j ∧ c_j`, where `k_j` is bit `j` of `2^{w_t + 1} − C(p, t)`.
      - *Rule 3 (cap-prefix carry folding):* For `j ≥ r_t`, `c_{j+1}` feeds only `c_{w_t}`. If
        `msb_only[t] = (w_t − 1, C(p, t))`, omit all carry gates for `j ≥ r_t` and set `c_{w_t} = s_{w_t − 1}`.
        Otherwise, whenever `j ≥ r_t`, `P_t = ∅` (no pending Rule-4b shift), `k_j = 1`, bit `j` of `C(p, t)` is `0`,
        and `(C(p, t) & ¬(2^{j+1} − 1)) | 2^j ≥ C(p + 1, t)`, omit the OR gate (`c_{j+1} = c_j`) and set bit `j` in
        `M_skip`.
  - **Rule 5 (sound guard omission and `p ≤ 4` stay folding).**
    - *State-guard omission:* Set `ι_t = c_{w_t}` (omitting `τ_t`) iff for every other reachable true state
      `t' ∈ dom(I) \ {t}` (explicitly including `t' = 0` whenever `0 ∈ dom(I)`), either:
      (a) `max_{x ∈ I_{t'} mod 2^{w_t}} (x & ¬M_skip) < C(p, t)` (or `max(I_{t'} mod 2^{w_t}) < 2^{w_t − 1}` when
          `msb_only[t]` holds), or
      (b) `t = 1`, `t' ≥ 1`, and either `C(p, t') = 0` or (`C(p, t') ≤ C(p, 1)` and `w_{t'} ≥ w_1`).
      Otherwise set `ι_t = τ_t ∧ c_{w_t}`.
    - *Membership and state update:* Set `v_p = ∨_{t ∈ T} ι_t`. Update each `t ∈ {1, …, D}` reachable at `p − 1` by
      `τ'_t = stay_t ∨ ι_{t+1}` where normally `stay_t = τ_t ∧ ¬ι_t` (no `τ_0` wire is built). When `t = 1`,
      `0 ∉ dom(I)`, and `p ≤ 4` (which, since `D ≥ 3` is odd and `m ≥ 2D ⇒ m − D ≥ D`, holds iff
      `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), set `stay_1 = ¬ι_1` and mark `r5b_fired = True` (omitting `∨ ι_2`
      when `ι_1` was guarded by `τ_1`, and omitting `∨ ι_2` at `p = 1` whenever `r5b_fired = True`).
  - **Rules 1, 2, and 4 (carry-delta residual update).** Truncate `s` to `b_{p−1} = ⌈log₂ max_{t ∈ T'} C(p, t)⌉`.
    - *Rule 1 (skip `t = 1`):* State `t = 1` transitions to `t* = 0`, which never reads `s` again; emit zero
      residual-update gates for `t = 1`.
    - *Rule 2 (no high-bit clearing):* For each `t ≥ 2` with a comparison above, update only bits
      `j < min(b_{p−1}, w_t, r_t)`.
    - *Rule 4 (multi-step carry-delta / MSB observability folding):* Normally bit `j < r_t` updates as
      `s_j ← s_j ⊕ (ι_t ∧ (c_j ⊕ k_j))` (one gate for `ι_t ∧ ¬c_j` when `k_j = 1`). Rule 4b is eligible at
      `(p, t, j)` only when every pending shift `j_1 ∈ P_t` satisfies either `(j_1 ≥ r_t ∧ j < j_1)` (the old shift
      `j_1` is strictly above bit `j` and dropped by the `r_t`-bit window at the end of step `p`) or
      `(j_1 = j ∧ k_j = 1)` (same bit `j` with `flip_j = 0`, which preserves the single `+2^j` shift without
      stacking). When eligible, `c_j ≠ 0`, and `low = C(p, t) mod 2^j > 0`, let
      `s_min = (C(p, t) & ¬(2^j − 1)) + 2^j`. (Note `j < r_t ⇒ 2^j < C(p, t − 1)`, so `s_min < C(p + 1, t)` always;
      and for any `j ≤ r_t − 2`, `s_min + 2^j < C(p, t) + 2^{j+1} ≤ C(p, t) + 2^{r_t − 1} < C(p, t) + C(p, t − 1) =
      C(p + 1, t)`, so ONLY `j = r_t − 1` can ever satisfy `s_min + 2^j ≥ C(p + 1, t)` — which together with the
      eligibility guard structurally enforces `|P_t| ≤ 1` for all `(m, D)`.) When `s_min + 2^j ≥ C(p + 1, t)`,
      `c_j = 0` occurs on `[C(p, t), C(p + 1, t))` only on the single block `[s_min, min(C(p + 1, t) − 1, s_min + low − 1)]`,
      whose true residual `y = s − C(p, t)` lies in `[y_min, y_max]` with `y_min = s_min − C(p, t)` and
      `y_max = min(C(p + 1, t) − 1, s_min + low − 1) − C(p, t)`. Require `y_max < 2^j` and test the forced-take chain
      `(p − k, t − k)` for `k = 1, 2, …` (updating `y_min ← y_min − C(p − k, t − k)`, `y_max ← y_max − C(p − k, t − k)`
      after each step): if at every step `y_min ≥ C(p − k, t − k)` and `y_max < 2^j` until `t − k = 1` or
      `⌈log₂ C(p − k, t − k − 1)⌉ ≤ j` (bit `j` dropped), replace `ι_t ∧ (c_j ⊕ k_j)` with `ι_t` when `k_j = 0`
      (`s_j ← s_j ⊕ ι_t`, 1 gate) and with `0` when `k_j = 1` (0 gates).
- **Whole-range simulation invariant and proof of correctness for all odd `D` (`3 ≤ D ≤ m/2`).**
  For any valid input rank `s_0 ∈ [0, C(m, D))`, let `S ⊆ [m]` be the `s_0`-th `D`-subset in colex order, and at the
  start of step `p` let `(t*, r*)` be the *exact mathematical greedy state*: `t* = |S ∩ {0, …, p}| ∈ {0, …, D}` and
  `r* = Σ_{u=1..t*} C(c_u, u) ∈ [0, C(p + 1, t*))`. Let `s_bus = int(s[:b_p])` be the integer on the physical bus.
  We prove by downward induction on `p = m − 1, …, 0` that every valid input satisfies:
  - **(I1 — State flags):** For every `t ∈ T` with `t ≥ 2`, `τ_t = [t* = t]`. For `1 ∈ T`: if `r5b_fired = False`
    (which holds at every step for all `(m, D) ∉ {(6, 3), (7, 3)}`, and for `p ≥ m − D` on `(6, 3)` and `(7, 3)`),
    `τ_1 = [t* = 1]`; if `r5b_fired = True` (which occurs only for `(m, D) ∈ {(6, 3), (7, 3)}` at steps `p < m − D`,
    i.e., `p ≤ 3`), `τ_1 = 1` when `t* = 1`, `τ_1 = 0` when `t* = 0`, and when `t* ≥ 2`, `τ_1 ∈ {0, 1}` with
    `τ_1 = 1` guaranteed whenever `r* < p`.
  - **(I2 — Residual and pending shift):** If `t* ≥ 1`, then `s_bus mod 2^{w_{t*}} = r* + δ`, where either `δ = 0`,
    or `δ = 2^j` with `j ∈ P_{t*}`, `j < w_{t*}`, and `(p, t*, r*, j)` satisfies the forced-take chain contract
    (`C(p − k, t* − k) ≤ r*_k < 2^j` until `t* − k = 1` or `r_{t* − k} ≤ j`). Moreover, if
    `msb_only[t*] = (w_{t*} − 1, C(p, t*))`, then `s_{w_{t*} − 1} = [r* ≥ C(p, t*)]`.
  - **(I3 — Sound true-state bus inclusion):** `t* ∈ dom(I)` and `s_bus ∈ I_{t*}` (indexed by the *true* state `t*`,
    never by a spurious flag).

  *Proof of induction.*
  - *Base (`p = m − 1`):* `t* = D`, `r* = s_0 ∈ [0, C(m, D))`, `τ_D = 1`, `s_bus = s_0 ∈ I_D = {[0, C(m, D) − 1]}`,
    `δ = 0`, `P_D = ∅`, `r5b_fired = False`. Thus (I1)–(I3) hold.
  - *Step `p` comparisons:* If `t* ≥ 1`, `c_{w_{t*}} = [r* ≥ C(p, t*)]`: when `msb_only[t*]` holds this is (I2);
    when `δ = 0`, `r* < C(p + 1, t*)` so every Rule-3 skipped bit `j ≥ r_{t*}` has `r*_j = 0` on the boundary prefix
    above `j`, leaving `c_{w_{t*}}` exact; when `δ = 2^j` (`P_{t*} ≠ ∅`), Rule 3 is disabled (`M_skip = 0`) and (I2)
    guarantees `C(p, t*) ≤ r* < 2^j`, so `s_lo = r* + 2^j ≥ r* ≥ C(p, t*)` (giving `c_{w_{t*}} = 1`) and agrees with
    `r*` on all bits `< j` (giving identical carries `c_0, …, c_{j−1}` and identical low-`j` difference bits).
  - *Step `p` guard omission:* For every active `t ≠ t*`, (I3) ensures `s_bus ∈ I_{t*}`. Under clause (a),
    `s_bus mod 2^{w_t} ∈ I_{t*} mod 2^{w_t}` has masked value `< C(p, t)` (or `< 2^{w_t − 1}` under `msb_only[t]`),
    forcing `c_{w_t} = 0` and hence `ι_t = 0 = τ_t ∧ c_{w_t}`. Under clause (b) (`t = 1`, `t* ≥ 1`), whenever
    `c_{w_1} = 1` we have `s_bus mod 2^{w_{t*}} ≥ s_bus mod 2^{w_1} ≥ C(p, 1) ≥ C(p, t*)`, so `ι_{t*} = 1` already
    sets `v_p = 1`; `t = 1` does not modify `s` (Rule 1), no `τ_0` wire exists, and `stay_1 = τ_1 ∧ ¬ι_1` is still
    `0` when `τ_1 = 0` (while if `r5b_fired`, `p ≤ 3` and `C(q, t') ≤ C(q, 1) = q` for every `q ≤ 3, t' ≥ 2`, so any
    `τ_1 = 1` during `t* ≥ 2` can fire `ι_1 = 1` only when `ι_{t*} = 1` already fires). Thus `v_p = [t* ≥ 1 ∧ r* ≥ C(p, t*)] = [p ∈ S]`,
    and for every `t ≥ 2`, `ι_t = [t* = t ∧ r* ≥ C(p, t)]` is exact!
  - *Preservation to `p − 1`:*
    - *(I1):* Exactness of `ι_t` for `t ≥ 2` immediately yields `τ'_t = [t*' = t]` for all `t ≥ 2`. For `t = 1`,
      when `r5b_fired = False` and Rule 5b does not fire, `ι_1` is `1` on `t* = 1` iff `r* ≥ C(p, 1)` and `τ_1 = 0`
      on `t* ≠ 1`, so `τ'_1 = [t*' = 1]`.
      - When Rule 5b fires (`0 ∉ dom(I)`, `p ≤ 4`, i.e., `(m, D) ∈ {(6, 3), (7, 3)}` at `p = m − D`), `stay_1 = ¬ι_1`
        yields `τ'_1 = 1` on `t*' = 1` (`t* = 1, ι_1 = 0` or `t* = 2, ι_2 = 1`), `τ'_1 = 0` on `t*' = 0` (`t* = 1,
        ι_1 = 1, ι_2 = 0`), and on `t*' ≥ 2`: if `ι_1` is guarded (`(7, 3)` at `p = 4`), `t* ≥ 2 ⇒ τ_1 = 0 ⇒ ι_1 = 0
        ⇒ stay_1 = ¬ι_1 = 1` (which also makes `∨ ι_2` redundant since `ι_2 = 1 ⇒ t* = 2 ⇒ stay_1 = 1`); if `ι_1` is
        unguarded (`(6, 3)` at `p = 3`), any `t*' ≥ 2` with `r*' < p − 1 = 2` had either `t* = t*' ≥ 2, r* = r*' < 2 < 3 = C(3, 1)`
        or `t* = 3, r* = r*' + C(3, 3) = r*' + 1 < 3 = C(3, 1)`, so in both cases `s_bus mod 2^{w_1} = r* < 3` (since
        `δ = 0` at `p = 3` on `(6, 3)`), giving `ι_1 = 0` and hence `τ'_1 = stay_1 = 1`.
      - At subsequent steps `p ≤ 3` with `r5b_fired = True` (i.e., `p ∈ {2, 1}` on `(6, 3)` and `p ∈ {3, 2, 1}` on
        `(7, 3)`), whenever `t*' ≥ 2` and `r*' < p − 1`: either `t* = t*' ≥ 2` stayed with `r* = r*' < p − 1 < p`
        (so by the induction hypothesis `τ_1 = 1`, and `s_bus mod 2^{w_1} = r* < p = C(p, 1)` gives `ι_1 = 0`), or
        `t* = t*' + 1 ≥ 3` took `p` (`C(p, t*) = 1` on `p = 3, t* = 3`, the only reachable case) with
        `r* = r*' + 1 < (p − 1) + 1 = p` (so again by the induction hypothesis `τ_1 = 1` and `ι_1 = 0`), yielding
        `τ'_1 = stay_1 = τ_1 ∧ ¬ι_1 = 1`. In particular, at `p = 1`, `t* = 2` implies `r* ∈ [0, C(2, 2)) = {0}`, so
        `r* = 0 < 1 = p` gives `τ_1 = 1` by (I1), and by (I2) the bus LSB satisfies `s_bus[0] = (r* + δ) mod 2 = 0`
        (since `C(1, 2) = 0` and `w_2 = 0`, no shift is active at `p = 1`), giving `ι_1 = τ_1 ∧ s_bus[0] = 0` and
        hence `stay_1 = τ_1 ∧ ¬ι_1 = 1`, making `∨ ι_2` redundant (`stay_1 ∨ ι_2 = stay_1`). (Both `(6, 3)` and `(7, 3)`
        are also verified exhaustively over all ranks and masks, and mechanically for the strengthened (I1), inside
        `costs.small_case_test()`.)
    - *(I2):* Only `ι_{t*}` (when `t* ≥ 2`) can fire among `t ≥ 2`, so `s` is unchanged on `t* ≤ 1` or on non-takes
      (`r* < C(p, t*)`, which by (I2) forces `δ = 0`). When `t* ≥ 2` takes `p`, bits `j < r_{t*}` receive
      `((r* + δ) − C(p, t*)) mod 2^{r_{t*}}` plus `+2^j` if Rule 4b folds bit `j` on `c_j = 0`; any shift bit `≥ r_{t*}`
      is dropped by the `r_{t*}`-bit window, any shift bit `< r_{t*}` is recorded in `P'_{t* − 1}` and continues the
      verified forced-take chain, and if `t*' = t* − 1` is entered exclusively via `j = r_{t*} − 1` with `P_{t*} = ∅`
      and `s_min − C(p, t*) = C(p − 1, t*')`, every `r*' ≥ C(p − 1, t*')` has `s'_{r_{t*} − 1} = 1` and every
      `r*' < C(p − 1, t*')` has `s'_{r_{t*} − 1} = 0`, establishing `msb_only[t*']`.
    - *(I3):* Each true transition into `t*'` is soundly mapped into `I'_{t*'}`: `t* = 0` stays or receives
      `t* = 1` taking `p` (`s_bus mod 2^{w_1} = p`); `t* = t` staying has `δ = 0` and `s_bus mod 2^{w_t} < C(p, t)`;
      `t* = t + 1` taking `p` has `s_bus mod 2^{w_{t+1}} ∈ [C(p, t + 1), C(p + 1, t + 1) − 1]` (or up to
      `2^{w_{t+1}} − 1` when `P_{t+1} ≠ ∅`), subtracts `C(p, t + 1)` mod `2^{r_{t+1}}` while preserving bits `≥ r_{t+1}`,
      and includes `+2^{sj}` for every `sj ∈ P'_{t*'}`. Because `split_blocks_c` (enclosing block hull whenever
      first and last block indices `k, ke` satisfy `ke − k > 4`, i.e., at least six blocks) and `merge_iv_c`
      (enclosing hull whenever `len(res) > 8`, i.e., at least nine disjoint merged intervals) are monotone
      over-approximations and step `p − 1` reduces mod `2^{b_{p−1}}`, `s'_bus ∈ I'_{t*'}` holds universally. ∎

**Gate builder.** The gate builder (`Circuit.gate`) folds constant inputs, single-argument truth tables, equal inputs
`f(x, x)`, and complementary inputs `f(x, ¬x)` / `f(¬x, x)` to the resulting constant, wire, or NOT (cancelling double
negations), canonicalizes argument order, and merges identical gates. `Q(m, D')` is the number of gates that feed an
output; the construction is deterministic, so it is a fixed, procedure-defined integer (rules §3, §8).

**Small cases and branch coverage of the unranking (rules §8.5).** `costs.small_case_test()` (the starter's test,
unchanged) exhaustively verifies the starter query circuit on all 10 `SMALL_CASES`
`(6,3), (7,3), (8,3), (9,3), (10,3), (10,5), (11,3), (11,5), (14,7), (15,3)` on every rank and every mask, checks the
simulation invariant (I1)–(I3) mechanically at every step and every rank, runs supplementary `REGIME_CASES`, and
asserts (`branch_coverage_report(SMALL_CASES, PARAMS)`) that every rule-level construction tag fired by the
unranking parameters used here, `PARAMS = [(23, 11), (39, 19), (43, 21)]`, is fired by the exhaustive cases
(`missing == []`). Line- and bytecode-level tracing (`sys.settrace`, opcode events, over every `costs.py` function
called by `build_query`) gives, for each of `(23, 11)`, `(39, 19)`, `(43, 21)` separately, **0** source lines and
**0** bytecode instructions not also executed by the 10 exhaustive cases (2,771 distinct instructions executed by
`SMALL_CASES`). Per-tag firings of the listed `PARAMS` (all ≤ exhaustive support): `block_hull_collapse` 416,
`carry_kb0` 7757, `carry_kb1` 7719, `const_zero` 51, `iv_hull_collapse` 11, `rule1_skip_t1` 54, `rule2_trim_rem_w`
920, `rule3_cap_prefix_skip` 86, `rule4_normal_kb0` 7186, `rule4_normal_kb1` 6908, `rule4b_1step_kb0` 98,
`rule4b_1step_kb1` 92, `rule4b_multistep_kb1` 52, `rule4b_pend_skip` 299, `rule5_guarded` 971, `rule5_unguarded` 3;
the `rule5b_*`, `rule5_t1_dom` and `rule3_only_msb_ge` tags fire only in the exhaustive cases.

**No padding in the query (kinds 2, 3).** Exhaustive single-gate replacement scans of the folded query circuit (all
outputs `v'` and `q_2`, every rank and every mask, replacements `{0, 1, a, ¬a, b, ¬b}`, NOTs `{0, 1, a}`) find **0**
replaceable gates at `(m, D) = (7, 4)` (71 gates) and `(11, 6)` (311 gates) (`odcfold.py`, described in §B.6). For the
listed sizes the unranking part is the starter's uniform construction at `(m, D')` (the same status as the
starter's own `10^20` instance), plus `m` XNOR gates which are outputs. Every query bit is used: server `j` reads at
addresses depending on every `q_{j,p}` (through `κ_p`), and the client's masks depend on every `z_p` and `q_{2,p}`.

### B.4.4 Reconstruction: `G_R`

Inputs: `v'`, `z`, `q_2` (client state, from the query circuit), the 15 wires of `c`, and the answers: `A^1_E`
(`|E| ≤ r1`) and `A^2_E` (`|E| ≤ r2`), `w` wires each. Literals are signed wires; every negation is absorbed in the
consuming gate's table (no NOT gate is built; asserted by the tests).

1. **Subset predicates `π_E = [E ⊆ S] = Π_{p∈E} ¬v'_p`** for `|E| ≤ r1`: `π_{{p}}` is the literal `¬v'_p` (no gate);
   for `|E| ≥ 2`, `π_E = π_{E \ {max E}} ∧ ¬v'_{max E}`, one gate: `Σ_{s=2..r1} C(m, s)` gates (shared by both servers'
   masks since `r2 < r1`).
2. **Thresholds** (`build_thresholds(u, k_min, k_max)`), on `u = z` with `[k_min, k_max] = [D − r1, D + r1]` and on
   `u = q_2` with `[D − r2, D + r2]`, outputs `T_k = [|u| ≥ k]`. Recurrence over the bits `u_0, …, u_{m−1}`: after bit
   `p`, `t_j = [|u_0 … u_p| ≥ j]` is built only for `max(1, k_min − (m − p − 1)) ≤ j ≤ min(p + 1, k_max)`;
   `t'_j = t_j ∨ (t_{j−1} ∧ u_p)`, where `t_j` below the window is replaced by the constant 1 and above `p + 1` is the
   constant 0 (the builder folds constants). *Correctness:* `[|u| ≥ k] = ⋁_j t_j(prefix) ∧ [|suffix| ≥ k − j]`; a
   term with `j < k_min − (m − p)` has `k − j > m − p ≥ |suffix|`, so it is 0 whether `t_j` is exact or 1, and indices
   above `k_max` never feed indices `≤ k_max`. `Th(m, k_min, k_max)` is the built size (`Th(23,6,18) = 456`,
   `Th(23,7,17) = 434`, `Th(39,10,30) = 1320`, `Th(39,11,29) = 1282`, `Th(43,11,33) = 1606`, `Th(43,12,32) = 1564`).
   `D ± r ∈ [1, m]` always, and every `k ∈ [k_min, k_max]` is used (step 3).
3. **Heaviness `h_E = [|u ⊕ 1_E| ≥ D]`** for `|E| ≤ ρ` (server 1: `u = z`, `ρ = r1`; server 2: `u = q_2`,
   `ρ = r2`), by `build_heaviness`. With `e = |E|` and `k = |u ∩ E|`, `|u ⊕ 1_E| = |u| + e − 2k`, so
   `h_E = T_{D−e+2k}`. Counters `u_j(E) = [|u ∩ E| ≥ j]` (`1 ≤ j ≤ e`) are extended from those of `E \ {max E}` with
   `p = max E`: `u_1 = u'_1 ∨ u_p`, `u_j = u'_j ∨ (u'_{j−1} ∧ u_p)` (`2 ≤ j < e`), `u_e = u'_{e−1} ∧ u_p`, which is
   `2e − 2` gates for `e ≥ 2` and none for `e = 1` (`u_1 = u_p`). Then
   `h_E = T_{D−e} ∧ Π_{j=1..e} (¬u_j(E) ∨ T_{D−e+2j})`: `e` gates `(¬x ∨ y)` and `e` ANDs, `2e` gates; `h_∅ = T_D`.
   *Correctness:* the factor `j` is `1` for `j > k` and `T_{D−e+2j}` for `j ≤ k`; thresholds are monotone
   (`T_a ≥ T_b` for `a ≤ b`), so the product is `T_{D−e+2k}` (and `T_{D−e}` when `k = 0`). *Count:* the counters of
   the prefix sets `E = {0, …, e − 1}` (`2 ≤ e ≤ ρ`) are exactly the threshold recurrence's prefix values
   `t_j` after bit `e − 1` (the window then contains all `1 ≤ j ≤ e`, since `k_min − (m − e) < 1` and `k_max ≥ e`), so
   the builder merges these `Σ_{e=2..ρ} (2e − 2) = ρ(ρ − 1)` gates with threshold gates. No other merges occur (all
   other gates have distinct input pairs). Total `H(m, D, ρ) = Σ_{e=2..ρ} C(m, e)(2e − 2) + Σ_{e=1..ρ} C(m, e)·2e −
   ρ(ρ − 1)` beyond the thresholds.
4. **Masks** `μ_E = π_E ∧ h_E` for `E ≠ ∅` (one gate each, absorbing literal polarities): `(V1 − 1) + (V2 − 1)`
   gates; `μ_∅ = h_∅ = T_D`.
5. **Block terms** `μ_E ∧ A_{E,c'}` for every block and copy position `c'`: `w·(V1 + V2)` gates.
6. **Accumulation**: bitwise XOR of the `V1 + V2` masked blocks: `w·(V1 + V2 − 1)` gates.
7. **Selection** of bit `c` by the reference tree `M(w, 1) = 3(w − 1)`.

Summing: `G_R = Σ_{s=2..r1} C(m, s) + Th1 + Th2 + H(m, D, r1) + H(m, D, r2) + (V1 − 1) + (V2 − 1) +
w(2(V1 + V2) − 1) + 3(w − 1)`, as in Theorem B. The output is bit `c` of `⊕_E μ^1_E A^1_E ⊕ ⊕_E μ^2_E A^2_E`, which is
`x_i` by §B.2.

**Checks** (`fold_small_case_test()` (2)–(3)): the built reconstruction circuit's size equals the closed form for
`D = 4, 6` with `w' = 1, 2, 4` copies and for `D = 8` with `w' = 2` (the general-`w` formula, with `3(w' − 1)` the
reference tree); heaviness plus thresholds equal `Th + H` for `D = 4, 6, 8` and both radii, and are evaluated
exhaustively over every `u ∈ {0,1}^m` for `D = 4, 6` against `[|u| ≥ k]` and `[|u ⊕ 1_E| ≥ D]`.

## B.5 The cost theorem (summary)

Collecting §B.4: server `j` has `S_j = w·2^{m−1}`, `R_j = B_j = V_j`, `U_j = C_a,j = w·V_j`, `G_A,j = 2(m − 1)`,
`G_P,j = w·Z(m, D)`, `C_q,j = m`, with `V_1 = V(m, D/2)`, `V_2 = V(m, D/2 − 1)`; the client has `G_Q = Q(m, D − 1)` and
`G_R` as in Theorem B; perfect correctness and privacy. Server 1 dominates, so for a single instance
`W = w·V1 + 2(m − 1)`, `S = w·2^{m−1}`, `C = m + w·V1`, `L = G_Q + G_R`, `P = w·2^{m−1} + w·Z(m, D)`. `costs.py`
evaluates exactly these expressions (`fold_point(D)`), with `Th` and `QF` computed by building the circuits.

## B.6 No padding (rules §5)

- **Kind 1 (storage).** §B.4.1: every stored bit is a non-constant function of the database, is read for some query
  and is an answer output. Light points, whose values are the constant 0, are not stored at all; this is what the
  folding saves.
- **Kind 2 (messages).** Every query bit influences reads (`κ_p`) and the client's masks. Every answer bit feeds a
  block-term AND that is observable: for a block of server 1 at `E`, take an index with `E ⊆ S` and coins with
  `|z ⊕ 1_E| ≥ D` (exists: choose `z` with `z ∩ E = ∅` and `|z| ≥ D`), then the bit enters the output XOR with mask 1;
  similarly for server 2 (`q_2 ⊕ 1_E` heavy, `E ⊆ S`). No two answer bits are equal on all executions (distinct slots,
  `B_j = R_j`, hold distinct non-constant linear forms of the database: the forms `f(y*)` of different heavy points
  are different, since `f(y*)` contains `a_T` for `T ⊆ y*`, and two distinct heavy points are not both supersets of
  exactly the same `D`-sets).
- **Kind 3 (single-gate removal).** For each reconstruction gate and each replacement in `{0, 1, a, ¬a, b, ¬b}` (and
  `{0, 1, a}` for NOTs; there are none), `odcrec.py` searches for a *valid* execution — a rank, a coin string, a copy
  position and a database, propagated through preprocessing, the folded slots, the servers' reads and the circuit —
  on which the output changes. Finding one is an exact certificate that the replacement is invalid. For `D = 4`
  (`m = 7`), over every rank, every mask and every copy position with 24 (`w' = 1, 2`) or 12 (`w' = 4`) databases,
  every one of the 355, 431 and 583 gates (`w' = 1, 2, 4`) has a certificate for every replacement: **0** replaceable
  gates. For `D = 6` (`m = 11`, `w' = 2`, 4254 gates) a first pass over 600 sampled (rank, mask) pairs certified all
  but 553 (gate, replacement) candidates; a second pass over **all** `462 · 2048` (rank, mask) pairs and both copy
  positions (1,892,352 executions, one random database) certified every remaining candidate: **0** replaceable
  gates. Every reconstruction gate is structurally necessary: π-gates feed masks;
  every threshold `T_k` used feeds some heaviness product; counters feed heaviness factors; masks feed block terms;
  block terms feed the XOR accumulation, which feeds the reference tree (exempt). Each mask takes both values on
  valid executions (`E ⊆ S` or not; `|u ⊕ 1_E| ≥ D` or not, with `u` uniform). For the listed sizes the circuits are
  the same uniform constructions (no size-dependent rule), so the structural argument applies unchanged.
- **Kind 4 (duplicate reads).** `B_j = R_j` on every execution (§B.4.2).
- **Kind 5.** No subcircuit adds error or leakage; correctness and privacy are perfect.

## B.7 End-to-end simulation

`fold_simulate(D, w')` simulates the whole protocol: the database (`w'` copies, 64 pseudorandom databases in
parallel), preprocessing by the subset zeta transform, the folded slot layout (asserting that the light member of
each pair evaluates to 0 and that exactly one member is heavy), the query circuit (checking `v'` and `q_2` against
the colex definition), the servers' reads at `slot(q_j ⊕ 1_E)` (asserting distinct slots), and the reconstruction
circuit, against `x_i`. It runs **exhaustively** for `D = 4` (`m = 7`; every rank `s < 35`, every mask `z < 128`, every
copy position, for `w' = 1, 2, 4`) and on 3000 deterministic pseudorandom (rank, mask) pairs for `D = 6` (`m = 11`,
`w' = 2`). All pass.

---

# Part C — direct sums and the claimed candidate

The four nominations (§0) combine the two theorems through rules §5.3: `a` copies of `X` followed by `b` copies of
`Y`, with `L = G_QX + G_QY + D(n, n_X) + E(n, a·n_X) + D(n, n_Y) + Sel(X, a) + Sel(Y, b) + 3` and per-server sums of
`R`, `G_A`, `S`, `C_q`, `C_a`, `G_P` (rules §5.3; the checker `depir_point` implements these formulas and recomputes
every claimed number). Three of them mix many copies of the folded point `f23D12` (`n0 ≈ 4.43·10^10`) with **one**
split-download instance sized to fill the remainder exactly (`a·n_X + b·n_Y = 10^20`) and to meet the storage budget:
folded copies are cheap in `W` per covered bit but cost `S/n0 = 2^{m−1}/C(m, D) ≈ 3.10` stored bits per covered bit,
while split download costs `W = S = n0/2`. The fourth uses only folded points `f39D20` and `f43D22`
(`S/n0 ≈ 3.99` and `4.18`) to stay under `4n`.

**Selection of parameters.** For each budget `σ ∈ {1, 1.1, 2}`, all folded `D ∈ {4, …, 38}` (even) were scanned with
the split instance sized to cover the rest, and the `W`-minimal choice within `S ≤ σn` kept; `D = 12` wins in all
three. For `σ = 4`, all pairs of folded points were scanned; `41576 × f39D20 + 177 × f43D22` beats the best single
folded instance (`44278 × f39D20` copies, `W = 1.347·10^18`) by 2.5%.

**Claimed candidate (claims 1–5).** `(f39D20, 41576, f43D22, 177)`: `W = 1,313,769,748,115,255,540`,
`S = 399,991,704,504,537,972,736` (`3.99992n`), `C = 1,313,769,748,112,080,978`, `L = 3,458,092,522,447,990,808`,
`P = 6,438,633,304,336,530,407,424`; `depir_point` passes with these claimed scores. The other three nominations
are derived by the board from `costs.py` in the same way (each passes `depir_point` locally with the numbers of the table in §0).

**Why these points matter.** The board's only point (the starter headline) has `S ≈ 755.6n`, so no point exists at
`S ≤ σn` for `σ ∈ {1, 1.1, 2, 4}` (rules clause 3, storage-budget records). Within those budgets, the alternatives
from published constructions are split/trivial download (`W = n/2 = 5·10^19`) and finite differences in the
starter's family, whose best direct sums within `4n` reach about `W ≈ 1.9·10^19` (odd `D`, storage `w·2^m`). The
folded scheme stores only heavy points, which lowers `W` within `4n` to `1.31·10^18` (14.6× below the best
starter-family sum and 38× below split download), and within `2n`, `1.1n`, `1n` to `2.74·10^19`, `4.10·10^19`,
`4.25·10^19`.

## D. Code and tests (rules §8.5)

`costs.py` (standard library only, exact integers, deterministic). Entry point: stdin JSON.
`{"mode": "small_case_test", "k": 20}` runs, in about 20 seconds:
1. the starter's unranking tests and branch-coverage assertion against `PARAMS` (§B.4.3);
2. `fold_small_case_test()`: (1) `G_P` by building the zeta transform for `D = 4, 6, 8`; (2) reconstruction size vs.
   closed form; (3) thresholds and heaviness, exhaustive; (4) end-to-end simulation, exhaustive for `D = 4`
   (`w' = 1, 2, 4`) and 3000 pairs for `D = 6`; (5) `QF(m, D) = Q(m, D − 1)` for the listed `D`;
3. `split_small_case_test()` (Part A).
It prints `{"mode": "small_case_test", "passed": true, "checked": 2065021858, "branches_covered": true, …}`.
`{"mode": "size", "k": 20}` prints the six native points in the `depir_point` format and the four nominations.

The scan scripts referred to in §B.4.3 and §B.6 (`odcfold.py`, `odcrec.py`) are not part of the submission; they
implement the certificate search described there (bit-sliced evaluation of the circuit with one gate replaced, over
valid executions generated by the protocol simulation) and can be reproduced from `costs.py`'s builders.

## E. Relation to published work, and what is new

- **Sources.** Finite differences: Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear
  Time and Quasilinear Space* (EUROCRYPT 2026; ePrint 2025/2008), Construction 3.1 (odd `D`, binary field,
  truth-table storage), with `w` copies sharing one query. The circuits for unranking (`build_unrank`), the gate
  builder, the preprocessing count `Z(m, D)` and the unranking tests are the challenge starter's, unchanged. Split
  download is the folklore trivial scheme distributed over two servers.
- **What is new here.** (1) *Folding for even `D` with `m = 2D − 1`:* because `f` is homogeneous of degree `D` and
  `|y| + |ȳ| = 2D − 1`, one of each complement pair is a root of every database polynomial, so the pair can share one
  stored block, halving storage (`w·2^{m−1}`), while the client masks reads of light points using public heaviness
  predicates computed from its own `z` and `q_2`. (2) *Asymmetric radii* `r1 = D/2`, `r2 = D/2 − 1` for even `D`
  (the two servers cover subsets of sizes `≤ D/2` and `≥ D/2 + 1`), with the rank-to-set map routed through the
  complement `(D − 1)`-subset so that the starter's odd-`D` unranking circuit can be reused unchanged.
  (3) Exact circuits and counts for thresholds and heaviness. (4) The mixed direct sums with split download, giving
  the first points at `S ≤ n, 1.1n, 2n, 4n`.
- **Not claimed.** No lower bound or optimality claim; no claim at other sizes.
