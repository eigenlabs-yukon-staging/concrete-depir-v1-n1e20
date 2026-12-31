# Finite differences with compressed answers (shell sums): lower communication and client work

> Written against `rules.md` revision 6.4, sections 2 to 8. The scheme is Henzinger–Ragavan's two-server
> finite-difference construction with odd degree `D`, one 4 KiB record per evaluation point, as in the challenge's
> starter, with the paired client of my earlier submission. The new ingredient is **answer compression**: each server
> reads the same `V(m, r)` blocks as before, but instead of returning them it returns, for every set `F` on a few
> *shells* `|F| = s`, the XOR of the read blocks over the subsets `E ⊆ F` with `|E| ∈ A_s`. When the binomials
> `C(D − e, s − e)` are odd, these *shell sums* still let the client recover the needed finite difference. The answer
> shrinks from `V(m, r)` to `K = Σ_s C(m, s)` blocks (−13.4% for `D = 15`, −14.5% for `D = 19`), and so does the client's
> reconstruction. The price is server answer gates (the shell sums), which raises `W`. Every cost below is exact for
> the circuits described. `costs.py` evaluates the cost theorem, lists 2 native points and nominates 1 direct sum at
> `n = 10^20` (§6).

Notation. `w = 32768` (one block). `C(a, b)` is a binomial coefficient, zero when `b < 0` or `b > a`.
`V(m, r) = Σ_{s=0..r} C(m, s)`. `[m] = {0, …, m−1}`. For `U ⊆ [m]`, `1_U ∈ {0,1}^m` is its indicator vector and
`int(x) = Σ_p x_p 2^p`. All arithmetic on bits is over F₂; ⊕ is XOR. In `costs.py`'s JSON interface and in the `depir_point` check, `k` is the grid exponent (`n = 10^k`, here `k = 20`); it is unrelated to `w`.

## 0. The theorem

**Shell assignment.** For odd `D` and `r = (D − 1)/2`, a *shell assignment* is a list of pairs `(s, A_s)` with distinct
`s ∈ {0, …, r}` and the sets `A_s` partitioning `{0, 1, …, r}`, such that every `e ∈ A_s` has `e ≤ s` and
`C(D − e, s − e)` odd. `costs.py` uses (`SHELLS`, checked by `check_assignment`):

| `D` | assignment `(s, A_s)` | why the binomials are odd |
|---|---|---|
| 15 | `(7, {0,…,7})` | `C(15 − e, 7 − e)` is odd for all `e ≤ 7` (Lucas: `15 = 1111₂`) |
| 19 | `(9, {8, 9})`, `(7, {4, 5, 6, 7})`, `(3, {0, 1, 2, 3})` | `C(11,1) = 11`, `C(10,0) = 1`; `C(15,3) = 455`, `C(14,2) = 91`, `C(13,1) = 13`, `C(12,0) = 1`; `C(19,3) = 969`, `C(18,2) = 153`, `C(17,1) = 17`, `C(16,0) = 1` |

(and, for the tests, `D = 3: (1, {0,1})`; `D = 5: (2, {2}), (1, {0,1})`; `D = 7: (3, {0,…,3})`;
`D = 9: (4, {2,4}), (3, {3}), (1, {0,1})`).

**Theorem.** Let `m`, `D` be integers with `D` odd, `3 ≤ D ≤ m/2`, `r = (D − 1)/2`, and fix a shell assignment. Put
`K = Σ_s C(m, s)`. There is a two-server PIR scheme for databases of `n0 = w·C(m, D)` bits, with perfect correctness
and perfect privacy, whose circuits have, for each server `j ∈ {1, 2}` (both identical),

| Quantity | Value |
|---|---|
| `S_j` | `w·2^m` |
| `R_j = B_j` | `V(m, r)` |
| `U_j` | `w·V(m, r)` |
| `G_A,j` | `m + w·Σ_s Zb(m, s, A_s)` |
| `G_P,j` | `w·Z(m, D)` |
| `C_q,j`, `C_a,j` | `m`, `w·K` |

and, for the client,

    G_Q = Q(m, D)   (the starter's query circuit, unchanged),
    G_R = Pi(m) + w·(3K − 1 − u) + 3·(w − 1),     u = [0 is a shell],

where `Z(m, D) = Σ_{p=0..m−1} Σ_{t=1..min(D, m−p)} C(m−p−1, t−1)·(2^p − V(p, D−t))` (the starter's count),

    Zb(m, s, A) = Σ_{p=0..m−1} Σ_{t ≥ 1, a ≥ 0, t + a ≤ s, s − a ≤ m − p} C(m−p−1, t−1)·C(p, a)
                  · [∃ e ∈ A : t ≤ e ≤ t + a] · [∃ e ∈ A : t − 1 ≤ e ≤ t − 1 + a],
    Pi(m) = Σ_{j=2..s_max} ( C(m, j) if j is a shell, else C(m − (s'(j) − j), j) ),

`s_max` the largest shell and `s'(j)` the least shell above `j`.

**Listed native points** (`costs.py`, `PARAMS`; per-server vector `[S, R, B, U, G_A, G_P, C_q, C_a]`, identical servers):

| id | `n0` | server | `G_Q` | `G_R` |
|---|---:|---|---:|---:|
| `z57D15` | 722,795,936,561,233,920 | `[4722366482869645213696, 305287118, 305287118, 10003648282624, 68352913637433, 70819204901283714170880, 57, 8663395074048]` | 31,212 | 25,990,485,961,713 |
| `z61D19` | 97,315,447,232,756,121,600 | `[75557863725914323419136, 20784896306, 20784896306, 681079482155008, 5226030161690685, 1432409494925265432281088, 61, 582551806771200]` | 46,042 | 1,747,675,812,566,539 |

Components: `z57D15`: `K = C(57,7) = 264385836` (vs `V(57,7) = 305287118`), `Zb(57,7,{0..7}) = 2085965382`,
`Pi = 300674036`. `z61D19`: `K = C(61,9) + C(61,7) + C(61,3) = 17341763505 + 436270780 + 35990 = 17778070275`
(vs `V(61,9) = 20784896306`), `Zb = 156075871545 + 3409800570 + 111628` for shells `9, 7, 3`,
`Pi = 20392187406`.

**Nominated direct sum at `n = 10^20`** (rules §5.3): `(z57D15, 4, z61D19, 1)`, 4 copies of `z57D15` before one copy
of `z61D19`, `4·n_X + n_Y = 100206630979001057280 ≥ n`. Exact costs (the protected checker `depir_point` recomputes
them; this is the headline candidate, claims 1–5):

| `W` | `S` | `C` | `L` | `P` |
|---:|---:|---:|---:|---:|
| 6,220,535,891,525,921 | 94,447,329,657,392,904,273,920 | **617,205,387,067,510** | **1,851,637,756,491,892** | 1,810,133,644,187,793,193,238,528 |

Per server: `R = 4·305287118 + 20784896306 = 22006044778`, `G_A = 4·68352913637433 + 5226030161690685 =
5499441816240417`, `W = 32768·22006044778 + G_A = 721094075285504 + 5499441816240417 = 6220535891525921`;
`C = (57 + 61) + w·(4·264385836 + 17778070275) = 617205387067510`.

Compared with the same direct sum without compression (my earlier paired-client submission:
`W = 721094075285793`, `C = 721094075285622`, `L = 2163304232143322`, same `S` and `P`), `C` and `L` are both
**14.4% lower** and `C·L` is 26.7% lower, while `W` is 8.6× higher: a new trade-off point, not a dominating one.
Against the starter's headline (`C = 1165493500837948`, `L = 4662009571435054`), `C` is 47% and `L` 60% lower.

## 1. The scheme

**Index.** The index `i ∈ [n0]` arrives as `⌈log₂ n0⌉` wires. Its low 15 bits are the copy number `c = i mod w`, the
rest the rank `s = ⌊i/w⌋ ∈ [C(m, D)]` (wiring). The rank names the `s`-th `D`-subset `S ⊆ [m]` in colex order.

**Polynomials.** Copy `c` defines `f_c(y) = ⊕_{|T| = D} a^c_T Π_{p∈T} y_p` with `a^c_T = x_{w·rank(T) + c}`.

**Stored structure (both servers identical).** Block `int(y)` holds `f_0(y), …, f_{w−1}(y)` for every `y ∈ {0,1}^m`:
`S_j = w·2^m`.

**Query.** The client computes `v = 1_S`, draws `z` uniform on `{0,1}^m`, and sends `q_1 = z`, `q_2 = z ⊕ v`.

**Answer.** Server `j` reads, for every `E ⊆ [m]` with `|E| ≤ r`, the block `g_j(E) = f(q_j ⊕ 1_E)` (`V(m, r)` reads,
bitwise over the `w` copies). For every shell `(s, A_s)` and every `F ⊆ [m]` with `|F| = s` (shells in list order,
sets in lexicographic order) it outputs the block

    out_j(F) = ⊕_{E ⊆ F, |E| ∈ A_s} g_j(E).

The answer is these `K` blocks, `C_a,j = w·K` bits.

**Reconstruction.** For every answered `F`, `π_F = [F ⊆ S]`. The client XORs, bitwise, `π_F·(out_1(F) ⊕ out_2(F))`
over all answered `F` and outputs bit `c`.

## 2. Correctness

Fix the database, index (`c`, `S`, `|S| = D`) and `z`.

**Lemma 1 (finite difference).** `⊕_{U ⊆ S} f_c(z ⊕ 1_U) = a^c_S` (the starter's Lemma 1: by linearity, a monomial
`Π_{p∈T} y_p` with `|T| = D` contributes iff `S ⊆ T`, i.e. `T = S`, and then contributes 1).

**Lemma 2 (shell sums).** For each server `j`, `⊕_{F answered, F ⊆ S} out_j(F) = ⊕_{E ⊆ S, |E| ≤ r} g_j(E)`.

*Proof.* Expanding, the left side is `⊕_{(s, A_s)} ⊕_{E ⊆ S, |E| ∈ A_s} μ(E, s)·g_j(E)`, where `μ(E, s)` is the number of
`F` with `E ⊆ F ⊆ S` and `|F| = s`, namely `C(D − |E|, s − |E|)`. By the definition of a shell assignment this is odd
for `|E| ∈ A_s`, so every `E ⊆ S` with `|E| = e` appears exactly once mod 2, in the unique shell whose `A_s` contains
`e`; and the `A_s` partition `{0, …, r}`. ∎

**Lemma 3 (coverage, the starter's Lemma 2).** `{z ⊕ 1_E : E ⊆ S, |E| ≤ r}` and
`{q_2 ⊕ 1_E = z ⊕ 1_{S∖E} : E ⊆ S, |E| ≤ r}` list `{z ⊕ 1_U : U ⊆ S}` exactly once (`|U| ≤ r` vs. `|U| ≥ r + 1`,
`D = 2r + 1`).

Hence `⊕_F π_F (out_1(F) ⊕ out_2(F)) = ⊕_{F ⊆ S} out_1(F) ⊕ ⊕_{F ⊆ S} out_2(F) = ⊕_{U ⊆ S} f(z ⊕ 1_U)` bitwise (Lemmas 2,
3), whose bit `c` is `a^c_S = x_i` (Lemma 1), for every database, index and coins: correctness is perfect.

## 3. Privacy

Server `j`'s view is `DS_j` and `q_j`; its reads and answer are deterministic functions of them. `q_1 = z` and
`q_2 = z ⊕ v` are each uniform for every index. Privacy is perfect.

## 4. Circuits and exact gate counts

A gate is any function of at most two input bits (cost 1); wires, fan-out and constants are free (rules §3). The gate
builder folds constants, single-argument tables, equal/complementary inputs, and merges identical gates; counts are
gates feeding an output.

### 4.1 Preprocessing: `G_P,j = w·Z(m, D)`

Per copy, start from `F(y) = a_y` when `|y| = D` (an input wire) and `F(y) = 0` otherwise (a constant). For
`p = 0, …, m−1` in turn, and every `y` with `y_p = 1`, replace `F(y)` by `F(y) ⊕ F(y ⊕ e_p)`. This is the subset
zeta transform; at the end `F(y) = ⊕_{T ⊆ y, |T| = D} a_T = f(y)`.

A step charges a gate exactly when both inputs are non-constant; otherwise the XOR is a wire or a constant.
Before step `p`, `F(y)` is the XOR of `a_T` over the `D`-sets `T` that agree with `y` on coordinates `p, …, m−1` and
lie inside `y` below `p`. So `F(y)` is non-constant iff, with `t = |y ∩ {p, …, m−1}|` and `a = |y ∩ {0, …, p−1}|`,
`t ≤ D` and `a ≥ D − t`. Step `p` combines `y` (with `y_p = 1`, upper weight `t ≥ 1`) and `y ⊕ e_p` (upper weight
`t − 1`, same lower part). Both are non-constant iff `t ≤ D` and `a ≥ D − t + 1`. Counting the upper part
(`y_p = 1` and `t − 1` more of the `m − p − 1` coordinates above `p`) and the lower parts of weight at least
`D − t + 1` gives `Z(m, D)` charged gates per copy. Their input pairs are distinct, so no two gates merge. The
`w` copies are independent, giving `w·Z(m, D)`. Every output is written to the structure (`S_j` bits), and every
block can be read (any `y` is a possible `q_j ⊕ 1_E`), so no stored bit is padding.


### 4.2 Answer: `G_A,j = m + w·Σ_s Zb(m, s, A_s)`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`

*Reads.* The read for `E` uses the address `int(q_j ⊕ 1_E)`: bits `q_{j,p}` for `p ∉ E`, `¬q_{j,p}` for `p ∈ E`
(constant base 0). `¬q_{j,p}` is computed once per `p`: `m` NOT gates, all used since `r ≥ 1`. There are `V(m, r)`
read nodes with distinct addresses for every `q_j`: `R_j = B_j = V(m, r)`. Every read bit feeds the shell-sum circuit
and influences some answer bit (below), so `U_j = w·V(m, r)`.

*Shell sums* (`build_shell_zeta`, per copy position, the `w` copies independent). For a shell `(s, A)`: start from
`φ(G) = g(G)` for `|G| ∈ A` (a read wire) and `φ(G) = 0` (constant) for the other `G` with `|G| ≤ s`. For
`p = 0, …, m − 1` in turn, and every `G` with `p ∈ G` and `|G| ≤ s`, set `φ(G) ← φ(G) ⊕ φ(G ∖ {p})`. This is the subset
zeta transform restricted to sets of size at most `s` (a set of size `≤ s` only ever reads sets of smaller size), so
finally `φ(F) = ⊕_{E ⊆ F, |E| ∈ A} g(E)` for every `|F| ≤ s`; the outputs are `φ(F)` for `|F| = s`.

*Exact count.* Before step `p`, `φ(G)` is the XOR of `g(E)` over the `E` with `|E| ∈ A` that agree with `G` on
`{p, …, m − 1}` and are contained in `G` below `p`. With `t = |G ∩ {p, …, m−1}|` and `a = |G ∩ {0, …, p−1}|`, it is
non-constant iff some `e ∈ A` has `t ≤ e ≤ t + a`. Step `p` at `G ∋ p` (upper weight `t ≥ 1`) combines `φ(G)` and
`φ(G ∖ p)` (upper weight `t − 1`, same lower part); the builder charges a gate iff both are non-constant. The two
operands are XORs over disjoint non-empty sets of read wires (`E ∋ p` vs. `E ∌ p`), so the result is a non-constant
function different from both, and all charged gates have distinct input pairs (no merges). A charged gate feeds an
output iff its set can still grow to size `s` through later steps: the value at `G` after step `p` flows to `φ(G)`'s
final value and, through steps `p' > p` with `p' ∉ G`, to supersets `G ∪ {p'}`; reaching size `s` needs
`s − |G|` coordinates above `p` outside `G`, i.e. `s − (t + a) ≤ (m − p − 1) − (t − 1)`, i.e. `s − a ≤ m − p`; and
`|G| = t + a ≤ s`. Counting the sets `G` by `(p, t, a)` — `C(m − p − 1, t − 1)` choices above `p`, `C(p, a)` below —
gives exactly `Zb(m, s, A)` gates per copy and shell. `costs.py` checks `Zb` against the built transform for 10
`(m, s, A)` and inside every end-to-end simulation (§4.5).

So `G_A,j = m + w·Σ_s Zb(m, s, A_s)`. For the listed points: `G_A(z57D15) = 57 + 32768·2085965382`,
`G_A(z61D19) = 61 + 32768·(156075871545 + 3409800570 + 111628)`.

### 4.3 Query: `G_Q = Q(m, D)`

The circuit takes the rank `s` (`b = ⌈log₂ C(m, D)⌉` wires) and outputs `v = 1_S` and `q_2 = z ⊕ v`.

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
- **Query.** `q_2 = z ⊕ v`, one XOR (or XNOR if a primary output `v_p` is emitted as a negated wire) per coordinate.

The gate builder (`Circuit.gate`) folds constant inputs, single-argument truth tables, equal inputs `f(x, x)`, and
complementary inputs `f(x, ¬x)` / `f(¬x, x)` to the resulting constant, wire, or NOT (cancelling double negations
`¬(¬x) = x`), canonicalizes argument order, and merges identical gates. `Q(m, D)` is the number of gates that feed an
output, and `costs.py` computes it by building this circuit (`build_query`) via one uniform code path at every `(m, D)`.
The construction is deterministic, so `Q` is a fixed integer for each `(m, D)`; it is a procedure-defined count
(rules §3, §8).


**Query facts used here.** The query circuit, its correctness proof (above), and its tests are the challenge
starter's, unchanged. `Q(57, 15) = 31212`, `Q(61, 19) = 46042`. `costs.small_case_test()` (the starter's test)
exhaustively verifies the circuit on the 10 `SMALL_CASES` on every rank and every mask, checks the invariant
(I1)–(I3) mechanically at every step and rank, runs the supplementary `REGIME_CASES`, and asserts
(`branch_coverage_report(SMALL_CASES, PARAMS)`) that every rule-level construction tag fired by the listed
`PARAMS = [(57, 15), (61, 19)]` is fired by the exhaustive cases (`missing == []`). Firings at the listed `PARAMS`:
`block_hull_collapse` 1438, `carry_kb0` 15829, `carry_kb1` 14480, `const_zero` 34, `iv_hull_collapse` 14,
`rule1_skip_t1` 84, `rule2_trim_rem_w` 1344, `rule3_cap_prefix_skip` 346, `rule4_normal_kb0` 14336,
`rule4_normal_kb1` 13354, `rule4b_1step_kb0` 84, `rule4b_1step_kb1` 82, `rule4b_multistep_kb1` 33,
`rule4b_pend_skip` 163, `rule5_guarded` 1424, `rule5_unguarded` 4 (the other tags fire only in the exhaustive cases).
Source-line and bytecode-instruction tracing (`sys.settrace` with opcode events over every `costs.py` function run
by `build_query`) finds 0 lines and 0 instructions executed at these `PARAMS` that the exhaustive cases do not also
execute. As in the starter (whose own `10^20` instance `(60, 19)` has the same status), the query circuits at these
two sizes are covered by the uniform structural construction; the starter's proof records exhaustive single-gate
restricted-ODC verification of the query circuit for all 83 odd-`D` pairs with `C(m, D) ≤ 50,000` and witness
certification for 6 larger instances. No further certification is claimed for `(57, 15)` and `(61, 19)`.

### 4.4 Reconstruction: `G_R = Pi(m) + w·(3K − 1 − u) + 3(w − 1)`

Inputs: `v` (the client state from the query circuit), the 15 wires of `c`, and the answers `out_1(F)`, `out_2(F)`
(`w` wires each) for the `K` answered sets `F` (`build_z_reconstruct`).

1. **Predicates `π_F = [F ⊆ S] = Π_{p∈F} v_p`.** `π_∅ = 1`, `π_{{p}} = v_p` (wires). For `|F| ≥ 2`,
   `π_F = π_{F ∖ {max F}} ∧ v_{max F}`, built on demand (memoized) for the answered `F` and, recursively, the prefixes
   they need. A `j`-set `G` (`j ≥ 2`) is built iff `j` is a shell or `G` is the prefix (repeated removal of the maximum)
   of an answered set of the least shell `s' > j`, i.e. `max G ≤ m − 1 − (s' − j)`; larger shells only impose
   stronger conditions. This gives `Pi(m) = Σ_{j=2..s_max} (C(m, j) or C(m − (s'(j) − j), j))` AND gates with distinct
   input pairs, each feeding a mask (directly, or through a chain of further π-gates ending at an answered set).
2. **Pairing** `B_F = out_1(F) ⊕ out_2(F)`, bitwise: `w·K` gates (both servers answer the same `F` with the same
   mask `π_F`, because both use radius `r` and the same shells).
3. **Masking** `π_F ∧ B_F` for `F ≠ ∅`: `w·(K − u)` gates (`u = 1` iff the empty set is answered, i.e. shell 0 is used;
   `u = 0` for both listed points).
4. **Accumulation**: XOR of the `K` masked blocks, bitwise: `w·(K − 1)` gates.
5. **Selection** of bit `c`: the reference tree `M(w, 1) = 3(w − 1)` on the 15 wires of `c`.

Total `G_R = Pi(m) + w·(3K − 1 − u) + 3(w − 1)`; no NOT gate is built. The output is bit `c` of
`⊕_F π_F (out_1(F) ⊕ out_2(F)) = x_i` (§2). `costs.py` checks the built size against this formula for
`(m, D) ∈ {(6,3), (8,3), (10,5), (12,5), (14,7), (18,9), (19,9)}` with `w' ∈ {1, 2, 4}` copies (the formula with `w'`
in place of `w`), and in every end-to-end simulation.

For the listed points: `G_R(z57D15) = 300674036 + 32768·(3·264385836 − 1) + 98301 = 25990485961713`;
`G_R(z61D19) = 20392187406 + 32768·(3·17778070275 − 1) + 98301 = 1747675812566539`.

### 4.5 End-to-end tests and single-gate replacement certificates

**End-to-end simulation** (`z_simulate`, inside `small_case_test`). Bit-sliced over **all** masks `z ∈ {0,1}^m` at
once: random databases (`w'` copies), preprocessing by the subset zeta transform, the servers' reads at `q_j ⊕ 1_E`,
the servers' shell-sum circuits (as built by `build_shell_zeta`), and the client's reconstruction circuit, compared
with `x_i`. Cases: `(6,3)` with `w' = 1, 2`; `(7,3)` with `w' = 4`; `(10,5)` with `w' = 2` — every rank, every mask,
every copy position, two databases each; `(14,7)` (`D = 7`, one shell `s = 3` with `A = {0,…,3}`, the same structure
as `D = 15`) with `w' = 2` on 200 sampled ranks and every mask; `(18,9)` (`D = 9`, three shells, as for `D = 19`) with
`w' = 2` on 2 sampled ranks and 1024 deterministic sampled masks. Each asserts the `Zb` and `G_R` counts. Total
7,469,599 output checks; all pass. The whole `small_case_test` run (starter tests plus these) takes about 14 s and
peaks at about 63 MB of memory (measured with `/usr/bin/time`), well inside the 120 s / 512 MB sandbox limits.

**No padding (rules §5).** For each gate and each replacement in `{0, 1, a, ¬a, b, ¬b}` (no NOT gates are built in
these circuits), I searched for a *valid* execution — rank, coins, copy position and database, propagated through
preprocessing, reads, the shell-sum circuit and the client — on which an output changes. Finding one is an exact
certificate. Results: the shell-sum circuits for `(6,3)`, `(7,3)`, `(9,3)`, `(10,5)` (all masks, 4–8 databases) and
for `(14,7)` (1272 gates, all 16384 masks, 2 databases): **0** replaceable gates; the reconstruction circuits for
`(6,3)` with `w' = 1, 2`, `(7,3)` with `w' = 2`, `(8,3)` with `w' = 4`, `(10,5)` with `w' = 2` (every rank, every mask):
**0** replaceable gates. Structurally: every shell-sum gate is an XOR of two non-constant values over disjoint sets
of reads, and lies on a path to an output (the reachability condition of §4.2 is part of the count); every
π-gate feeds a mask, every pairing XOR feeds a mask (or the accumulation), every mask feeds the accumulation, and
the accumulation feeds the reference tree (exempt). The constructions are uniform in `(m, D)`, so the same
structure holds at the listed sizes. Every query bit is used (addresses, and `v` in the masks); every answer bit
feeds a pairing XOR whose mask is 1 for some index; every read bit feeds the shell sums (each `E` with `|E| = e ∈ A_s`
lies in some answered `F`, `|F| = s ≥ e`, and enters its sum). Every stored bit is read for some query (kind 1).

## 5. The cost theorem

Collecting §4: per server `S_j = w·2^m`, `R_j = B_j = V(m, r)`, `U_j = w·V(m, r)`,
`G_A,j = m + w·Σ_s Zb(m, s, A_s)`, `G_P,j = w·Z(m, D)`, `C_q,j = m`, `C_a,j = w·K`; client `G_Q = Q(m, D)`,
`G_R = Pi(m) + w(3K − 1 − u) + 3(w − 1)`; perfect correctness and privacy. Both servers are identical, so

    W = w·V(m, r) + m + w·Σ_s Zb(m, s, A_s),  S = w·2^m,  C = m + w·K,  L = G_Q + G_R,  P = w·2^m + w·Z(m, D).

`costs.py` evaluates exactly these (`zpoint(m, D)`).

## 6. Native points and the nominated direct sum

Two native points, `z57D15` and `z61D19` (§0 table), and one nomination `(z57D15, 4, z61D19, 1)` at `n = 10^20`
(rules §5.3; perfect parts, so `ε_c = ε_p = 0`). Its costs (§0) follow from the per-point values by rules §5.3:
per-server sums of `R`, `G_A`, `S`, `C_a`, `G_P`, `C_q = 57 + 61`, and
`L = G_QX + G_QY + D(n, n_X) + E(n, 4n_X) + D(n, n_Y) + Sel(X, 4) + Sel(Y, 1) + 3`; `depir_point` passes with the
claimed scores. The board also derives the copies conversions of the two points.

**Why this point.** It is the same database split as my paired-client headline (`(57,15)×4 + (61,19)`), the lowest-`C` and
lowest-`L` candidate submitted so far (it is under review; the board itself holds only the starter's point). Compressing the answers lowers both by 14.4% (to `C = 6.172·10^14`, `L = 1.852·10^15`),
more than the 10% margin of rules §6.1 clause 2, and lowers `C·L` by 26.7%, at an 8.6× higher `W`. It is undominated
(no board or submitted point has `C` or `L` this low). The shell choice for `D = 19` minimizes `G_A` among the assignments with
the same `K` (moving sizes 4, 5 to shell 7 instead of 9 lowers `Σ Zb` from `1.787·10^11` to `1.595·10^11`). A scan
of all odd `D` and all two-type direct sums with `S ≤ 1000n` and `a ≤ 63` found no lower `C` than this sum.

## 7. Relation to published work, and what is new

- **Sources.** Henzinger and Ragavan, *Two-Server Private Information Retrieval in Sublinear Time and Quasilinear
  Space* (EUROCRYPT 2026; ePrint 2025/2008), Construction 3.1 (odd `D`, binary field, truth-table storage, `w` copies).
  The query circuit, gate builder, preprocessing count and their tests are the challenge starter's; the paired
  client (XOR of the two servers' blocks before masking) is from my earlier submission.
- **What is new here.** Answer compression by shell sums: the answer is the set of sums
  `⊕_{E ⊆ F, |E| ∈ A_s} f(q ⊕ 1_E)` over `|F| = s`, valid whenever every size `e` is assigned to a shell `s ≥ e` with
  `C(D − e, s − e)` odd (Lemma 2, a parity count in the Johnson scheme; for `D = 2^k − 1` a single shell `s = r`
  suffices by Lucas' theorem). With it, `C_a` drops from `w·V(m, r)` to `w·K` and the client's reconstruction
  shrinks accordingly; the server pays `w·Σ Zb` XOR gates for a size-truncated subset zeta transform, with an exact
  closed-form count. The starter mentions "answering with a basis of the ball values" as unexplored; this is a
  concrete, exactly costed instance of that idea.
- **Not claimed.** No optimality; `W` is worse than the uncompressed scheme.
