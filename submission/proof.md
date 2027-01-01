# Affine and rectangular tables for repeated groups

## 1. Single-point theorem and ordered labels

Use only the tuple below, with the stated pad conversion at 10^20. Set p = 2^e, b = ap, m = hb. There are h groups of b letters. A symbol is numbered gb+vp+s for group g, high digit v below a and suffix s below p. All indices start at zero. The pair (g,v) is called its high position.

    h=15,a=69,e=13,b=565248,d=1,t=1105,Q=565259,c=73,w=32768,n0=100861024611996794880

Each of d components has one bit per unordered triple of symbols with three distinct high positions and at least two different groups. The native count is

    n₀ = d [binom(ha,3) − h binom(a,3)] p³.

First order the high positions, then append three independent e-bit words to the rank, first role most significant. The upper rank is in component-major order, then digits A and F below a, then x below S₀ = aL − binom(h,2), last field fastest, with L = binom(h+1,3). Write x = zL + y. Decode y as a colex triple i < j < k from the integers 0 through h by y = binom(k,3)+binom(j,2)+i.

* If k < h use high positions (i,A), (j,z), (k,F), in that role order.
* If k = h put u = floor(a/2). Use groups (i,i,j) for z < u and (j,j,i) otherwise. Take high digits A, A+1+(z mod u) reduced modulo a, and F in that order.

The final z bucket has binom(h,3) elements and excludes precisely k = h. For the repeated-group case, z ranges from 0 through 2u−1. Of the two orientations of two distinct high digits, exactly one has cyclic distance in 1 through u because a is odd. Therefore all legal high-position triples occur once, so d a² S₀ = n₀/p³. The three unrestricted suffixes then cover the exact stated domain.

Let E be the m-bit label indicator. Send m independent fair bits Y to the first server and Y XOR E to the second. For each component view the data bits as coefficients of the binary multilinear cubic supported on the allowed triples. Each server returns the first derivatives of each component cubic at its query in component then symbol order. There are no hints, server coins or adaptive steps.

Retain the physical E wires. XOR corresponding answers, AND each difference with the associated E bit and XOR these terms in symbol order by a running sum within each component. The sole sum is the output. There are no component flags or mask gates. GR = 3m−1 = 25,436,159.

For each record {i,j,k} the coefficient in its within-component sum is the cyclic sum of E_i(E_j Y_k + E_k Y_j + E_j E_k). Cross terms appear twice and the triple term three times. This gives E_i E_j E_k, the desired label equality. Reconstruction is always correct and each full query alone is uniform for every index. Thus correctness and one-server privacy are perfect.

## 2. Pair partition and physical layout

Set Δ = Q−b. Use the prime field modulo Q, whose primality is checked by trial division. Each pair (u,v) of residues gives one line. In group g compute the ordinary residue

    y_g = (u + gv − c g²) mod Q.

If y_g < Δ omit the group. Otherwise designate its letter y_g − Δ. Inverting the two linear equations for two prescribed symbols is possible and unique since the groups differ modulo Q. Thus every cross-group pair occurs together exactly once. Write f_r for the number of lines with r present groups. The exact histogram, indexed from zero through h, is

    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12705, 93242325, 319424482051]

Here is a way to count without iterating over Q² lines. For every pair of distinct groups j < g and every pair of residues in [0,Δ), solve for the unique (u,v) giving those two residues. Increment that line's counter. A line with i ≥ 2 omitted groups receives exactly binom(i,2) increments, so the distinct positive counter values determine the corresponding frequencies f_(h−i). Every group is omitted in ΔQ lines since v is free and u is then forced by the residue. Subtract the omissions already accounted for from hΔQ to get f_(h−1), then take the remainder from Q² to get f_h. This is the histogram procedure in costs.py. In particular f_1 and f_2 vanish. Skip empty lines. There remain T = Q²−f_0 tiles, each with at least three present groups, in lexicographic order of (u,v). This deletion preserves every pair.

These are the transverse tiles. For each output symbol o and component, sum the records on o and two selected designated symbols. A symbol is selected if its query bit is one. Exclude the designated symbol of o's group **only** when it has the same high digit as o. A different high digit in that group is allowed.

Now take the J = h binom(a,2) unordered pairs of high positions within the same group, in order of group then high digits. Split each high position's p suffixes into t consecutive chunks of lengths l_i = floor(p/t)+[i < p mod t]. For every high-position pair and each of its t² ordered chunk pairs use a rectangular tile on the two chunks, giving all edges between them. List these tiles after all transverse tiles, in order of high-position pair then chunk indices. Return positions only for outputs o outside the common group. Each such position holds the XOR of records through o and a selected edge. Every record occurs at every required derivative coordinate. Given the output o, the two other symbols belong either to different groups with a unique line, or to distinct high positions in one group with a unique rectangle. In both cases the output is included by the label restrictions. All selected edges used at that output yield legal labels. Fold the included tile positions by XOR in tile order separately at every coordinate.

Key wires are the designated bits of present groups in increasing group order for a transverse tile, or all bits of the first chunk followed by all bits of the second chunk for a rectangular tile, in increasing suffix order. First key bit least significant. A row is in component then symbol order on the included outputs. Write w = 32,768, z = ceil(dm/w), v = ceil(d(m−b)/w). A transverse row has z stripes and a rectangular row has v stripes, using consecutive w-bit intervals and a possibly short final interval. The stored blocks are ordered by tile, stripe, then increasing key. For each stripe of a tile, reserve 2^key_length consecutive blocks, with fixed base equal to the sum of previous reservation lengths. Give one read node exactly these key wires as its offset, with that base. Every key is possible, ranges are disjoint and no address or routing gates are needed. Put each fragment at offset zero. Removing an internal gap bit would make the next fragment straddle blocks. Charge gaps in full and truncate only the final block beyond its last useful bit. Every used position feeds a chain even if a particular entry is zero.

Put B₀ = sum_i 2^(l_i). A pair of chunks contributes 2^(l_i+l_j) keys so the sum per high-position pair is B₀². The final fragment has d(m−b)−(v−1)w useful bits. Exact counts are

    blocks = z sum_{r=3}^h f_r 2^r + v J B₀²
    S = (blocks−v)w + d(m−b)
    B = R = Tz + Jt²v
    U = d[Tm + Jt²(m−b)]
    GA = U − dm,   Cq = m,   Ca = dm.

## 3. Exact preprocessing

For a transverse clique at fixed component and output o, the empty set and singletons give zero. Each selected pair gives a raw data bit. For a larger selected set XOR the clique dropping the largest group and the star from that largest member to all others. A star on at least two leaves recursively drops its largest leaf and adds that incident record. A one-leaf star is raw. Compute in increasing size sharing equal supports. With j eligible groups there are H(j) = 2^j − 1 − j − binom(j,2) nontrivial cliques and equally many stars. In a tile of r present groups there are rp choices of output with r−1 eligible groups and m−rp with r.

A clique identifies o by the common intersection of its records, then fixes the selected symbols, two of which determine its tile. A star has two common symbols, its centre and o. Any two leaves still identify the line. The only duplicate is swapping o and centre when both are designated and every leaf is below both. This has the same two parents because the dropped leaf is the same. With lesser common group of rank i among the r present groups there are r−1−i greater choices and 2^i−1−i possible leaf subsets.

For an inner rectangle at fixed output o, build all nonempty subrectangles. First build those with one selected symbol on the first side by dropping the last selected symbol on the other side recursively. Then for larger first subsets, remove the last selected row and add it back from this first collection. A singleton edge uses the raw wire. Each other nonempty rectangle uses exactly one XOR and drives a stored entry. For sides of size l_i,l_j the count is (2^(l_i)−1)(2^(l_j)−1) − l_i l_j. Its sum over chunk pairs is (B₀−t)² − p².

Each rectangle record identifies the repeated group and its external o. Removing o gives the edge set and hence the subrectangle uniquely. No transverse support duplicates a rectangular one. With a single common symbol the other pairs are from different groups for the transverse clique and a single group for the rectangle. With two common symbols the transverse leaves have different groups and the rectangular leaves have the same group. Therefore

    D(r) = sum_{i=0}^{r−1} (r−1−i)(2^i−1−i)
    GP = d sum_{r=3}^h f_r [2(rp H(r−1)+(m−rp)H(r)) − D(r)]
         + d(m−b)J[(B₀−t)²−p²].

## 4. Index compiler and client count

The only procedure-defined count I is for the upper rank. Decode the binary upper index with (d a² S₀ − 1).bit_length wires, low bit first. The three unrestricted suffixes are separate input words. When d exceeds one first extract the component by radix d. Extract A and F by two radix a divisions. In each such stage divide into equal intervals of width n/radix for the current count n. Finally at count S₀ use a stage with a buckets of width L and the last shortened, followed within that stage by the colex decoding of y.

1. Put r equal to the specified interval width. Form comparisons at jr for j from 0 to radix inclusive with end comparisons true and false. For a positive internal threshold start with the input bit at its least significant set position. Visit higher positions in increasing order, AND for a set threshold bit and OR otherwise. At each step the result tests the comparison of the processed low bits. AND each comparison with the negation of the next to get digit flags.
2. For each low bit needed for r possible remainders OR the flags whose interval start has that bit set, in adjacent pairs by rounds carrying odd tails. Subtract this number from the input modulo the retained width. For bits a,b and borrow z output (a XOR b) XOR z and propagate ((NOT a) AND b) OR ((NOT (a XOR b)) AND z). Exactly the selected interval start is subtracted, giving the residual in [0,r). Keep the flags, pass the residual to the next stage and replace n by r.
3. Decode the final group rank in the final arithmetic stage. For degree p = 3,2,1 form intervals with starts binom(j,p) for j from p−1 through h+p−3. Use the same comparison, interval and residual method with a false comparison at the final exclusive upper bound. Keep flags in each degree and omit the final subtraction. Consecutive starts differ by binom(j,p−1), proving the colex decoding.

With the x stage's decoded flags I,J₁,K for i,j,k and Z for z, let B₁ = K[h], left = B₁ AND OR(Z[0..u−1]), right = B₁ AND NOT left. Use zero for impossible positions. For each group g below h build three role flags

    G0 = (I[g] AND NOT right) OR (J₁[g] AND right)
    G1 = (J₁[g] AND NOT left) OR (I[g] AND left)
    G2 = K[g] OR (I[g] AND right) OR (J₁[g] AND left).

These realize exactly the three group orders in section 1. Also emit direct[v] = Z[v] AND NOT B₁ for v below a and delta[j] = B₁ AND (Z[j−1] OR Z[j−1+u]) for 1 ≤ j ≤ u. The OR over a list uses adjacent-pair rounds carrying odd tails. The output order is role-major flags in group order, then direct and delta in increasing order.

Each arithmetic stage uses a reduced ordered decision diagram (highest variable first, complemented edges, low child normalized nonnegative, equal children collapsed, identical nodes interned). Mask every stage input bit with validity, mapping invalid inputs to zero. The diagram is a compile-time truth representation. The recursive gate operation takes the highest variable, applies the truth table on the two cofactors and interns the result. Induction on that variable establishes exact equality testing. Intern equal functions up to sign in order of generation, including constants and inputs. Absorb signs by permuting gate tables.

In direct-consumer rounds visit live nonterminal gates in increasing order, skipping those with an unconditionally sensitive consumer. Try constant zero, then the two operands, each positive then negative, keeping the first choice preserving every immediate consumer's diagram. Apply compatible edits in order, excluding already edited gates and consumers as in substitute. The retained gate functions are checked again. Emit reachable gates by output-order depth-first traversal visiting left before right. In each further round listed in fixes use local IDs (inputs first, starting at one) in the stage with the named input count. Redirect each specified gate to its listed wire, recursively copying from outputs and omitting unreachable nodes. After every edit compare every signed stage output diagram against the original on the entire stage domain. The rows naming domain 130 apply to the small test alone. Diagram calculations, pruning and equivalence checks are offline.

For each digit v start with direct[v] and XOR in delta[j] AND [A = v−j mod a] in order of increasing j from 1 to u. At most one term is active. This yields the middle-digit indicator M[v]. For each group g and digit v AND each of the three group flags with the corresponding digit flag from A, M, F. These three products are U(j,g,v), the role indicators, with j in 0,1,2. Count every reachable binary table up to these outputs and any physical component state as I. The code emits U in increasing group, digit, role order.

Decode each suffix by a tree of prefix equalities, most significant bit first. Use the two polarities of the first bit as literals, then form each longer prefix by AND of the preceding prefix with the matching literal. Absorb all signs in gate tables. This costs 2p−4 gates per suffix. For every symbol (g,v,s) AND U(j,g,v) with suffix equality to s on role j, for all three roles. XOR the three products left to right to form E. They are mutually exclusive since the high positions are distinct. XOR each E with its own coin to form the second query. The final layers have exactly 3m products, 2m folds and m coin XORs, hence

    GQ = I + 3(2p−4) + 6m.

## 5. Output-level irredundancy

### Query

The initial runs divide the gate tests in netlist order. The first floor(I/4) are covered by small_case_test and the remaining gates by size. Each uses the full comparison universe. The code scans all I = 13,044 gates of the high-rank circuit against every existing non-descendant high-rank wire of either sign and both constants. The certificate uses 72,291 deterministic valid upper ranks. It generates interval boundaries and bit perturbations, random legal prefixes, every final x value. For each gate flip the value in all sampled lanes, then recompute descendants in topological order. Where any U or component output changes, a harmless substitution has to agree with the original bit, since on a differing lane the substitution is exactly a flip and its source is unaffected. Intersect all such constraints including both signs, using wire zero for the constant. The code checks there are zero survivors, which is conclusive by individual witnesses. The full-domain correctness proof uses the arithmetic invariants and diagram checks, independently of sampling.

Here is why the finite comparisons for this smaller circuit suffice in the full circuit. At any upper rank where a U bit changes, choose three pairwise distinct suffixes. Each role then occupies a different suffix position, so every such U change yields an E change even on a malformed modified indicator vector. A physical component wire change is directly visible in client state. Thus the witnesses survive composition. For a high-rank gate there are witnesses with each original gate value, by exclusion of both constants. A suffix-only replacement can be held fixed while varying between these witnesses with three distinct suffixes. A later product or partial E fold at suffix s can likewise be held zero by choosing three distinct suffixes avoiding s. A coin or coin XOR candidate varies freely on a fixed witness. This covers all external replacements.

Flipping a suffix-prefix equality changes precisely one descendant leaf (possibly itself) on every suffix input, since each continuation has a unique matching next bit. The role has exactly one active U, so exactly one E bit changes, propagating to the second message. Every product and every running E fold also has a single unconditional XOR path to a message bit. Each final XOR is itself an output. It remains to show that these functions differ from every possible alternative on valid inputs.

* Prefix equalities of length at least two are distinct by their cylinder sets. Their probabilities are at most one quarter, and they depend on suffixes alone. Distinct words are independently assignable. Neither polarity can equal an input literal, a constant or an upper-rank function.
* A product or E fold for a fixed position corresponds to a nonempty set of eligible roles. It depends on both the upper rank and the suffixes. For any included role one can choose its group and high digit, then vary its suffix alone. Conversely with all three suffixes distinct and fixed appropriately, one can change its high digit while keeping the group pattern fixed. Each group can occur in each role using a repeated group case with the desired orientation of the groups. Thus such a wire differs from every single-domain wire. Two such wires at the same position with different role sets differ by targeting a role in their symmetric difference. At different positions force one indicated symbol and avoid the other. This is possible even with prescribed role because other groups have freely chosen letters. All these functions have probability at most 1/p by uniqueness of a role at a given group, excluding complementary equalities.
* Coins are independent. Changing one coin distinguishes the associated final gate from all other wires except its own coin or the complement, and the corresponding E takes both values. The first message consists of the original coins.


### Other circuits

**Lemma R+ (all wires of reconstruction, honest executions, emitted parameters).** In the following comparisons use c as a local component index. Fix the component c
of the target and let A range over all target labels. Write E for its indicator. In component c put
D_t = A1_t ⊕ A2_t for the two answer bits' difference and G_t = E_t D_t. Every G and every
coordinate-chain gate is observed at the final output on this entire domain: there is just one path through
XORs. D_t is observed on the subdomain t in A. Distinguishing a candidate
on the stated observation domain suffices even when the candidate is an ancestor, since it is unchanged.
All data wires vanish at database zero, disposing of complements of data wires. Data-independent wires
(and their complements) cannot match a function that varies with the database at a fixed index and coins.


For nonempty coordinate set Z put H_Z = XOR of G_t for t in Z. This covers singletons G_t and all prefixes.
At Y = 0 on the database with just record (c,A) set, H_Z is the parity of |Z intersect A|. These signatures
are injective, including the empty set: if a bit vector sums to zero on all legal triples, comparison of
triples with two fixed groups shows that every group is constant, comparison with two common groups shows
all groups have the same constant, and three copies force it to zero. Thus every H_Z is nonzero and differs
from every other such wire. Each answer input has a quadratic term in Y on a single record containing
its coordinate, whereas D and H have degree at most one (the same quadratic cancels in D). D_j differs
from every H_Z: take A avoiding j and a record {j,i,k} with just i in A, choosing k outside A. D_j = Y_k
and all G vanish on this database.

For D_t on t in A, a singleton target record gives 1 at Y = 0 and the zero database gives 0.
D_j for j different from t is distinguished by choosing A containing t but avoiding j and using that
same singleton target record. Any non-descendant H_Z omits t. Choose the other two symbols of A in
distinct groups other than t's, with equal Z membership (at least three groups are available). On the
singleton target at Y = 0 the H value is zero. The quadratic distinction from answer inputs still applies.
This exhausts the reconstruction circuit, including its inputs.

**Lemma S+ (all wires of each server circuit).** Preprocessing computes linear forms in the native
database. Every counted support has size at least two, and section 3 merges equal supports globally.
Indeed a clique fixes t by intersection, then two other symbols fix the tile. A star fixes an unordered
pair of common symbols; two distinct leaves determine the tile, leaving just the possible interchange
already counted. Distinct supports are separated by one database basis vector and complements by zero.
Each clique gate drives a stored bit directly. Each star occurs in the stored clique on its centre and
leaves with coefficient one, since the other summand uses only leaf pairs. Thus any replacement changing
a gate changes a stored output. It can even be observed through decoding: choose the query selecting
exactly these groups in this tile, omitting the group of t, and a target containing t in that component.
A shared star cannot then affect its other coordinate's selected row (that would require t's group).
All uses stay within this tile and component. At the selected row the other summand contains no centre
edge of this star, so the change propagates once. Either server's query can be prescribed freely.

For answering, fix any target containing t in component c; the server query q still ranges freely.
Each data wire for (c,t) is a sum over a nonempty tile set J, a singleton read or a chain prefix, of
monomials x_{c,{t,i,j}} q_i q_j for pairs i,j in its tiles outside t's group. These multilinear polynomials
are distinct and nonzero. Each tile contributes a pair, the pair recovers the unique tile and its
monomial recovers c and t. Equivalently one isolates a term by setting one record and just two query bits.
No query-only wire or constant suffices, and zero data exclude complementary data wires. This covers
every useful read position as well as every fold gate; unused alignment outputs are zero. Every fold
change propagates once to its answer bit and thence to decoding for this choice of target. Removing an
entire read cannot preserve the answer vector either: for any one of its useful coordinates the
corresponding answer chain needs that wire, with all its later prefixes descendants, and no remaining
independent wire equal to it. The same distinctions show no duplicate answer positions. Each query
position can affect a derivative on a basis record; query positions are independent fair bits, and every
answer bit is used on targets containing its symbol in its component. Thus none of these arguments
relies on sampling or on assuming a random database.


## 6. Tests and relation to previous constructions

The derivative retrieval identity is the Woodruff–Yekhanin method. The scheme develops our team's grouped cubic retrieval, prime-field packing (Yukon 7761e11f-dc8f-4d87-94cf-de0116ab55b8), sparse affine tables and within-group pair cover. The new label restriction separates the high-digit and suffix circuits and permits two independent table families with exact counts. This theorem is self-contained. No earlier verdict or theorem is assumed.

The procedure-defined count is I alone. The tests use the same compiler on (h,a,d) = (5,7,3) and (4,5,the declared d) and check the role outputs and component state on every valid rank against a direct enumeration. The code checks uniqueness and the count of the enumerated legal labels. The tiny runs include an explicit diagram substitution. Remaining counts are closed forms. Only the tuple in section 1 is claimed.
