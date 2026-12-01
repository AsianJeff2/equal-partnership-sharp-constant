# Ironing of a finite weighted sequence

Target (`Auctions/Partnership/Finite/Ironing.lean`, namespace `Auctions.FinPartnership`): for
positive weights `w : Fin N → ℝ` and a sequence `f : Fin N → ℝ`, a sequence `iron w f` with

1. `iron w f` nondecreasing (`iron_monotone`);
2. `iron w f = f` if `f` is nondecreasing (`iron_of_monotone`);
3. `∑ i, w i * g i * iron w f i = ∑ i, w i * g i * f i` for every `g` that is constant on the
   level sets of `iron w f` (`sum_mul_iron`);
4. `∑ j ≤ i, w j * iron w f j ≤ ∑ j ≤ i, w j * f j` for every `i` (`cum_iron_le`), with equality
   at the last index and at every index whose successor has a strictly larger ironed value
   (`cum_iron_eq`, `cum_iron_eq_of_lt`, `cum_iron_eq_last`);
5. uniqueness: `iron w f` is the only nondecreasing sequence with property 4 (`iron_eq_iff`);

and the block averages, the rules for constants and nonnegative factors, and the bounds
`min f ≤ iron w f i ≤ max f`.  Nothing depends on the partnership problem.

Notation. `N` is the number of indices, `w_i > 0` the weights, `f` the sequence.  A sequence `x`
is *nondecreasing* if `x_i ≤ x_j` for `i ≤ j`.  `C_i(x) = ∑_{j ≤ i} w_j x_j` is the cumulative
sum.  An index `i` is a *run end* of a nondecreasing `g` if `g_i < g_j` for all `j > i`: the last
index, and the last index of every maximal run of equal values of `g`.

## 0. Route and files

The ironing is defined by the variational inequality of the least-squares projection on the
nondecreasing sequences,

    (VI)   g nondecreasing, and  ∑_i w_i (f_i - g_i)(x_i - g_i) ≤ 0  for every nondecreasing x,

written `IsIroning w f g`.  Existence is the nearest-point theorem for a closed convex set of a
Euclidean space, uniqueness is strict convexity, and every property of the ironing is (VI) at a
suitable test sequence `x`.  The description by cumulative sums is recovered as a
characterization (S4, `isIroning_iff_cum`, and `iron_eq_iff` in S5): a nondecreasing `g` is the
ironing if and only if the cumulative sums of `w * g` lie below those of `w * f` and agree with
them at every run end.

Informal remark, not formalized: in the classical description, the cumulative sums of `w * g`,
as a function of the cumulative weights, are the greatest convex minorant of those of `w * f`
(convex because `g` is nondecreasing, touching at the last index and at every kink).  No Lean
statement mentions convexity or a minorant; what is proved is the characterization above.

The lower hull of `HalfEfficiency/Certificate/Hull.lean` (gift wrapping for sequences indexed by
`ℕ`, in the notation of bilateral trade) is not used: stating the four properties from it
needs the passage from `Fin N` to cumulative sums on `ℕ`, a block index, a summation by parts
and a separate uniqueness argument, while (VI) gives each property in a few lines.

| file | content | section |
|---|---|---|
| `Partnership/Finite/Ironing/Projection.lean` | `IsIroning`, uniqueness, existence, `iron` | S1 |
| `Partnership/Finite/Ironing/Abel.lean` | summation by parts on `Fin N`, perturbations | S2 |
| `Partnership/Finite/Ironing/Variational.lean` | consequences of (VI) | S3 |
| `Partnership/Finite/Ironing/Characterization.lean` | cumulative sums imply (VI); constants, factors, least squares | S4 |
| `Partnership/Finite/Ironing.lean` | the statements for `iron` | S5 |

S1 and S2 are independent.  S3 uses S1 and S2; S4 uses S1 and S2, and S3 only in Theorem 4.2;
S5 is a list of one-line consequences.  All statements are proved in Lean.

## S1. Definition, uniqueness, existence (`Ironing/Projection.lean`)

**Definition 1.1** (`IsIroning`). `IsIroning w f g` is (VI).

**Lemma 1.2** (`isIroning_of_monotone`). If `f` is nondecreasing, `IsIroning w f f`.

*Proof.* Every term of the sum of (VI) has the factor `f_i - f_i = 0`. ∎

**Lemma 1.3** (`IsIroning.unique`). For positive weights, `IsIroning w f g` and
`IsIroning w f g'` imply `g = g'`.

*Proof.* Use (VI) for `g` at `x = g'` and (VI) for `g'` at `x = g`, and add:
`(f_i - g_i)(g'_i - g_i) + (f_i - g'_i)(g_i - g'_i) = (g_i - g'_i)²`, so
`∑_i w_i (g_i - g'_i)² ≤ 0`.  The terms are nonnegative, so each is zero, and `w_i > 0` gives
`g_i = g'_i`. ∎

**Lemma 1.4** (`zero_mem_monoCone`, `convex_monoCone`, `isClosed_monoCone`,
`toLp_mem_monoCone`). In `E = EuclideanSpace ℝ (Fin N)` let
`K = {y : i ↦ y_i / √w_i nondecreasing}` (`monoCone w`).  `K` contains `0`, is convex and
closed, and contains the point with coordinates `√w_i x_i` for every nondecreasing `x`.

*Proof.* The conditions `y_i / √w_i ≤ y_j / √w_j` are linear and closed (the set of
nondecreasing functions is closed, `isClosed_monotone`, and `y ↦ (y_i / √w_i)_i` is continuous).
For the last claim `√w_i x_i / √w_i = x_i`. ∎

**Lemma 1.5** (`inner_toLp_sub`). For `v ∈ E` and sequences `f`, `x`, with `g_i = v_i / √w_i`,
`⟨(√w_i f_i)_i - v, (√w_i x_i)_i - v⟩ = ∑_i w_i (f_i - g_i)(x_i - g_i)`.

*Proof.* Termwise, `(√w_i f_i - v_i)(√w_i x_i - v_i) = w_i (f_i - g_i)(x_i - g_i)` because
`√w_i · √w_i = w_i`. ∎

**Lemma 1.6** (`exists_isIroning`). For positive weights every `f` has an ironing.

*Proof.* `K` is nonempty, complete and convex, so there is a point `v ∈ K` nearest to
`u = (√w_i f_i)_i` (`exists_norm_eq_iInf_of_complete_convex`), and it satisfies
`⟨u - v, y - v⟩ ≤ 0` for all `y ∈ K` (`norm_eq_iInf_iff_real_inner_le_zero`).  Put
`g_i = v_i / √w_i`; it is nondecreasing because `v ∈ K`.  For a nondecreasing `x` take
`y = (√w_i x_i)_i ∈ K` (1.4) and apply 1.5. ∎

**Definition 1.7** (`iron`). `iron w f` is an ironing of `f` if one exists (a choice), and `f`
otherwise.  For positive weights it is the unique ironing (`isIroning_iron`,
`IsIroning.iron_eq`), by 1.6 and 1.3.

## S2. Summation by parts on `Fin N` (`Ironing/Abel.lean`)

Here `a, x, g, G : Fin N → ℝ` are arbitrary and `A_i = ∑_{j ≤ i} a_j`.  The two halves of the
summation by parts `∑_i a_i x_i = x_last A_last - ∑_i (x_{i+1} - x_i) A_i` are stated without
successors, in a form that an induction on `N` proves directly.

**Lemma 2.1** (`sum_filter_le_castSucc`, `sum_filter_le_eq_sum`, `sum_eq_zero_of_cum_eq_zero`).
For `a` on `Fin (N + 1)` and `i : Fin N`, the partial sum of `a` at `i` (as an index of
`Fin (N + 1)`) is the partial sum at `i` of the restriction of `a` to `Fin N`.  At a greatest
index the partial sum is the whole sum.  If the partial sum vanishes at every greatest index,
`∑_i a_i = 0`.

*Proof.* The indices `≤ i` of `Fin (N + 1)` are the images of the indices `≤ i` of `Fin N`; the
last index is not among them.  The second claim is immediate, and the third follows from it (for
`N = 0` the sum is empty). ∎

**Lemma 2.2** (`sum_mul_le_mul_sum_of_cum_nonneg`). If `x` is nondecreasing, `x_i ≤ c` for all
`i`, and `A_i ≥ 0` for all `i`, then `∑_i a_i x_i ≤ c ∑_i a_i`.

*Proof.* Induction on `N`.  For `N + 1` indices let `L` be the last one.  The restrictions of
`a`, `x` to the first `N` indices satisfy the hypotheses with the bound `x_L` (2.1), so
`∑_{i<L} a_i x_i ≤ x_L ∑_{i<L} a_i`, and adding `a_L x_L` gives `∑_i a_i x_i ≤ x_L ∑_i a_i`.
Since `∑_i a_i = A_L ≥ 0` and `x_L ≤ c`, the right side is at most `c ∑_i a_i`. ∎

**Corollary 2.3** (`sum_mul_nonpos_of_cum_nonneg`). If moreover `∑_i a_i = 0`, then
`∑_i a_i x_i ≤ 0`.

*Proof.* 2.2 with `c = ∑_i |x_i|`. ∎

**Lemma 2.4** (`sum_mul_eq_mul_sum_of_cum_eq_zero`). Let `g` be nondecreasing with `g_i ≤ c`,
and let `A_i = 0` at every index `i` such that `g_i < g_j` for all `j > i` and `g_i < c`.  Then
`∑_i a_i g_i = c ∑_i a_i`.

*Proof.* Induction on `N`, last index `L`.  The restrictions satisfy the hypothesis with the
bound `g_L`: if `g_i < g_j` for all `i < j < L` and `g_i < g_L`, then `g_i < g_j` for all
`j > i` and `g_i < g_L ≤ c`, so `A_i = 0`.  Hence `∑_{i<L} a_i g_i = g_L ∑_{i<L} a_i` and
`∑_i a_i g_i = g_L ∑_i a_i`.  If `g_L = c` this is the claim.  If `g_L < c`, the hypothesis at
`L` (no index is above `L`) gives `∑_i a_i = A_L = 0`, and both sides vanish. ∎

**Corollary 2.5** (`sum_mul_eq_zero_of_cum_eq_zero`). If `g` is nondecreasing and `A_i = 0` at
every run end `i` of `g`, then `∑_i a_i g_i = 0`.

*Proof.* For `N = 0` the sum is empty.  Otherwise 2.4 with `c = g_L` gives
`∑_i a_i g_i = g_L ∑_i a_i`, and `∑_i a_i = A_L = 0` because the last index is a run end. ∎

**Lemma 2.6** (`exists_pos_monotone_add_mul`). If `g` is nondecreasing and `G_i = G_j` whenever
`g_i = g_j`, there is `ε > 0` such that `g + εG` and `g - εG` are nondecreasing.

*Proof.* Fix `i ≤ j`.  If `g_i = g_j` then `G_i = G_j` and `g_i + tG_i ≤ g_j + tG_j` for all
`t`.  If `g_i < g_j`, the strict inequality holds at `t = 0`, hence for `t` near `0` by
continuity.  There are finitely many pairs, so there is `δ > 0` such that all the inequalities
hold for `|t| < δ`; take `ε = δ/2` and use `t = ε` and `t = -ε`. ∎

**Lemma 2.7** (`monotone_sub_indicator`). If `g` is nondecreasing, so is
`j ↦ g_j - 1[j ≤ i]`.

*Proof.* For `j ≤ k`: if `k ≤ i` then `j ≤ i` and both indicators are `1`; otherwise the
indicator at `k` is `0` and the one at `j` is nonnegative. ∎

## S3. Consequences of (VI) (`Ironing/Variational.lean`)

Let `IsIroning w f g`.  Positivity of the weights is used only in 3.6.

**Lemma 3.1** (`IsIroning.sum_mul_eq`). If `G_i = G_j` whenever `g_i = g_j`, then
`∑_i w_i G_i g_i = ∑_i w_i G_i f_i`.

*Proof.* By 2.6 there is `ε > 0` with `g ± εG` nondecreasing.  (VI) at `x = g + εG` and at
`x = g - εG` gives `ε ∑_i w_i (f_i - g_i) G_i ≤ 0` and `-ε ∑_i w_i (f_i - g_i) G_i ≤ 0`, so the
sum is zero. ∎

**Corollary 3.2** (`IsIroning.sum_eq`). `∑_i w_i g_i = ∑_i w_i f_i`.  (3.1 with `G = 1`.)

**Lemma 3.3** (`IsIroning.cum_le`). `C_i(g) ≤ C_i(f)` for every `i`.

*Proof.* (VI) at `x_j = g_j - 1[j ≤ i]` (nondecreasing by 2.7) reads
`-∑_{j ≤ i} w_j (f_j - g_j) ≤ 0`. ∎

**Lemma 3.4** (`IsIroning.cum_eq`). `C_i(g) = C_i(f)` at every run end `i` of `g`.

*Proof.* `G_j = 1[j ≤ i]` is constant on the level sets of `g`: if `g_j = g_k`, `j ≤ i < k`,
then `g_j ≤ g_i < g_k`, which is impossible.  Apply 3.1. ∎

**Lemma 3.5** (`IsIroning.sum_filter_eq`). For every real `c`,
`∑_{i : g_i = c} w_i f_i = c ∑_{i : g_i = c} w_i`.

*Proof.* 3.1 with `G_i = 1[g_i = c]`; on the level set `w_i G_i g_i = c w_i`. ∎

**Lemma 3.6** (`IsIroning.le_apply`, `IsIroning.apply_le`). For positive weights, if `c ≤ f_j`
for all `j` then `c ≤ g_i` for all `i`, and likewise for upper bounds.

*Proof.* Let `S` be the level set of `g_i`; it contains `i`, so `W = ∑_{j ∈ S} w_j > 0`.  By
3.5, `g_i W = ∑_{j ∈ S} w_j f_j ≥ c W`. ∎

**Lemma 3.7** (`IsIroning.sum_mul_le`). For every nondecreasing `x`,
`∑_i w_i x_i f_i ≤ ∑_i w_i x_i g_i`.

*Proof.* By 3.1 with `G = g`, `∑_i w_i (f_i - g_i) g_i = 0`; so (VI) reads
`∑_i w_i (f_i - g_i) x_i ≤ 0`. ∎

## S4. Characterizations (`Ironing/Characterization.lean`)

**Lemma 4.1** (`isIroning_of_cum`). Let `g` be nondecreasing with `C_i(g) ≤ C_i(f)` for all
`i` and `C_i(g) = C_i(f)` at every run end `i` of `g`.  Then `IsIroning w f g`.

*Proof.* Let `a_i = w_i (f_i - g_i)`, so `A_i = C_i(f) - C_i(g) ≥ 0`, with `A_i = 0` at the run
ends of `g`, in particular `∑_i a_i = 0` (2.1).  For a nondecreasing `x`,
`∑_i a_i x_i ≤ 0` (2.3) and `∑_i a_i g_i = 0` (2.5); the sum of (VI) is the difference. ∎

**Theorem 4.2** (`isIroning_iff_cum`). `IsIroning w f g` if and only if `g` is nondecreasing,
`C_i(g) ≤ C_i(f)` for all `i`, and `C_i(g) = C_i(f)` at every run end of `g`.

*Proof.* 3.3, 3.4 and 4.1. ∎

**Lemma 4.3** (`IsIroning.add_const`). `IsIroning w f g` implies
`IsIroning w (f + c) (g + c)`.

*Proof.* `(f_i + c) - (g_i + c) = f_i - g_i` and `x_i - (g_i + c) = (x_i - c) - g_i`; apply (VI)
at the nondecreasing sequence `x - c`. ∎

**Lemma 4.4** (`IsIroning.smul`). For `c ≥ 0`, `IsIroning w f g` implies
`IsIroning w (c f) (c g)`.

*Proof.* `c g` is nondecreasing.  If `c = 0` the sum of (VI) is zero.  If `c > 0`,
`w_i (c f_i - c g_i)(x_i - c g_i) = c² w_i (f_i - g_i)(x_i / c - g_i)`, and `x / c` is
nondecreasing. ∎

**Lemma 4.5** (`IsIroning.sum_sq_le`). For nonnegative weights and a nondecreasing `x`,
`∑_i w_i (f_i - g_i)² ≤ ∑_i w_i (f_i - x_i)²`.

*Proof.* `(f_i - x_i)² = (f_i - g_i)² - 2 (f_i - g_i)(x_i - g_i) + (x_i - g_i)²`; the middle
sum is nonpositive by (VI) and the last one is nonnegative. ∎

## S5. The statements for `iron` (`Ironing.lean`)

For positive weights, `IsIroning w f (iron w f)` (1.7), so:

| statement | from |
|---|---|
| `iron_monotone` | (VI) |
| `iron_of_monotone` | 1.2 and uniqueness |
| `sum_mul_iron`, `sum_iron` | 3.1, 3.2 |
| `cum_iron_le` | 3.3 |
| `cum_iron_eq`, `cum_iron_eq_of_lt`, `cum_iron_eq_last` | 3.4; a successor with a larger value, or no successor, makes the index a run end |
| `iron_eq_iff`, `iron_eq_of_cum` | 4.2 and uniqueness |
| `sum_filter_iron_eq`, `iron_eq_div` | 3.5 |
| `le_iron`, `iron_le`, `inf'_le_iron`, `iron_le_sup'` | 3.6 |
| `iron_add_const`, `iron_smul`, `iron_iron` | 4.3, 4.4 and uniqueness; 1.2 |
| `sum_mul_le_sum_mul_iron`, `sum_sq_iron_le` | 3.7, 4.5 |

## Remarks on the statements

* The weights are positive in every statement about `iron`.  Without positivity an ironing need
  not exist or be unique, and `iron w f` is then an arbitrary ironing, or `f` if there is none.
* For `N = 0` every statement is about the empty sequence and holds trivially.
* `iron_smul` is stated for `c ≥ 0`.  For `c < 0` it is false: `-iron w f` is nonincreasing.
* In `cum_iron_eq` the hypothesis `∀ j, i < j → iron w f i < iron w f j` covers the last index
  (no such `j`) and, because `iron w f` is nondecreasing, is equivalent to a strict increase at
  the successor otherwise.
