# Finite instances at equal shares: the inequality for an arbitrary dual point

Target (namespace `Auctions.FinPartnership`): `Instance.ironed_bound`
(`Auctions/Partnership/Finite/Vertex.lean`).

Notation. A finite instance `I`: values `a` (`n` types, probabilities `p > 0`) and `b` (`m`
types, probabilities `q > 0`); a multiplier `k ∈ (0, 1)`; anchor weights `M₀`, `M₁`; virtual
values `α = virtualValue k a p M₀`, `β = virtualValue k b q M₁`
([sharp-finite-virtual.md](sharp-finite-virtual.md)); their ironings `ᾱ = iron p α`,
`β̄ = iron q β` ([sharp-finite-ironing.md](sharp-finite-ironing.md)). For one side with
probabilities `w`, anchor weights `M` and a vector `x`, write `α^x = virtualValue k x w M`,
`cum f i = Σ_{j ≤ i} f_j`, `Φ = cum w`, and `D = gap w M = cum M - cum w`.

Statement. Let `c ∈ [0, 1]` satisfy `c · Dxy x y k ≤ ψ(x^k, y^k)` for all `x, y ∈ [0, 1]`. Then

    c (1 - k) Σ_{i,j} p_i q_j |a_i - b_j|  ≤  Σ_{i,j} p_i q_j |ᾱ_i - β̄_j|.

No monotonicity of `α`, `β` is assumed. For nondecreasing `α`, `β` this is
`Instance.regular_bound` ([sharp-regular-bound.md](sharp-regular-bound.md)), which is used here
as a statement, for instances obtained by merging types.

Status: skeleton. The definitions are complete, and the target and the statements marked
"proved" are proved from the statements marked "leaf", whose proofs are open (32 leaves). Each
leaf has a proof sketch in its docstring. When the leaves are proved, this paragraph, the
comment above the target in `AxiomAudit.lean`, the entry of `Auctions.Partnership.Finite.Vertex`
in the list of `Auctions.lean` and the row of this file in [README.md](README.md) are to be
rewritten: they describe the skeleton.

## 0. Files

| file | content | depends on | leaves |
|---|---|---|---|
| `Vertex/Merge.lean` | block sums along a nondecreasing surjection (G1-G7) | `Cum` | 6 |
| `Vertex/MergeVirtual.lean` | virtual values of a merged side (V1-V4) | `Merge`, `VirtualMap` | 4 |
| `Vertex/Runs.lean` | run decomposition (R1-R2) | `Merge` | 1 |
| `Vertex/Polytope.lean` | the set `cumPolytope` (P1-P7) | `Kernel`, `Ironing` | 6 |
| `Vertex/RunEnds.lean` | the inequalities at the run ends imply the others (E1-E5) | `Kernel` | 5 |
| `Vertex/Extreme.lean` | extreme points are tight at their run ends (X1-X6) | the five files above | 3 |
| `Vertex/Tight.lean` | the inequality for tight vectors (T1-T6) | `MergeVirtual`, `Runs`, `Regular` | 5 |
| `Vertex.lean` | from the extreme points to the two sets; the target (H1-H5) | `Extreme`, `Tight` | 2 |

`Merge`, `Polytope` and `RunEnds` are independent of each other; every file can be proved from
the statements of the files it imports.

## 1. Outline

1. (The set.) For a nondecreasing `θ` let `C(θ) = cumPolytope k w M θ` be the set of the
   nondecreasing vectors `x` with `cum (w α^x) ≥ cum (w θ)` at every index and equal totals. It
   is convex and compact, and `a ∈ C(ᾱ)` because the cumulative sums of `w ᾱ` lie below those
   of `w α` with equal totals.
2. (Extreme points.) A *run* of a nondecreasing `x` is a maximal block of consecutive indices on
   which `x` is constant; a *run end* is the last index of a run. At an extreme point of `C(θ)`
   the cumulative inequality is an equality at every run end ("tight").
3. (Merging.) Merge the runs of a tight `x`: values `ζ` (one per run), probabilities `π` and
   anchor weights `M̂` summed over each run. The virtual values of `(ζ, π, M̂)` are the averages
   of `θ` over the runs, which are nondecreasing. So `regular_bound` applies to the merged
   instance of two tight vectors `x`, `y`; its left side is `c (1 - k) E|x - y|`, and its right
   side is at most `E|θ₀ - θ₁|` by the triangle inequality on each pair of runs.
4. (Convexity.) `E|x - y|` is convex and continuous in `x` and in `y`, and a compact convex set
   is the closed convex hull of its extreme points; so the inequality of step 3 holds for all
   `x ∈ C(θ₀)`, `y ∈ C(θ₁)`, in particular for `a`, `b` with `θ₀ = ᾱ`, `θ₁ = β̄`.

The values cannot simply be recomputed from the ironed virtual values (the vector with virtual
values `ᾱ` can have a smaller expected distance to `b` than `a` has); the convex decomposition
of step 4 replaces that.

## G. Block sums (`Merge.lean`)

Definition: for `s : Fin N → Fin d`, `mergeW s w l = Σ_{i : s i = l} w_i`. A *fibre end* of a
nondecreasing `s` is an `i` with `s i < s j` for all `j > i`.

- **G1** `sum_mergeW` (proved): `Σ_l mergeW s w l = Σ_i w_i`. Sum over the fibres.
- **G2** `mergeW_pos` (leaf): `s` onto and `w > 0` give `mergeW s w > 0`. Each fibre is
  nonempty.
- **G3** `mergeW_mem_anchors` (leaf): anchor weights merge to anchor weights. Nonnegative terms
  and G1.
- **G4** `mergeW_mul_comp` (leaf): `mergeW s (w · g∘s) l = mergeW s w l · g l`. On the fibre
  `g (s i) = g l`.
- **G5** `exists_fibre_end` (leaf): for `s` nondecreasing and onto, every `l` has a fibre end
  `i` with `s i = l`. Take the largest index of the fibre; above it `s` is `≥ l` and `≠ l`.
  `fibre_end_unique` (proved): two fibre ends with the same value of `s` are equal.
- **G6** `cum_mergeW` (leaf), `gap_mergeW` (proved): at a fibre end `i`,
  `cum (mergeW s w) (s i) = cum w i`, hence `gap (mergeW s w) (mergeW s M) (s i) = gap w M i`.
  The blocks `≤ s i` are exactly the indices `≤ i`.
- **G7** `succ_of_ne` (leaf): for `s` nondecreasing and onto and `j` the upper neighbour of
  `i`, `s i ≠ s j` implies `s j = s i + 1`. A skipped value would be taken at an index strictly
  between `i` and `j`.

## V. Virtual values of a merged side (`MergeVirtual.lean`)

`s` nondecreasing and onto, `w > 0`, `π = mergeW s w`, `M̂ = mergeW s M`, `ζ : Fin d → ℝ`.

- **V1** `rentTerm`, `sideRent_eq_sum` (leaf): the rent `sideRent v w M X` is the sum over the
  types `i` of `rentTerm v w M X i = (v_{i+1} - v_i)(D_i⁺ X_i - D_i⁻ X_{i+1})` (zero at the last
  type). Reindexing of the definition (`sum_ite_succ_lt`).
- **V2** `rentTerm_comp_of_not_end`, `rentTerm_comp_of_end`, `sideRent_comp` (three leaves):
  `sideRent (ζ∘s) w M (Y∘s) = sideRent ζ π M̂ Y`. The term of `ζ∘s` at an index that is not a
  fibre end vanishes (the step of `ζ∘s` is zero); at the end `e` of the fibre `l` the step is
  `ζ_{l+1} - ζ_l` (G7), the gap is the merged gap (G6), and `Y (s e) = Y_l`,
  `Y (s (e+1)) = Y_{l+1}`, so the term is the term of `l` on the merged side. Sum fibre by
  fibre (G5).
- **V3** `sum_mul_single_comp`, `mergeW_mul_virtualValue` (both proved):
  `π_l · virtualValue k ζ π M̂ l = Σ_{i : s i = l} w_i α^{ζ∘s}_i`. Apply `sum_mul_virtualValue`
  (`Σ w α X = Σ w v X - k · sideRent v w M X`) on both sides with `X` the indicator of the
  block `l`; the rents agree by V2, and the sums against the indicator are block sums
  (`sum_mul_single_comp`: `Σ_i g_i · 1[s i = l] = mergeW s g l`) and G4.
- **V4** `cum_mul_virtualValue_comp` (proved): at a fibre end `i`,
  `cum (w α^{ζ∘s}) i = cum (π · virtualValue k ζ π M̂) (s i)`. V3 and G6.

## R. Runs (`Runs.lean`)

- **R1** `exists_runs` (leaf): a nondecreasing `x` is `ζ ∘ s` with `s : Fin N → Fin d`
  nondecreasing and onto and `ζ` strictly increasing. `d` is the number of distinct values, `ζ`
  lists them in increasing order, `s i` is the rank of `x_i`.
- **R2** `runEnd_comp_iff` (proved): for strictly increasing `ζ`, the run ends of `ζ ∘ s` are
  the fibre ends of `s`.

## P. The set (`Polytope.lean`)

Definition: `cumPolytope k w M θ = {x nondecreasing : cum (w θ) i ≤ cum (w α^x) i for all i,
Σ w α^x = Σ w θ}`.

- **P1** `cum_mul_virtualValue_add_smul` (leaf): `cum (w α^{x + t y}) = cum (w α^x) +
  t · cum (w α^y)`. The virtual map is linear.
- **P2** `convex_cumPolytope` (leaf): all three conditions are preserved by convex
  combinations, by linearity of `x ↦ α^x`.
- **P3** `isClosed_cumPolytope` (leaf): finitely many closed conditions on continuous (linear)
  functions of `x`.
- **P4** `ext_zero_le_of_mem_cumPolytope` (leaf): every coordinate of a member is `≥ θ_0`. The
  inequality at the first index gives `θ_0 ≤ α^x_0`, and `α^x_0 ≤ x_0` at a smallest entry
  (`virtualValue_le_of_forall_le`).
- **P5** `le_of_mem_cumPolytope` (leaf): for `k ∈ (0, 1)`, `Σ w = 1` and anchor weights,
  `x_i ≤ θ_0 + (Σ w θ - θ_0) / ((1 - k) w_i)`. The total condition is `Σ c_j x_j = Σ w θ` with
  `c_j = (1 - k) w_j + k M_j > 0`, `Σ c_j = 1` (`sum_mul_virtualValue_eq_sum`); subtract `θ_0`,
  drop the other nonnegative terms.
- **P6** `isCompact_cumPolytope` (leaf): closed (P3) inside a box (P4, P5).
- **P7** `mem_cumPolytope_iron` (proved): a nondecreasing `v` lies in
  `cumPolytope k w M (iron w α^v)` by `cum_iron_le` and `sum_iron`.

## E. Run ends suffice (`RunEnds.lean`)

`k ≥ 0`, `w > 0`, `x` and `θ` nondecreasing, `G_i = cum (w α^x) i - cum (w θ) i`.

- **E1** `self_le_virtualValue_of_succ_eq` (leaf): if the upper neighbour of `i` (if any) has
  the same value, `x_i ≤ α^x_i`. In formula (17) the upper term vanishes and the lower term has
  a favourable sign.
- **E2** `virtualValue_le_self_of_pred_eq` (leaf): if the lower neighbour of `i` (if any) has
  the same value, `α^x_i ≤ x_i`. Symmetric.
- **E3** `cum_le_of_le` (leaf): assume `G ≥ 0` at the run ends. If the upper neighbour of `i`
  has the same value and `θ_i ≤ x_i`, then `G_i ≥ 0`. Induction on `i`:
  `G_i - G_{i-1} = w_i (α^x_i - θ_i) ≥ 0` by E1; the lower neighbour is a run end, or has the
  same value and `θ_{i-1} ≤ θ_i ≤ x_i = x_{i-1}`.
- **E4** `cum_le_of_succ_le` (leaf): assume `G ≥ 0` at the run ends. If the upper neighbour `j`
  of `i` has the same value and `x_i ≤ θ_j`, then `G_i ≥ 0`. Downward induction:
  `G_j - G_i = w_j (α^x_j - θ_j) ≤ 0` by E2; `j` is a run end, or its upper neighbour `j'` has
  the same value and `x_j ≤ θ_j ≤ θ_{j'}`.
- **E5** `cum_le_of_forall_runEnd` (leaf): `G ≥ 0` at the run ends implies `G ≥ 0` everywhere.
  An index that is not a run end has an upper neighbour `j` with the same value; use E3 if
  `θ_i ≤ x_i`, and E4 otherwise (`x_i < θ_i ≤ θ_j`).

## X. Extreme points (`Extreme.lean`)

- **X1** `exists_forall_abs_le_strictMono` (leaf): for `ζ` strictly increasing on `Fin d` and
  any `u`, `ζ + t u` is strictly increasing for all small `|t|`. Finitely many strict
  inequalities, each open in `t`.
- **X2** `exists_dipole` (leaf): for consecutive blocks `l`, `l' = l + 1` there is `u ≠ 0` on
  `Fin d` such that `cum (w α^{u∘s})` at the fibre ends is `1` at the end of the block `l` and
  `0` at the others. Take `u` with merged virtual values `1/π_l` at `l`, `-1/π_{l'}` at `l'`,
  `0` elsewhere (`exists_virtualValue_eq`), and use V4.
- **X3** `comp_mem_cumPolytope` (proved): `ζ ∘ s` with `ζ` strictly increasing is in the set if
  the cumulative inequalities hold at the fibre ends and the totals agree. E5 and R2.
- **X4** `sum_mul_virtualValue_dipole_eq_zero`, `dipole_mem_cumPolytope`,
  `dipole_mem_cumPolytope_of_abs_le` (all proved): if `ζ ∘ s` is in the set, `u` is as in X2,
  `ζ + t u` is strictly increasing and the slack at the end of the block `l` is at least `-t`,
  then `(ζ + t u) ∘ s` is in the set. By P1 and X2 the cumulative sums at the fibre ends change
  only at the end of the block `l`, by `t`; the total of `w α^{u∘s}` is zero, because it is the
  cumulative sum at the last index, which lies in a later block
  (`sum_mul_virtualValue_dipole_eq_zero`); then X3. The third statement has the hypothesis in
  the form used in X5: `|t|` is at most the slack at the end `i` of the block `l` (G5: the end
  of a block is unique).
- **X5** `exists_succ_of_cum_lt`, `exists_perturbation` (both proved): a member `x` with a
  strict inequality at a run end is the midpoint of two other members. The run end is not the
  last index, where the cumulative sums are the totals (`exists_succ_of_cum_lt`). Run
  decomposition (R1), the run of the slack end and the next run (G7), `u` from X2, `ε` the
  minimum of the bound of X1 and the slack; X4 with `t = ε` and `t = -ε`.
- **X6** `cum_eq_of_mem_extremePoints` (leaf): an extreme point of `cumPolytope k w M θ`, `θ`
  nondecreasing, has `cum (w α^x) i = cum (w θ) i` at every run end `i`. Otherwise X5
  contradicts extremality.

## T. Tight vectors (`Tight.lean`)

- **T1** `eq_of_cum_eq` (leaf): a sequence is determined by its cumulative sums.
- **T2** `mergeW_mul_virtualValue_of_tight` (leaf): if `cum (w α^{ζ∘s}) = cum (w θ)` at the
  fibre ends, then `π_l · virtualValue k ζ π M̂ l = Σ_{i : s i = l} w_i θ_i`. By V3 the left
  side is a block sum; the two sequences of block sums have equal cumulative sums (G5, G6), so
  T1 applies.
- **T3** `monotone_mergeW_div` (leaf): the block averages of a nondecreasing `θ` are
  nondecreasing. For `l < l'` every index of the block `l` is below every index of the block
  `l'`; cross-multiply.
- **T4** `sum_sum_mergeW` (leaf): `Σ_{l,l'} π_l π'_{l'} g(l, l') = Σ_{i,j} p_i q_j g(s i, s' j)`.
  Sum over pairs of fibres.
- **T5** `sum_sum_abs_mergeW_le` (leaf): if `π_l γ_l` and `π'_{l'} η_{l'}` are the block sums of
  `p θ₀` and `q θ₁`, then `Σ π_l π'_{l'} |γ_l - η_{l'}| ≤ Σ p_i q_j |θ₀_i - θ₁_j|`.
  `π_l π'_{l'} (γ_l - η_{l'})` is the sum of `p_i q_j (θ₀_i - θ₁_j)` over the pair of blocks;
  triangle inequality.
- **T6** `Instance.tight_bound` (proved): for nondecreasing `θ₀`, `θ₁` and nondecreasing `x`,
  `y` that are tight at their run ends, `c (1 - k) E|x - y| ≤ E|θ₀ - θ₁|`. R1 for `x` and `y`;
  the merged instance has strictly increasing values, positive probabilities with sum one (G1,
  G2), anchor weights (G3) and nondecreasing virtual values (T2, T3); `regular_bound`, T4, T5.

## H. The target (`Vertex.lean`)

- **H1** `le_of_forall_mem_extremePoints` (proved): a convex continuous function that is `≤ C`
  at the extreme points of a compact convex subset of `ℝ^N` is `≤ C` on the set. The sublevel
  set is closed and convex and contains the extreme points, hence the closure of their convex
  hull, which is the set (`closure_convexHull_extremePoints`).
- **H2** `convexOn_expDist_left`, `convexOn_expDist_right` (leaves),
  `continuous_expDist_left`, `continuous_expDist_right` (proved): for `t ≥ 0` and weights
  `A ≥ 0`, `t Σ A_{ij} |x_i - y_j|` is convex and continuous in `x` and in `y`. Termwise
  triangle inequality.
- **H3** `Instance.bound_of_mem_cumPolytope` (proved): for nondecreasing `θ₀`, `θ₁`,
  `x ∈ cumPolytope k p M₀ θ₀` and `y ∈ cumPolytope k q M₁ θ₁`,
  `c (1 - k) E|x - y| ≤ E|θ₀ - θ₁|`. At two extreme points: X6 and T6. Then H1 in `x` for a
  fixed extreme `y`, and H1 in `y` for the given `x` (P2, P6, H2).
- **H4** `Instance.ironed_bound` (proved; the target): H3 with `θ₀ = ᾱ`, `θ₁ = β̄`
  (`iron_monotone`) and `x = a`, `y = b` (P7).

## 2. How this differs from the written proof

- The set of step 1 is used for an arbitrary nondecreasing `θ`, not only for an ironing, and the
  statements X6, T6, H3 are stated in that generality; ironing enters only through P7 and
  `iron_monotone`.
- "Run ends suffice" (E3-E5) is proved by two inductions along a run, using only the signs of
  `α^x - x` at the two ends of a run; the chord of the convex polygon through the points
  `(Φ_i, cum (w θ) i)` is not used.
- The convex decomposition of `a` into vertices is not formed. Instead of "a compact polytope is
  the convex hull of its vertices", the closed convex hull of the extreme points is used
  (H1), applied to one vector at a time.
- Merged sides are described by a nondecreasing surjection `s : Fin N → Fin d` rather than by
  the list of run ends, and the identity between the virtual values of the merged side and the
  block sums (V3) is derived from the rent identity `sum_mul_virtualValue` rather than from the
  formula for the cumulative sums.

## 3. Checks

The chain was tested in exact rational arithmetic before the statements were written: 11,700
random instances with up to 5 types per side (point, mixed and probability-matching anchors,
zero gaps), of which 9,920 sides have virtual values that are not nondecreasing and 2,025 have
at least two pooled blocks. For each side all vertices of the set of step 1 were enumerated;
every vertex was tight at its run ends, the virtual values of its merged side were the block
averages of the ironed virtual values, and `a` was a convex combination of the vertices (exact
linear programme). The statements G6, G7, V2, V3, V4, X2, E1, E2, E5, P4, P5, T2, T3, T5 and
the conclusion of T6 were tested separately for arbitrary nondecreasing `θ` on 6,000 sides
with up to 6 types.
