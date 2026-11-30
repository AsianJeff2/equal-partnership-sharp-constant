# Blueprint: the discrete certificate without regularity

Goal: `firstBest S B / 2 ≤ secondBest S B` for **every** pair of distributions in the library's
class, with no regularity assumption on the seller
(`BilateralTrade.half_firstBest_le_secondBest`, `Auctions.HalfEfficiency.LowerBoundAll`).

`Auctions.HalfEfficiency.LowerBoundGeneral` already reduces this bound to the discrete statement
`BT.Discrete.HasGeneralCertificate`, and `Auctions.HalfEfficiency.Certificate.General` shows that
statement to be equivalent to the certificate property `BT.Discrete.HasCertificate` with its
weak regularity hypothesis removed.  This blueprint is the chain of lemmas that proves the
general certificate.  The regular case enters once, as a black box:
`BT.Discrete.exists_isMassSolution` (a weakly regular seller has a mass solution).

**Status.**  Every definition and every statement below is in Lean with a complete proof, with
no `sorry`; the three headlines G.10.3 to G.10.5 depend only on the three standard axioms
(`AxiomAudit.lean`).  Items marked **proved** were leaves of the chain, proved file by file
from the statements of the items before them; the assembly steps (G.2.3, G.8.2, G.8.4, G.9.2,
G.9.6, G.9.7 and G.10.1 to G.10.5) were proved from the leaves first.  The main statements of Sections 5 to 10 were checked in exact rational arithmetic on
random sellers, with holes and with `f 0 ≠ 1`.

Files, in dependency order (all under `Auctions/HalfEfficiency/Certificate/` except the last):
`CumCost`, `Hull`, `ChainCost`, `Blocks`, `Envelope`, `IronedRow`, `FineScheme`, `FineMass`,
`FineComparison`, `ConvexMinorant`, `CertificateAll`, and `Auctions/HalfEfficiency/LowerBoundAll`.

## 0. Setting and notation

`α > 0` is the multiplier (the case `α = 0` is already in the library).  The seller has masses
`f : ℕ → ℝ`, `f ≥ 0`, `0 < f 0`, `f s = 0` for `s ≥ N`; zeros below `N` (holes) are allowed and
no regularity is assumed.  From the library:

- `cum f s = ∑ t < s, f t`, total mass `T = cum f N`;
- `cumArea f b = ∑ t < b, cum f (t + 1) = ∑ s < b, f s * (b - s)` (the first-best term);
- `costMass α f s = (1 + α) * s * f s + α * cum f s` (virtual cost times mass, no division);
- `thresholdRow f m s`, `rowCost α f b m`, `rowSlack α f μ b`, `IsMassSolution α f μ`;
- `HFull f α β N b x`, the contribution of buyer `b` for a rule that may trade at or above the
  diagonal: `(1 + α) * b * tradedMass - α * ∑ b' < b, tradedMass b' - tradedVirtualCost
  - β * cumArea f b`.

New here: `cumCost α f s = ∑ t < s, costMass α f t`.  The points `(cum f u, cumCost α f u)`,
`1 ≤ u ≤ N`, are the vertices of the seller's cost polygon (holes included: a hole adds its
rent term `α * cum f t` to the cost and nothing to the mass, so only the points of sellers
with positive mass matter for the lower hull).

**Plan.**  (a) Take the lower hull polygon `Φ` of the cost points (by gift wrapping; a convex
function below the cost points of the sellers of positive mass) and the *ironed rows*:
rows that serve the blocks between consecutive hull vertices uniformly.  The ironed row of mass
`m` serves mass `m` at cost `Φ(m)`.  (b) Build a hole-free weakly regular seller on the grid
refined `K` times whose cost polygon has its vertices on or above `K * Φ` (an implicit scheme),
apply the regular theorem to it, and read its mass solution at the coarse buyers `K * b`.
(c) The rule made of the ironed rows of these masses has `HFull ≥ 0`.

## 1. Cumulative virtual cost (`CumCost.lean`, all proved)

- **G.1.1** `cumCost_succ_eq`: `cumCost α f (s + 1) = (1 + α) * s * cum f (s + 1) - cumArea f s`.
  Induction on `s`; the step is `ring` after unfolding `costMass`, `cum_succ`, `cumArea_succ`.
- **G.1.2** `sum_mul_eq`: `∑ t < b, t * f t = b * cum f b - cumArea f b`.  From
  `sum_mul_sub_eq_cumArea`.
- **G.1.3** `rowCost_eq_cumCost`: if `f s > 0` for `s < k` and `cum f k ≤ m`, then
  `rowCost α f k m = cumCost α f k` (every threshold value is `1`).
- **G.1.4** `cum_eq_of_gap`, `cumArea_eq_of_gap`: if `f t = 0` for `a ≤ t < b`, then
  `cum f b = cum f a` and `cumArea f b = cumArea f a + (b - a) * cum f a`.  Induction on `b`.
- Also `cumCost_mono`, `cumCost_nonneg`, `cumCost_one = 0`.

## 2. Lower hull by gift wrapping (`Hull.lean`)

Abstract points `(x u, y u)`, `u ∈ ℕ`, `x` nondecreasing, `M ≥ 1`.  Slopes are compared
cross-multiplied.

- `hullCand x M a`: the `u ∈ (a, M]` with `x a < x u`.  `hullMin x y M a`: the candidates of
  least slope from `a`.  `hullNext x y M a = max a (sup of hullMin)`: the largest candidate of
  least slope.  `hullVertex x y M i = hullNext^[i] 1`.  `hullLen x y M = sInf {i | x M ≤ x
  (hullVertex i)}`.
- **G.2.1** `hullMin_nonempty` (proved): a slope minimizer exists among the candidates.  Minimize
  `(y u - y a) / (x u - x a)` over the finite nonempty candidate set and cross-multiply (all
  denominators are positive).
- **G.2.2** `hullNext_mem` (proved): if there is a candidate, `hullNext` is a candidate of least
  slope.  The supremum of a nonempty finite set of naturals is an element, and it exceeds `a`.
- `slope_le_trans` (proved): transitivity of slope comparisons in cross-multiplied form, for
  real numbers with positive denominators `q`, `s`, `u`: `p * s ≤ r * q` and `r * u ≤ t * s`
  give `p * u ≤ t * q`.
- **G.2.3** `hullNext_slope_lt` (proved from G.2.2): a candidate `v` beyond `b = hullNext a`
  lies strictly above the line from `a` through `b`.  Otherwise slope `(a, v) ≤` slope
  `(a, b)`, so by `slope_le_trans` `v` is a minimizer as well, and `v ≤ b` because `b` is the
  largest one.
- Proved consequences: `lt_hullNext`, `apply_lt_apply_hullNext`, `hullNext_slope_le` (every
  candidate lies on or above the line through `a` and `hullNext a`), `hullNext_le`,
  `hullVertex_mono`, `hullVertex_le`.
- **G.2.4** `exists_le_apply_hullVertex` (proved): the chain reaches the abscissa `x M`.  While
  `x (vertex i) < x M`, the index `M` is a candidate, so the chain increases strictly; it is
  bounded by `M`.
- Proved consequences, for `i < hullLen`: `hullVertex_lt_succ`, `apply_hullVertex_lt_succ`
  (strict increase in index and abscissa), `hullVertex_above` (every `u` to the right of the
  vertex `i` lies on or above the line through the vertices `i`, `i + 1`); and
  `apply_hullVertex_hullLen`, `apply_hullVertex_of_le` (abscissa `x M` from `hullLen` on).
- **G.2.5** `hullVertex_slope_lt` (proved): consecutive slopes increase strictly.  The vertex
  `i + 2` is a candidate at the vertex `i` beyond the vertex `i + 1`; apply G.2.3 and rewrite
  the differences from `i` as sums of consecutive differences (linear arithmetic).

## 3. The polygon of a chain (`ChainCost.lean`)

Abstract `V C : ℕ → ℝ`, `r : ℕ`.  `chainSlope V C 0 = 0`,
`chainSlope V C (i + 1) = (C (i + 1) - C i) / (V (i + 1) - V i)`;
`chainCost V C r m = ∑ i < r, (chainSlope (i + 1) - chainSlope i) * max (m - V i) 0`;
`chainMass V = (V 0, V 1 - V 0, …)` with `cum (chainMass V) (i + 1) = V i` (proved).

- Proved: `chainCost_nonneg` (slopes nondecreasing), `chainCost_eq_zero` (for `m ≤ V 0`),
  `continuous_chainCost`, and `sum_chainSlope_mul_sub` (the partial sums with the hinges
  replaced by their linear branches, by induction).
- **G.3.1** `convexOn_chainCost` (proved): with nondecreasing slopes the polygon is convex.  A
  sum of nonnegative multiples of the convex hinges `m ↦ max (m - V i) 0`.
- **G.3.2** `chainCost_eq_of_mem` (proved): for `V` strictly increasing up to `r`, `C 0 = 0`,
  `j < r` and `V j ≤ m ≤ V (j + 1)`:
  `chainCost V C r m = C j + chainSlope V C (j + 1) * (m - V j)`.  The hinges `i ≤ j` are on
  their linear branch, the others vanish; then `sum_chainSlope_mul_sub`.
- **G.3.3** `chainCost_apply` (proved): `chainCost V C r (V j) = C j` for `j ≤ r`.  G.3.2 at an
  end point of a piece.
- **G.3.4** `thresholdRow_chainMass_mul` (proved): for `V i < V (i + 1)`,
  `thresholdRow (chainMass V) m (i + 1) * (C (i + 1) - C i)
  = chainSlope (i + 1) * (max (m - V i) 0 - max (m - V (i + 1)) 0)`.  Three cases for `m`.
- **G.3.5** `sum_thresholdRow_chainMass` (proved): for `m ≤ V r`,
  `∑ i < r, thresholdRow (chainMass V) m (i + 1) * (C (i + 1) - C i) = chainCost V C r m`.
  G.3.4 and summation by parts; the boundary term has the factor `max (m - V r) 0 = 0`.

## 4. Blocks (`Blocks.lean`)

For `k : ℕ → ℕ` with `k i < k (i + 1)` for `i < r`: `blockIndex k r s` is the number of
`i ≤ r` with `k i ≤ s` (nondecreasing in `s`, proved).

- **G.4.1** `blockIndex_of_lt`, `blockIndex_of_mem`, `blockIndex_of_le` (proved): the value is
  `0` for `s < k 0`, `i + 1` for `k i ≤ s < k (i + 1)`, and `r + 1` for `k r ≤ s`.  Identify
  the filtered set using the monotonicity of the chain (`chain_le_chain`, proved).
- **G.4.2** `sum_blockIndex_range` (proved): the sum of `τ (blockIndex s) * h s` over
  `s < k j`, regrouped by blocks.  Induction on `j`, splitting the range at `k j`.
- **G.4.3** `sum_blockIndex` (proved): for `k r ≤ N`,
  `∑ s < N, τ (blockIndex k r s) * h s = τ 0 * ∑ s < k 0, h s + ∑ i < r, τ (i + 1) *
  (∑ s < k (i + 1), h s - ∑ s < k i, h s) + τ (r + 1) * (∑ s < N, h s - ∑ s < k r, h s)`.
  G.4.2 at `j = r` and the last block.

## 5. The lower hull polygon of a seller (`Envelope.lean`)

`envVertex α f N i = hullVertex (cum f) (cumCost α f) N i` (so the vertex `0` is `u = 1`, the
lowest seller alone), `envLen`, `envCum i = cum f (envVertex i)`,
`envCumCost i = cumCost α f (envVertex i)`, and
`envCost α f N = chainCost (envCum) (envCumCost) (envLen)`.

- Proved from Section 2: `envCum_lt_succ`, `envCum_mono`, `envCum_envLen = cum f N`,
  `envCum_of_le`, `envVertex_lt_succ`, `envVertex_le`, `envCum 0 = f 0`, `envCumCost 0 = 0`.
- **G.5.1** `envSlope_mono` (proved): the slopes are nonnegative and nondecreasing.  The first
  slope is a quotient of a nonnegative by a positive number (`cumCost_mono`); the others are
  G.2.5 after dividing.
- Proved from G.5.1 and Section 3: `convexOn_envCost`, `continuous_envCost`, `envCost_nonneg`,
  `envCost_eq_zero` (for `m ≤ f 0`).
- **G.5.2** `exists_envVertex_lt_le` (proved): a seller `i ≥ 1` with `f i > 0` has
  `envVertex j < i + 1 ≤ envVertex (j + 1)` for some `j < envLen`.  The last vertex is `≥ i + 1`
  because its abscissa is the total mass and `cum f (i + 1) > cum f i`; take the first vertex
  that is `≥ i + 1`.
- **G.5.3** `envCost_le` (proved): `envCost α f N (cum f (i + 1)) ≤ cumCost α f (i + 1)` for
  every seller `i` with `f i > 0`.  For `i = 0` both sides are `0`.  Otherwise G.5.2, the value
  of the polygon on the piece `j` (G.3.2) and `hullVertex_above` at `u = i + 1`.

## 6. Ironed rows (`IronedRow.lean`)

`pooledMass α f N = chainMass (envCum α f N)` (block masses) and
`ironedRow α f N m s = thresholdRow (pooledMass) m (blockIndex (envVertex) (envLen) s)`.

- Proved: values in `[0, 1]`, `ironedRow_mono` (in `m`), `ironedRow_antitone` (in `s`; from
  G.6.1), `ironedRow_zero`, `pooledMass_nonneg`, `cum_pooledMass`.
- **G.6.1** `pooledMass_pos_of_pos_succ` (proved): a block of positive mass sits on a block of
  positive mass (positive increments of `envCum` occur exactly below `envLen`).
- **G.6.2** `sum_mul_ironedRow` (proved): for `0 ≤ m ≤ cum f N`,
  `∑ s < N, f s * ironedRow α f N m s = m`.  Regroup by blocks (G.4.3 with `h = f`): the block
  sums are the block masses and the last block has mass `0`; then `sum_mul_thresholdRow` for
  the block masses.
- **G.6.3** `sum_ironedRow_mul_costMass` (proved): for `m ≤ cum f N`,
  `∑ s < N, ironedRow α f N m s * costMass α f s = envCost α f N m`.  Regroup by blocks (G.4.3
  with `h = costMass α f`): the first block costs `cumCost α f 1 = 0`, the last block is not
  served (its mass is `0`), and the middle sum is G.3.5.

## 7. The fine scheme (`FineScheme.lean`)

`IsFineCost c T Θ`: `0 < c ≤ T`, `Θ` convex, continuous and nonnegative on `[0, T]`, zero on
`[0, c]`.  The scheme: `fineCum 0 = c`,
`fineCum (j + 1) = sSup {q ∈ [fineCum j, T] | 0 ≤ fineDefect (j + 1) q}`, with
`fineArea j = ∑ i < j, fineCum i` and `fineDefect j q = (1 + α) * j * q - Θ q - fineArea j`.
Proved: `fineCum_succ`, `fineDefect_succ`
(`fineDefect (j + 1) q = fineDefect j q + (1 + α) * q - fineCum j`).

- **G.7.1** `fineCum_succ_mem` (proved): if `c ≤ fineCum j ≤ T` and
  `0 ≤ fineDefect j (fineCum j)`, the supremum is attained:
  `fineCum j ≤ fineCum (j + 1) ≤ T` and `0 ≤ fineDefect (j + 1) (fineCum (j + 1))`.  The set
  contains `fineCum j` (defect `≥ α * fineCum j`) and is compact (closed in a compact interval
  by continuity).
- **G.7.2** `fineDefect_succ_neg` (proved): under the same hypotheses the defect `j + 1` is
  negative on `(fineCum (j + 1), T]` (a point with nonnegative defect is in the set).
- **G.7.3** `fineCum_inv` (proved): for all `j`: `c ≤ fineCum j ≤ T`,
  `0 ≤ fineDefect j (fineCum j)`, and `fineDefect j ≤ 0` on `(fineCum j, T]`.  Induction with
  G.7.1, G.7.2; the base uses `Θ c = 0` and `Θ ≥ 0`.
- Proved from these: `fineCum_mono`, `le_fineCum`, `fineCum_le`, `fineCum_eq_of_le`.
- **G.7.4** `concaveOn_fineDefect` (proved): affine minus convex.
- **G.7.5** `exists_pos_of_concaveOn` (proved): a concave function on `[a, b]`, `a < b`, positive
  at `a`, is positive at some point of `(a, b]` (take `b`, or a point close to `a`).
- **G.7.6** `fineDefect_fineCum_eq_zero` (proved): if `fineCum j < T` the defect at the vertex is
  `0`.  It is `≥ 0`; if positive, G.7.5 contradicts the last part of G.7.3.
- **G.7.7** `fineCum_lt_succ` (proved): if `fineCum j < T` then `fineCum j < fineCum (j + 1)`.
  The defect `j + 1` is positive at `fineCum j`; by G.7.5 it is positive somewhere to the
  right, which contradicts G.7.2 if the scheme did not move.
- **G.7.8** `fineDefect_succ_nonneg` (proved): `0 ≤ fineDefect (j + 1)` on
  `[fineCum j, fineCum (j + 1)]` (concave, nonnegative at both ends).
- `fineDefect_succ_le` (proved from G.7.3, G.7.6): if `fineCum j < T` then
  `fineDefect (j + 1) q ≤ (1 + α) * q - fineCum j` for `q ∈ [fineCum j, T]`.
- **G.7.9** `exists_fineCum_eq` (proved): `fineCum J = T` for some `J`.  If `fineCum j < T` then
  `fineDefect j T ≤ 0` and `fineArea j ≤ j * T` give `α * T * j ≤ Θ T`.

## 8. The fine seller (`FineMass.lean`)

`fineMass 0 = c`, `fineMass (j + 1) = fineCum (j + 1) - fineCum j`.  Proved:
`cum (fineMass) (j + 1) = fineCum j`, `cumArea (fineMass) j = fineArea j`, nonnegativity,
finite support, `cum (fineMass) k ≤ T`, and by G.1.1
`cumCost α (fineMass) (j + 1) = Θ (fineCum j) + fineDefect j (fineCum j)` (`cumCost_fineMass`):
the vertices of the fine seller's cost polygon lie on or above the graph of `Θ`.

- **G.8.1** `fineMass_pos_of_lt` (proved): if `fineCum k < T`, then `fineMass s > 0` for
  `s ≤ k + 1` (G.7.7).
- `convex_chord_step` (proved): for `Θ` convex on `[0, T]`, `0 ≤ a < b < d ≤ T` and `δ ≥ 0`,
  `(Θ b - Θ a) * (d - b) ≤ (Θ d + δ - Θ b) * (b - a)` (`ConvexOn.slope_mono_adjacent`,
  cross-multiplied).
- **G.8.2** `isWeaklyRegular_fineMass` (proved from G.7.6, G.7.7): the fine seller is weakly
  regular at `α`.  At `s = 0` and where `fineMass (s + 1) = 0` the cross-multiplied condition
  is trivial.  Otherwise the two cost increments are `Θ b - Θ a` and `Θ d + δ - Θ b` for three
  consecutive vertices `a < b < d` and the defect `δ ≥ 0` at `d`, and the claim is
  `convex_chord_step`.
- **G.8.3** `le_rowCost_fineMass_step` (proved): for `fineCum k < m ≤ fineCum (k + 1)`,
  `Θ m ≤ Θ (fineCum k) + thresholdRow (fineMass) m (k + 1) * costMass α (fineMass) (k + 1)`
  (the chord between two points on or above the graph of `Θ` lies above `Θ`).
- `le_rowCost_fineMass_piece` (proved from G.1.3, G.7.6, G.8.1, G.8.3): for
  `fineCum k < m ≤ fineCum (k + 1)`, `Θ m ≤ rowCost α (fineMass) (k + 2) m`.  The sellers up to
  `k` are served in full at the cost `cumCost α (fineMass) (k + 1) = Θ (fineCum k)`, and G.8.3
  covers the seller `k + 1`.
- **G.8.4** `le_rowCost_fineMass` (proved from the previous item): for
  `0 ≤ m ≤ cum (fineMass) k`, `Θ m ≤ rowCost α (fineMass) k m`.  Induction on `k`; the new term
  vanishes if `m ≤ cum (fineMass) k`; a mass in `(0, c]` has `Θ m = 0`; the remaining case is
  the previous item.

## 9. The comparison and the mass sequence (`FineComparison.lean`, `ConvexMinorant.lean`)

Here `c = f 0`, `T = cum f N`, `K : ℕ`, and `Θ (cum f (i + 1)) ≤ K * cumCost α f (i + 1)` for
every seller `i` with `f i > 0`.

- **G.9.1** (leaves of `FineComparison.lean`, proved)
  - `mul_sub_sum_le`: for nondecreasing `q`, `j * x - ∑ i < j, q i` is largest at an index
    `j₀` with `q i ≤ x` for `i < j₀` and `x ≤ q j₀`.
  - `exists_fineCum_lt_le`: every `x ∈ (c, T]` lies in some `(fineCum j, fineCum (j + 1)]`
    (G.7.9).
  - `mul_cum_sub_le_sum`: if every seller `t ∈ [a, b)` of positive mass has `j ≤ K * t`, then
    `j * (cum f b - cum f a) ≤ K * (∑ t < b, t * f t - ∑ t < a, t * f t)`.
  - `fine_le_of_gap`: transfer of the bound of G.9.2 from a seller `i'` to `i > i'` when all
    sellers of positive mass in `(i', i]` have `j ≤ K * t` (previous item and G.1.2).
  - `fine_le_of_mul_le`: the bound of G.9.2 at `j + 1` when
    `fineCum j < cum f (i + 1) ≤ fineCum (j + 1)` and `K * i ≤ j + 1`: the defect bound
    `fineDefect (j + 1) ≤ (1 + α) * T`, the hypothesis on `Θ`, and G.1.1.
- **G.9.2** `fine_legendre_le` (proved from G.9.1): for every seller `i` with `f i > 0` and
  every `j`,
  `j * cum f (i + 1) - fineArea j ≤ K * (i * cum f (i + 1) - cumArea f i) + (1 + α) * T`.
  It is proved in three steps.
  - `exists_prev_pos_seller` (proved): if `f 0 > 0` and `J < K * i`, there is `i' < i` with
    `f i' > 0`, `K * i' ≤ J`, and `J < K * t` for every seller `t ∈ (i', i]` of positive mass
    (the greatest `t ≤ i` with `f t > 0` and `K * t ≤ J`).
  - `fine_legendre_le_piece` (proved): the bound at the fine index `j + 1` for a seller `i`
    with `fineCum j < cum f (i + 1) ≤ fineCum (j + 1)`, given the bound at `j + 1` for every
    seller `i' < i` of positive mass.  If `K * i ≤ j + 1` it is `fine_le_of_mul_le`; otherwise
    take `i'` from the previous item and transfer with `fine_le_of_gap`.
  - The bound itself: strong induction on `i`.  For `i = 0`, `mul_sub_sum_le` at `j₀ = 0`.
    For `i ≥ 1` locate `cum f (i + 1)` in a piece `(fineCum j₀, fineCum (j₀ + 1)]`
    (`exists_fineCum_lt_le`), reduce to `j = j₀ + 1` (`mul_sub_sum_le`) and apply the piece
    lemma.
- **G.9.3** `mul_cumArea_sub_le_fineArea` (proved):
  `K * cumArea f b - (1 + α) * T ≤ fineArea (K * b)`.  G.9.2 at the greatest seller `i ≤ b - 1`
  of positive mass and `j = K * b`, with the gap formulas G.1.4.
- **G.9.4** (`ConvexMinorant.lean`) `mul_sum_add_le_sum_range_mul` (proved): for nondecreasing
  `μ` with `μ 0 = 0`, `K ≥ 1`, `b ≥ 1`:
  `K * ∑ j < b, μ (K * j) + (K - 1) * μ 1 ≤ ∑ k < K * b, μ k`.  Induction on `b`.
- **G.9.5** `IsMassSolution.le_mul_apply_one` (proved): `f 0 / 2 ≤ (1 + α) * μ 1` (row `1`).
- **G.9.6** `coarse_slack_nonneg` (proved from G.8.4, G.9.3, G.9.4, G.9.5): if
  `(1 + α)² * T ≤ α * (K - 1) * f 0` and `μ` is a mass solution of the fine seller for
  `Θ = K * Φ`, then for every `b`
  `0 ≤ (1 + α) * b * μ (K * b) - Φ (μ (K * b)) - α * ∑ j < b, μ (K * j) - cumArea f b / 2`.
  `K` times the right side minus the row slack of `μ` at `K * b` is the sum of three brackets:
  `rowCost - K * Φ ≥ 0`, `α * (∑ k < K b, μ k - K * ∑ j < b, μ (K j)) ≥ α * (K - 1) * μ 1`, and
  `(fineArea (K b) - K * cumArea f b) / 2 ≥ -(1 + α) * T / 2`.
- **G.9.7** `exists_masses_of_convex_minorant` (proved from G.9.6, G.8.2 and
  `exists_isMassSolution`): for `Φ` convex, continuous, nonnegative on `[0, T]`, zero on
  `[0, f 0]`, with `Φ (cum f (i + 1)) ≤ cumCost α f (i + 1)` at sellers of positive mass, there
  is a nondecreasing `m` in `[0, T]`, `m 0 = 0`, with
  `0 ≤ (1 + α) * b * m b - Φ (m b) - α * ∑ j < b, m j - cumArea f b / 2` for all `b`.  Choose
  `K` with `(1 + α)² * T ≤ α * (K - 1) * f 0` and put `m b = μ (K * b)`.

## 10. The certificate and the headline (`CertificateAll.lean`, `LowerBoundAll.lean`; all proved from the leaves)

- **G.10.1** `HFull_ironedRule`: for `m b ∈ [0, T]` and the rule `x s b = ironedRow (m b) s`,
  `HFull f α β N b x = (1 + α) * b * m b - envCost (m b) - α * ∑ j < b, m j - β * cumArea f b`.
  By the definition of `HFull`, G.6.2 and G.6.3.
- **G.10.2** `exists_HFull_nonneg`: for `α > 0` the ironed rule of the masses of G.9.7 for
  `Φ = envCost α f N` (hypotheses by Section 5) has values in `[0, 1]`, is nondecreasing in
  `b`, nonincreasing in `s`, vanishes at `b = 0`, and has `HFull f α (1 / 2) N b x ≥ 0`.
- **G.10.3** `hasGeneralCertificate` (**headline**): `HasGeneralCertificate`.  `α = 0` is
  `exists_HFull_nonneg_zero`; `α > 0` is G.10.2.
- **G.10.4** `hasCertificate_of_nonneg` (**headline**): the conclusion of `HasCertificate`
  for all nonnegative finitely supported `f` with `0 < f 0`, by `hasGeneralCertificate_iff`
  (cutting the rule to the triangle below the diagonal).
- **G.10.5** `half_firstBest_le_secondBest` (**headline**): `firstBest S B / 2 ≤ secondBest S B`
  for all `S`, `B`, by `half_firstBest_le_secondBest_of_hasGeneralCertificate`.

## 11. File dependencies

The files were proved independently of each other (each leaf only uses statements of earlier
files, never their proofs):

| File | Leaves | Uses |
|---|---|---|
| `Hull` | G.2.1, G.2.2, G.2.4, G.2.5 (4) | mathlib only |
| `ChainCost` | G.3.1 to G.3.5 (5) | `ThresholdRow` |
| `Blocks` | G.4.1 (three statements), G.4.2, G.4.3 (5) | mathlib only |
| `Envelope` | G.5.1 to G.5.3 (3) | `Hull`, `ChainCost`, `CumCost` |
| `IronedRow` | G.6.1 to G.6.3 (3) | `Envelope`, `Blocks` |
| `FineScheme` | G.7.1 to G.7.9 (9) | mathlib only |
| `FineMass` | G.8.1, G.8.3 (2) | `FineScheme`, `CumCost` |
| `FineComparison` | G.9.1 (five statements), G.9.3 (6) | `FineScheme`, `CumCost` |
| `ConvexMinorant` | G.9.4, G.9.5 (2) | `Masses` |

All leaves are proved.

## 12. Notes on the formalization choices

- **Rows above the diagonal are allowed.**  The ironed rule may trade with sellers at or above
  the buyer.  With `HFull` the row function of an ironed rule is the row inequality of its
  masses by definition (G.10.1), and `hasGeneralCertificate_iff` cuts the rule afterwards.  A
  truncation of the masses at the last hull vertex below the buyer would give the same
  certificate directly in terms of `H`; it is not needed.
- **The lower hull polygon is defined by its vertices.**  Gift wrapping gives the vertices by a
  recursion with a finite minimization at each step, and the polygon is written as a sum of
  hinge functions, which makes convexity, continuity and nonnegativity immediate.  That the
  polygon is the greatest convex minorant of the cost polygon is not used and not proved; the
  Lean docstrings call it the lower hull polygon and do not call it the convex envelope.
- **No scaling to `f 0 = 1`.**  All statements carry a general `f 0 > 0`; the mesh condition is
  `(1 + α)² * cum f N ≤ α * (K - 1) * f 0`.
- **The first-best comparison avoids the seller's quantile cost function.**  The statement
  G.9.2 is quantified over all fine indices `j`; its supremum over `j` is the Legendre form of
  the cost of the cheapest mass `cum f (i + 1)` of the fine seller, so no sums of clamped
  masses are needed, and G.9.3 is the case `j = K * b`.
- **The scheme is defined for all indices.**  After it reaches `T` the supremum in the
  recursion is `T` again, so there is no stopping index in the definitions; termination
  (G.7.9) is only used for the finite support of the fine seller and to locate a mass in a
  piece of the scheme.
