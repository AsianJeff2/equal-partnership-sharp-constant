# Blueprint: the scalar denominator as an expectation (package scalar-firstbest)

Notation. `0 < k < 1`. For `x ∈ [0, 1]`, `V_x` has the law `powerMeasure x k`: the point mass at
`0` for `x = 0`, the point mass at `1` for `x = 1`, and for `0 < x < 1` the law `buyerMeasure x k`
with `P(V_x > t) = (x / t)^k` on `[x, 1)` and an atom of mass `x^k` at `1`. Write
`m_x = buyerMean x k = (x^k - k x) / (1 - k)`. `Dxy`, `Hint`, `psi` are those of `Scalar/Defs.lean`.

Results.

1. `integral_abs_powerMeasure`: `(1 - k) E|V_x + V_y - 1| = Dxy x y k` for `x, y ∈ [0, 1]`.
2. `integral_posPart_same_le`: `(1 - k) E(V_x - V_y)^+ ≤ x^k (1 - y^k)`, and
   `integral_posPart_same_le_swap`: `(1 - k) E(V_y - V_x)^+ ≤ y^k (1 - x^k)` with the same order of
   integration (`V_x` outside).
3. `potential x k τ = E|V_x - τ|`: closed form, convexity and 1-Lipschitz continuity in `τ`,
   continuity in `x` on `[0, 1]`, and the bound `1 + |τ|`.
4. `Dxy_self_eq_FB`: `Dxy x x k = 2 (1 - k) FB (1/2) x k` for `0 < x < 1/2`, and
   `Dxy_self_eq_firstBest`: the same with the first best `firstBest (1/2) (buyerLaw x) (sellerLaw x)`.

Files, in dependency order. `PairInterior.lean` does not depend on `PowerMeasure.lean` or
`Potential.lean`, so the two chains can be proved independently.

    Scalar/PowerMeasure.lean ── Scalar/Potential.lean ──┐
                                                         ├── Scalar/Pair.lean
    Extremal/FirstBest.lean ── Scalar/PairInterior.lean ─┘

Where the definitions are. `powerMeasure` is defined in `Scalar/PowerMeasure.lean` (not in
`Scalar/Potential.lean`), and `potential` in `Scalar/Potential.lean`. `Potential.lean` imports
`PowerMeasure.lean`, so importing `Auctions.Partnership.Scalar.Potential` provides both; a file that
needs only the laws imports `Auctions.Partnership.Scalar.PowerMeasure`.

Status. Proved: the assembly steps A6, B3, B6, C2, C6, C7, D2, D5 and the auxiliary lemmas named
with them below. Open leaves (18): A2, A3, A4, A5; B1, B2, the two statements of B4, B5; C3 (two
statements), C4; D1 (four statements), D3, D4.

## A. `Scalar/PowerMeasure.lean`: the laws

**A1 `isProbabilityMeasure_powerMeasure`, `powerMeasure_Icc`, `ae_mem_Icc_powerMeasure`.**
For `x ∈ [0, 1]` and `k > 0` the law is a probability measure with mass one on `[x, 1]`.
Three cases: the two point masses, and `buyerMeasure` (library: `isProbabilityMeasure_buyerMeasure`,
`buyerMeasure_Icc`).

**A2 `powerMeasure_real_singleton_one`.** `P(V_x = 1) = x^k` for all `x ∈ [0, 1]`. At `x = 0` both
sides are `0` (`0^k = 0` for `k ≠ 0`); at `x = 1` both are `1`; for `0 < x < 1` the density part
gives no mass to a point and the atom has mass `x^k` (`buyerMeasure_real_eq`).

**A3 `integral_id_powerMeasure`.** `E V_x = m_x` for all `x ∈ [0, 1]`: `m_0 = 0`, `m_1 = 1`, and
`mean_buyerLaw` in between.

**A4 `integral_mul_density_Ioo`.** For `0 < x ≤ a ≤ b`:
`∫_a^b t · k x^k t^(-k-1) dt = k x^k (b^(1-k) - a^(1-k)) / (1 - k)`, by `t · t^(-k-1) = t^(-k)` and
the power rule (exponent `-k > -1`).

**A5 `integral_sub_mul_density`.** For `0 < x ≤ τ`:
`∫_x^τ (τ - t) k x^k t^(-k-1) dt = τ - x - (x^k τ^(1-k) - x) / (1 - k)`. Split `τ - t`; the first
part is `τ (1 - (x/τ)^k) = τ - x^k τ^(1-k)` (`integral_density_Ioo`), the second is A4 with
`x^k x^(1-k) = x`; then algebra.

**A6 `integral_posPart_sub_buyerMeasure`.** For `0 < x < 1`, `x ≤ τ ≤ 1`:
`E(τ - V_x)^+ = τ - x - (x^k τ^(1-k) - x) / (1 - k)`. Three steps.
(a) `integrable_buyerMeasure_of_forall_mem_Icc`: a measurable function bounded on `[0, 1]` is
integrable for `buyerMeasure x k`, `0 < x < 1` (the integrand `(τ - v)^+` is not bounded on the whole
line, so the library lemma `integrable_buyerMeasure` does not apply to it directly).
(b) `setIntegral_posPart_mul_density`: for `τ ≤ 1`,
`∫_(x,1) (τ - t)^+ density = ∫_(x,τ) (τ - t) density`, since the positive part is the indicator of
`t < τ` times `τ - t`.
(c) By `integral_buyerMeasure` the expectation is the density integral over `(x, 1)` plus
`x^k (τ - 1)^+ = 0`; then (b) and A5.

## B. `Scalar/Potential.lean`: the potential

**B1 `potential_of_le`.** `τ ≤ x`: almost surely `V_x ≥ x ≥ τ`, so `E|V_x - τ| = m_x - τ` (A1, A3).

**B2 `potential_of_one_le`.** `τ ≥ 1`: almost surely `V_x ≤ 1 ≤ τ`, so `E|V_x - τ| = τ - m_x`.

**B3 `potential_of_mem_Icc`.** `x ≤ τ ≤ 1`:
`E|V_x - τ| = m_x + τ - 2x - 2 (x^k τ^(1-k) - x) / (1 - k)`. The interior case `0 < x < 1` is its
own lemma, `integral_abs_sub_buyerMeasure`: from `|v - τ| = (v - τ) + 2 (τ - v)^+`, `mean_buyerLaw`
and A6. At `x = 0` the formula reads `τ` and at `x = 1` (so `τ = 1`) it reads `0`, which are the
potentials of the point masses. Corollaries: `potential_zero` (`= m_x`), `potential_one`
(`= 1 - m_x`).

**B4 `convexOn_potential`, `lipschitzWith_potential`.** For fixed `v`, `τ ↦ |v - τ|` is convex and
1-Lipschitz; integrate against a probability measure (A1). `|v - τ|` is integrable because the law
is carried by `[0, 1]`.

**B5 `abs_potential_le`.** `0 ≤ E|V_x - τ| ≤ E(|V_x| + |τ|) ≤ 1 + |τ|`.

**B6 `continuousOn_potential`.** Fix `τ`. `x ↦ x^k` and hence `x ↦ m_x` are continuous
(`continuous_buyerMean`). If `τ ≤ 0` the potential is `m_x - τ` on `[0, 1]` (B1); if `τ ≥ 1` it is
`τ - m_x` (B2). If `0 < τ < 1`: by `potential_eq_ite` (B1 and B3) the potential on `[0, 1]` is the
expression "`m_x - τ` if `τ ≤ x`, else the formula of B3", and by `continuous_potential_ite` this
expression is continuous in `x` on the whole line: both branches are continuous and agree at `x = τ`
since `τ^k τ^(1-k) = τ`. No separate argument is needed at `x = 0` and `x = 1`: the closed forms hold
there (B1 to B3 include the point masses).

## C. `Scalar/PairInterior.lean`: `0 < x, y < 1`

Let `L₀ = buyerLaw x` and `L₁ = sellerLaw y` (the law of `1 - V_y`), and `prior L₀ L₁` the product.

**C1 `integral_prior_eq_integral_integral`.** For measurable integrable `f`,
`∫ f d(prior) = ∫ ∫ f(v, s) dL₁(s) dL₀(v)` (library: `integral_interim`, `interim_zero`).

**C2 `integral_abs_sub_prior`.** For any two value laws,
`E|v₀ - v₁| = E v₀ - E v₁ + 2 E(v₁ - v₀)^+`: `|a - b| = (a - b)^+ + (b - a)^+`
(`abs_sub_eq_firstBest_integrands`), the two terms are the integrands of `firstBest 0` and
`firstBest 1`, and `firstBest_zero_eq` gives `firstBest 0 = E v₀ - E v₁ + firstBest 1`. The same
pointwise identity gives `integrable_abs_sub_prior`: `|v₀ - v₁|` is integrable for the prior, which
C6 uses as well.

**C3 `firstBest_one_pair`, `firstBest_one_pair_of_le`.** By `firstBest_one_eq_integral_cdf`,
`E(v₁ - v₀)^+ = ∫_x^1 P(v₀ ≤ u) P(v₁ > u) du`. `P(v₁ > u) = 0` for `u ≥ 1 - y`. If `x + y ≥ 1`
the integral is `0`. If `x + y ≤ 1`, on `[x, 1 - y]` the factors are `1 - (x/u)^k` and
`1 - (y/(1-u))^k` (`buyerLaw_cdf`, `sellerLaw_cdf`).

**C4 `integral_revPair`.** For `x + y ≤ 1`,
`∫_x^{1-y} (1 - (x/τ)^k)(1 - (y/(1-τ))^k) dτ = revPairClosed x y k
 := 1 - x - y - x^k ((1-y)^(1-k) - x^(1-k))/(1-k) - y^k ((1-x)^(1-k) - y^(1-k))/(1-k) + x^k y^k Hint x y k`.
Expand the product (`revPairIntegrand_eq_div`) and integrate the four terms
(`integral_rpow_neg_pair`, `integral_one_sub_rpow_neg_pair`, definition of `Hint`).

**C5 `Dxy_eq_means_of_lt`, `Dxy_of_one_le`.** Algebra:
`Dxy x y k = (1 - k)(m_x + m_y - 1 + 2 revPairClosed x y k)` if `x + y < 1` (uses `x^k x^(1-k) = x`,
`y^k y^(1-k) = y`), and `Dxy x y k = (1 - k)(m_x + m_y - 1)` if `x + y ≥ 1`.

**C6 `integral_integral_abs_buyerMeasure`.** `∫∫ |v + s - 1| dμ_y(s) dμ_x(v) = E|v₀ - v₁|` under
`prior L₀ L₁`: C1 for `f(θ) = |θ₀ - θ₁|` (integrable by `integrable_abs_sub_prior`), and
`∫ g dL₁ = ∫ g(1 - s) dμ_y(s)` (`integral_sellerMeasure`).

**C7 `integral_abs_buyerMeasure`.** `(1 - k) ∫∫ |v + s - 1| = Dxy x y k`: C6, C2 with
`E v₀ = m_x`, `E v₁ = 1 - m_y`, then C3, C4 and C5.

## D. `Scalar/Pair.lean`: the statements for `x, y ∈ [0, 1]`

**D1 the four endpoint cases.** For fixed `v`, `E|v + V_y - 1|` is the potential of `V_y` at `1 - v`
(`integral_abs_add_sub_one`).
`x = 0`: `E|V_y - 1| = 1 - m_y`, and `Dxy 0 y k = 1 - k - y^k + k y` (overlap formula with `0^k = 0`
if `y < 1`; both sides `0` if `y = 1`).
`x = 1`: `E V_y = m_y`, and `Dxy 1 y k = y^k - k y` (ordered case).
`y = 0`: `E|V_x - 1| = 1 - m_x`, `Dxy x 0 k = 1 - k - x^k + k x`.
`y = 1`: `E V_x = m_x`, `Dxy x 1 k = x^k - k x`.
In the overlap formula the term `Hint` is multiplied by `0^k = 0`, so its value is irrelevant.

**D2 `integral_abs_powerMeasure` (headline).** Case split `x ∈ {0}, {1}, (0, 1)` and the same for
`y`: D1 or C7.

**D3 `integral_posPart_sub_powerMeasure_le`.** For `v ∈ [0, 1]`: `E(v - V_y)^+ ≤ v (1 - y^k)`. On
`{V_y = 1}`, of probability `y^k` (A2), `(v - V_y)^+ = 0`; elsewhere `(v - V_y)^+ ≤ v` as `V_y ≥ 0`.

**D4 `integral_posPart_same_le` (headline).** Integrate D3 over `v = V_x ∈ [0, 1]`:
`E(V_x - V_y)^+ ≤ (1 - y^k) m_x`, and `(1 - k) m_x = x^k - k x ≤ x^k`.

**D4' `integral_posPart_same_le_swap`.** `(1 - k) E(V_y - V_x)^+ ≤ y^k (1 - x^k)` with `V_x` in
the outer integral. The integrand `(s - v)^+ ≤ |v| + |s|` is integrable for the product of the two
laws (`integrable_posPart_sub_prod`), so the order of integration can be exchanged; then D4 with `x`
and `y` exchanged. The written proof uses the bound in both orders.

**D5 `Dxy_self_eq_FB`, `Dxy_self_eq_firstBest`.** C5 on the diagonal with
`revPairClosed x x k = revGains x k`, and `FB (1/2) x k = meanGap x k / 2 + revGains x k`,
`meanGap x k = 2 m_x - 1`. This is an identity between closed forms; with the library theorem
`firstBest_family` (`firstBest q (buyerLaw x) (sellerLaw x) = FB q x k`) it reads
`Dxy x x k = 2 (1 - k) firstBest (1/2) (buyerLaw x) (sellerLaw x)`.

## Checks

The closed form of the potential (B1 to B3), the identity of D2 in all cases (interior overlap,
interior ordered, each endpoint) and D5 were compared with numerical quadrature at
`k ∈ {0.2, 0.5, 0.83}` on a grid of `x`, `y`, `τ` including `0`, `1` and values of `τ` outside
`[0, 1]`; all agree to `1e-8`.
