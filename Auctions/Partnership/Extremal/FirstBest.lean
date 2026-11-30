/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Cdf
import Auctions.Partnership.Extremal.Moments

/-!
# An explicit family of pairs of value laws: the first best

For the family of `Auctions.Partnership.Extremal.Law` with `0 < x < 1 / 2` and `0 < k < 1`, the
first best at the share `q` of partner `0` is `FB q x k = (1 - q) * meanGap x k + revGains x k`
(`Extremal.firstBest_family`), and it is positive for `q ∈ [0, 1]` (`Extremal.FB_pos`).

The file first records two statements for arbitrary value laws:
`LawTwoPartner.firstBest_one_eq_integral_cdf`, the first best at the share `1` as the integral of
`P(v₀ ≤ u) * P(v₁ > u)`, and `LawTwoPartner.firstBest_zero_eq`, the first best at the share `0`
as the difference of the means plus the first best at the share `1`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (L₀ L₁ : ValueLaw)

/-- The expected highest valuation of two independent laws carried by `[a, b]` (only the lower
bound of `L₀` is needed below): `b - ∫ u in a..b, L₀.cdf u * L₁.cdf u`.

Proof sketch.  `integral_eq_sub_intervalIntegral_measureReal (prior L₀ L₁)` for
`X θ = max (θ 0) (θ 1)` (measurable; almost surely `a ≤ θ 0 ≤ X θ` and `X θ ≤ b`, from
`Environment.ae_mem_typeBox (env 0 L₀ L₁)` and `mem_typeBox_iff`).  For each `u`,
`{θ | max (θ 0) (θ 1) ≤ u}` is the rectangle `{θ | θ 0 ≤ u ∧ θ 1 ≤ u}` (`max_le_iff`), and its
probability is `L₀.cdf u * L₁.cdf u`: integrate the product of indicators with
`integral_prior_mul` and `ValueLaw.integral_ite_le` (or use `Measure.pi_pi` on
`Set.pi univ ![Iic u, Iic u]`).  Conclude with `intervalIntegral.integral_congr`. -/
theorem integral_max_prior {a b : ℝ} (ha : a ≤ L₀.lo) (hb₀ : L₀.hi ≤ b) (hb₁ : L₁.hi ≤ b) :
    ∫ θ, max (θ 0) (θ 1) ∂prior L₀ L₁ = b - ∫ u in a..b, L₀.cdf u * L₁.cdf u := by
  sorry

/-- The first best at the share `1`, `E[(v₁ - v₀)⁺]`, is the integral of
`P(v₀ ≤ u) * P(v₁ > u)`.

Proof sketch.  `firstBest 1 L₀ L₁ = ∫ θ, max (θ 0) (θ 1) ∂prior - ∫ θ, θ 0 ∂prior`
(unfold, `integral_sub`; integrability by `Environment.integrable_of_abs_le_on_typeBox`).  The
first term is `integral_max_prior`.  The second is `L₀.mean`
(`integral_prior_add_eval` with `g = 0`, or `measurePreserving_eval`), and
`L₀.mean = b - ∫ u in a..b, L₀.cdf u` by `integral_eq_sub_intervalIntegral_measureReal L₀.law
measurable_id` with the bounds `a` and `b` (`L₀.ae_mem_Icc`).  Subtract, using
`intervalIntegral.integral_sub` (monotone functions are interval integrable:
`Monotone.intervalIntegrable`, `ValueLaw.monotone_cdf`; the product is measurable and bounded)
and `mul_sub`, `mul_one`. -/
theorem firstBest_one_eq_integral_cdf {a b : ℝ} (ha : a ≤ L₀.lo) (hb₀ : L₀.hi ≤ b)
    (hb₁ : L₁.hi ≤ b) :
    firstBest 1 L₀ L₁ = ∫ u in a..b, L₀.cdf u * (1 - L₁.cdf u) := by
  sorry

/-- The first best at the share `0` is the difference of the means plus the first best at the
share `1`: `E[(v₀ - v₁)⁺] = E[v₀] - E[v₁] + E[(v₁ - v₀)⁺]`.

Proof sketch.  Pointwise
`max a b - (0 * a + (1 - 0) * b) = (a - b) + (max a b - (1 * a + (1 - 1) * b))` (`ring`).
Unfold `firstBest`, split with `integral_add` (`integrable_firstBest 1 L₀ L₁`, and the
difference of the coordinates, integrable by `integrable_prior_add_eval` with the identity,
which is integrable for each law by `Integrable.of_bound` and `ValueLaw.ae_mem_Icc`), and
evaluate `∫ θ, (θ 0 + -θ 1) ∂prior = L₀.mean - L₁.mean` with `integral_prior_add_eval`,
`integral_neg`. -/
theorem firstBest_zero_eq :
    firstBest 0 L₀ L₁ = L₀.mean - L₁.mean + firstBest 1 L₀ L₁ := by
  sorry

end LawTwoPartner

namespace Extremal

open LawTwoPartner

/-- The integral of `(1 - (x / τ) ^ k) * (1 - (x / (1 - τ)) ^ k)` over `[x, 1 - x]` is
`revGains x k`.

Proof sketch.  For `τ ∈ [x, 1 - x]` (so `τ > 0` and `1 - τ > 0`), `Real.div_rpow hx.le` and
`Real.rpow_neg` give `(x / τ) ^ k = x ^ k * τ ^ (-k)` and
`(x / (1 - τ)) ^ k = x ^ k * (1 - τ) ^ (-k)`; expand the product
(`intervalIntegral.integral_congr`, `ring`) into
`1 - x ^ k * τ ^ (-k) - x ^ k * (1 - τ) ^ (-k) + (x ^ k) ^ 2 * (τ ^ (-k) * (1 - τ) ^ (-k))`.
Integrate term by term (`intervalIntegral.integral_add`, `integral_sub`, `integral_const_mul`;
the powers are continuous on the interval, away from `0`):
`∫ τ in x..(1 - x), τ ^ (-k) = ((1 - x) ^ (1 - k) - x ^ (1 - k)) / (1 - k)` by `integral_rpow`
(`-k > -1`), the same value for `(1 - τ) ^ (-k)` by `intervalIntegral.integral_comp_sub_left`,
and the last term is `betaInt x k` by definition.  Unfold `revGains`; `ring`. -/
theorem integral_revGains {x k : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) :
    ∫ τ in x..(1 - x), (1 - (x / τ) ^ k) * (1 - (x / (1 - τ)) ^ k) = revGains x k := by
  sorry

/-- `revGains x k` is positive for `0 < x < 1 / 2` and `0 < k < 1`.

Proof sketch.  Rewrite with `integral_revGains`.  The integrand is continuous on `[x, 1 - x]`
and positive on `(x, 1 - x)`: there `x / τ < 1` and `x / (1 - τ) < 1`, so both powers are less
than `1` (`Real.rpow_lt_one` with a nonnegative base and `0 < k`).  Conclude with
`intervalIntegral.intervalIntegral_pos_of_pos_on` (`x < 1 - x`). -/
theorem revGains_pos {x k : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) :
    0 < revGains x k := by
  sorry

variable {x k : ℝ} (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k)

local notation "L₀" => buyerLaw hx hx1 hk

local notation "L₁" => sellerLaw hx hx1 hk

/-- The first best of the family at the share `1`, `E[(v₁ - v₀)⁺]`, as an integral over
`[x, 1 - x]`.

Proof sketch.  `firstBest_one_eq_integral_cdf L₀ L₁` with `a = x`, `b = 1` (the hypotheses are
`le_rfl`, `le_rfl` and `1 - x ≤ 1`).  Split `∫ u in x..1 = ∫ u in x..(1 - x) + ∫ u in (1 - x)..1`
(`intervalIntegral.integral_add_adjacent_intervals`; both pieces are interval integrable, the
integrand being measurable and bounded).  On `[1 - x, 1]`, `L₁.cdf u = 1`
(`ValueLaw.cdf_of_hi_le`), so the second piece is `0` (`intervalIntegral.integral_congr`,
`intervalIntegral.integral_zero`).  On `[x, 1 - x]`, `buyerLaw_cdf` (as `1 - x < 1`) and
`sellerLaw_cdf` (as `0 < x`) give the stated integrand. -/
theorem firstBest_one_family (hx2 : x < 1 / 2) :
    firstBest 1 L₀ L₁ =
      ∫ τ in x..(1 - x), (1 - (x / τ) ^ k) * (1 - (x / (1 - τ)) ^ k) := by
  sorry

/-- The first best of the family at the share `0` is at least the probability `(x ^ k) ^ 2` that
both partners are at their atoms.

Proof sketch.  `firstBest_zero`; for every `θ`,
`buyerAtom (θ 0) * sellerAtom (θ 1) ≤ max (θ 0 - θ 1) 0` (if `θ 0 = 1` and `θ 1 = 0` both sides
are `1`, otherwise the left side is `0`).  `integral_mono` (left side integrable by
`integrable_prior_mul`, right side as in `integrable_firstBest 0`), and the left integral is
`x ^ k * x ^ k` by `integral_prior_mul`, `integral_buyerAtom`, `integral_sellerAtom`. -/
theorem sq_le_firstBest_zero : (x ^ k) ^ 2 ≤ firstBest 0 L₀ L₁ := by
  sorry

/-- **Headline.**  For `0 < x < 1 / 2` and `0 < k < 1`, the first-best gains of the family at
every share `q` of partner `0` are
`FB q x k = (1 - q) * meanGap x k + revGains x k`. -/
theorem firstBest_family (hx2 : x < 1 / 2) (hk1 : k < 1) (q : ℝ) :
    firstBest q L₀ L₁ = FB q x k := by
  rw [firstBest_eq, firstBest_zero_eq, mean_buyerLaw hx hx1 hk hk1, mean_sellerLaw hx hx1 hk hk1,
    firstBest_one_family hx hx1 hk hx2, integral_revGains hx hx2 hk hk1]
  unfold FB meanGap
  ring

/-- For `0 < x < 1 / 2`, `0 < k < 1` and `q ∈ [0, 1]` the closed form of the first best is
positive.

Proof sketch.  `FB q x k = q * revGains x k + (1 - q) * FB 0 x k` (unfold `FB`, `ring`).
`revGains_pos` gives the first factor; `FB 0 x k = firstBest 0 L₀ L₁` by `firstBest_family`, at
least `(x ^ k) ^ 2 > 0` by `sq_le_firstBest_zero` and `Real.rpow_pos_of_pos hx`.  A convex
combination of two positive numbers is positive (`nlinarith`, or split `q = 0`). -/
theorem FB_pos (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) : 0 < FB q x k := by
  sorry

end Extremal

end Auctions
