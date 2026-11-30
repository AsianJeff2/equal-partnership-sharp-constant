/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.IntervalRestrict
import Auctions.Partnership.Law.LayerCake
import Auctions.Partnership.Law.MedianSplit

/-!
# The gains of the median-split rule

With `F`, `H` the distribution functions of `L₀`, `L₁`, put `X = 2 * F - 1`, `Y = 1 - 2 * H`,
`J = ∫ z in a..b, X z * Y z` and `K m = Y m * ∫ z in a..m, X z + X m * ∫ z in m..b, Y z`.  For
medians `a` of `L₀` and `b` of `L₁` and a cut `a ≤ m ≤ b`, the gains of the median-split rule at
equal shares are `firstBest (1/2) L₀ L₁ - (J - K m) / 4`.

The loss relative to the first best is the expected forgone trade in the two regions
`{θ 0 < θ 1 ≤ m}` and `{m < θ 0 < θ 1}`; the weighted layer-cake formula turns the two terms
into `∫ z in a..m, (F z - 1/2) * (H m - H z)` and `∫ z in m..b, (F z - F m) * (1/2 - H z)`.

## Main definitions

* `LawTwoPartner.splitX`, `LawTwoPartner.splitY`, `LawTwoPartner.splitJ`,
  `LawTwoPartner.splitK`.

## Main statements

* `LawTwoPartner.gains_splitRule_eq_sub`, `LawTwoPartner.integral_lossLow`,
  `LawTwoPartner.integral_lossHigh`.
* `LawTwoPartner.gains_splitRule`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (L₀ L₁ : ValueLaw) (a b m : ℝ)

/-- `X = 2 * F - 1`, with `F` the distribution function of `L₀`. -/
noncomputable def splitX (z : ℝ) : ℝ :=
  2 * L₀.cdf z - 1

/-- `Y = 1 - 2 * H`, with `H` the distribution function of `L₁`. -/
noncomputable def splitY (z : ℝ) : ℝ :=
  1 - 2 * L₁.cdf z

/-- `J = ∫ z in a..b, X z * Y z`. -/
noncomputable def splitJ : ℝ :=
  ∫ z in a..b, splitX L₀ z * splitY L₁ z

/-- `K m = Y m * ∫ z in a..m, X z + X m * ∫ z in m..b, Y z`. -/
noncomputable def splitK : ℝ :=
  splitY L₁ m * (∫ z in a..m, splitX L₀ z) + splitX L₀ m * ∫ z in m..b, splitY L₁ z

variable {L₀ L₁ a b}

/-- The gains integrand of the median-split share at a profile: the first-best integrand minus
the forgone trade in the two regions.

Proof sketch.  Unfold `splitShare`.  If `θ 1 ≤ θ 0`: `max (θ 1 - θ 0) 0 = 0`,
`max (θ 0) (θ 1) = θ 0`, `ring`.  Otherwise `max (θ 1 - θ 0) 0 = θ 1 - θ 0` and
`max (θ 0) (θ 1) = θ 1`; split on `θ 1 ≤ m` (then `θ 0 ≤ m`) and on `m < θ 0` (then `m < θ 1`),
simplify the conditionals (`if_pos`, `if_neg`) and `ring` in each of the three cases. -/
theorem gains_integrand_splitShare (θ : Fin 2 → ℝ) :
    (splitShare L₀ L₁ a b m θ - 1 / 2) * θ 0 +
        ((1 - splitShare L₀ L₁ a b m θ) - (1 - 1 / 2)) * θ 1 =
      (max (θ 0) (θ 1) - (1 / 2 * θ 0 + (1 - 1 / 2) * θ 1)) -
        ((1 - L₀.lowerSel a (θ 0)) * (if θ 0 ≤ m then (1 : ℝ) else 0)) *
          (if θ 1 ≤ m then (1 : ℝ) else 0) * max (θ 1 - θ 0) 0 -
        (if m < θ 0 then (1 : ℝ) else 0) *
          (L₁.lowerSel b (θ 1) * (if m < θ 1 then (1 : ℝ) else 0)) * max (θ 1 - θ 0) 0 := by
  sorry

/-- The gains of the median-split rule are the first best minus the two expected losses.

Proof sketch.  Unfold `gains`, `firstBest`; rewrite the integrand with `coe_splitRule` and
`gains_integrand_splitShare` (`integral_congr_ae`), and split with `integral_sub` twice.  The
first-best integrand is integrable by `integrable_firstBest`; each loss integrand is measurable
(`measurable_lowerSel`, `Measurable.ite`, `measurable_pi_apply`) and bounded on the type box by
`|θ 1| + |θ 0|` times `1` (`IsMedian.lowerSel_mem`), so
`Environment.integrable_of_abs_le_on_typeBox` applies. -/
theorem gains_splitRule_eq_sub (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) :
    gains (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) =
      firstBest (1 / 2) L₀ L₁ -
        (∫ θ, ((1 - L₀.lowerSel a (θ 0)) * (if θ 0 ≤ m then (1 : ℝ) else 0)) *
          (if θ 1 ≤ m then (1 : ℝ) else 0) * max (θ 1 - θ 0) 0 ∂prior L₀ L₁) -
        ∫ θ, (if m < θ 0 then (1 : ℝ) else 0) *
          (L₁.lowerSel b (θ 1) * (if m < θ 1 then (1 : ℝ) else 0)) * max (θ 1 - θ 0) 0
          ∂prior L₀ L₁ := by
  sorry

/-- The expectation of the unselected part of partner `0`'s law on `{s ≤ z}`, for `z ≤ m`.

Proof sketch.  For `z ≤ m` the factor `if s ≤ m then 1 else 0` is `1` wherever
`if s ≤ z then 1 else 0` is, so the integrand is
`(if s ≤ z then 1 else 0) - L₀.lowerSel a s * (if s ≤ z then 1 else 0)`; `integral_sub`,
`ValueLaw.integral_ite_le` and `IsMedian.integral_lowerSel_mul_ite_le`; `split_ifs`, `ring`. -/
theorem integral_one_sub_lowerSel_mul_ite (h₀ : L₀.IsMedian a) {z : ℝ} (hz : z ≤ m) :
    ∫ s, ((1 - L₀.lowerSel a s) * (if s ≤ m then (1 : ℝ) else 0)) *
        (if s ≤ z then (1 : ℝ) else 0) ∂L₀.law =
      if z < a then 0 else L₀.cdf z - 1 / 2 := by
  sorry

/-- The expected loss in the lower region `{θ 0 < θ 1 ≤ m}` is
`∫ z in a..m, (F z - 1/2) * (H m - H z)`.

Proof sketch.  `integral_mul_mul_max` on `[c, d] = [min L₀.lo L₁.lo, max L₀.hi L₁.hi]`
(`law_Icc_min_max_left`, `law_Icc_min_max_right`; weights bounded by `1`).  For `z ≤ m` the
first inner integral is `integral_one_sub_lowerSel_mul_ite`; the second is
`if z < m then H m - H z else 0` (`ValueLaw.integral_ite_lt_mul_ite_le`, `mul_comm`), and it
vanishes for `m ≤ z`.  So the integrand in `z` is `(F z - 1/2) * (H m - H z)` on `Ioo a m` and
`0` on `Ioo c a` and on `Ioo m d`; since `c ≤ a ≤ m ≤ d` (`IsMedian.mem_Icc`),
`intervalIntegral_eq_of_eq_on_Ioo` gives the claim (three pointwise goals, no integrability
needed). -/
theorem integral_lossLow (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a ≤ m) (hmb : m ≤ b) :
    ∫ θ, ((1 - L₀.lowerSel a (θ 0)) * (if θ 0 ≤ m then (1 : ℝ) else 0)) *
        (if θ 1 ≤ m then (1 : ℝ) else 0) * max (θ 1 - θ 0) 0 ∂prior L₀ L₁ =
      ∫ z in a..m, (L₀.cdf z - 1 / 2) * (L₁.cdf m - L₁.cdf z) := by
  sorry

/-- The expectation of the selected part of partner `1`'s law on `{z < t}`, for `m ≤ z`.

Proof sketch.  For `m ≤ z` the factor `if m < t then 1 else 0` is `1` wherever
`if z < t then 1 else 0` is, and `(if z < t then 1 else 0) = 1 - (if t ≤ z then 1 else 0)`, so
the integral is `1/2 - (if z < b then H z else 1/2)` by `IsMedian.integral_lowerSel` and
`IsMedian.integral_lowerSel_mul_ite_le`. -/
theorem integral_lowerSel_mul_ite_lt_mul_ite (h₁ : L₁.IsMedian b) {z : ℝ} (hz : m ≤ z) :
    ∫ t, (L₁.lowerSel b t * (if m < t then (1 : ℝ) else 0)) *
        (if z < t then (1 : ℝ) else 0) ∂L₁.law =
      if z < b then 1 / 2 - L₁.cdf z else 0 := by
  sorry

/-- The expected loss in the upper region `{m < θ 0 < θ 1}` is
`∫ z in m..b, (F z - F m) * (1/2 - H z)`.

Proof sketch.  As `integral_lossLow`.  The first inner integral is
`if m < z then F z - F m else 0` (`ValueLaw.integral_ite_lt_mul_ite_le`); for `m ≤ z` the second
is `integral_lowerSel_mul_ite_lt_mul_ite`.  The integrand in `z` is
`(F z - F m) * (1/2 - H z)` on `Ioo m b` and `0` on `Ioo c m` and on `Ioo b d`; conclude with
`intervalIntegral_eq_of_eq_on_Ioo` (`c ≤ m ≤ b ≤ d`). -/
theorem integral_lossHigh (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a ≤ m)
    (hmb : m ≤ b) :
    ∫ θ, (if m < θ 0 then (1 : ℝ) else 0) *
        (L₁.lowerSel b (θ 1) * (if m < θ 1 then (1 : ℝ) else 0)) * max (θ 1 - θ 0) 0
        ∂prior L₀ L₁ =
      ∫ z in m..b, (L₀.cdf z - L₀.cdf m) * (1 / 2 - L₁.cdf z) := by
  sorry

/-- **Headline.**  For medians `a` of `L₀` and `b` of `L₁` and a cut `a ≤ m ≤ b`, the gains of
the median-split rule at equal shares are `firstBest (1/2) L₀ L₁ - (J - K m) / 4`.

Proof sketch.  `gains_splitRule_eq_sub`, `integral_lossLow`, `integral_lossHigh`.  Pointwise
`(F z - 1/2) * (H m - H z) = (X z * Y z - splitY L₁ m * X z) / 4` and
`(F z - F m) * (1/2 - H z) = (X z * Y z - splitX L₀ m * Y z) / 4` (`ring`); integrate with
`intervalIntegral.integral_sub`, `intervalIntegral.integral_const_mul`,
`intervalIntegral.integral_div` (the integrands are measurable and bounded, hence interval
integrable by `intervalIntegrable_of_abs_le`) and join `∫ a..m` and `∫ m..b` of `X * Y` with
`intervalIntegral.integral_add_adjacent_intervals`. -/
theorem gains_splitRule (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (ham : a ≤ m) (hmb : m ≤ b) :
    gains (1 / 2) L₀ L₁ (splitRule L₀ L₁ a b m) =
      firstBest (1 / 2) L₀ L₁ - (splitJ L₀ L₁ a b - splitK L₀ L₁ a b m) / 4 := by
  sorry

/-- Sanity check: `X` and `Y` at a point where both distribution functions equal `1/2`. -/
example {z : ℝ} (hF : L₀.cdf z = 1 / 2) (hH : L₁.cdf z = 1 / 2) :
    splitX L₀ z = 0 ∧ splitY L₁ z = 0 := by
  constructor <;> simp [splitX, splitY, hF, hH]

end LawTwoPartner

end Auctions
