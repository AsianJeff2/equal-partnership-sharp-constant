/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Cdf
import Auctions.Partnership.Extremal.Moments

/-!
# The power laws on `[0, 1]`, including the two point masses

For `0 < k` and `x ∈ [0, 1]`, `Extremal.powerMeasure x k` is the law of `V_x`: the point mass at
`0` for `x = 0`, the point mass at `1` for `x = 1`, and `Extremal.buyerMeasure x k` (survival
function `(x / t) ^ k` on `[x, 1)`, an atom of mass `x ^ k` at `1`) for `0 < x < 1`.

## Main statements

* `Extremal.isProbabilityMeasure_powerMeasure`, `Extremal.powerMeasure_Icc`,
  `Extremal.ae_mem_Icc_powerMeasure`: a probability measure carried by `[x, 1]`.
* `Extremal.powerMeasure_real_singleton_one`: the mass at `1` is `x ^ k`.
* `Extremal.integral_id_powerMeasure`: the mean is `buyerMean x k = (x ^ k - k * x) / (1 - k)`.
* `Extremal.integral_posPart_sub_buyerMeasure`: for `0 < x < 1` and `x ≤ τ ≤ 1`,
  `E[(τ - V_x)⁺] = τ - x - (x ^ k * τ ^ (1 - k) - x) / (1 - k)`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

/-- The law of `V_x` for `x ∈ [0, 1]`: the point mass at `0` for `x = 0`, the point mass at `1`
for `x = 1`, and otherwise `buyerMeasure x k`. -/
noncomputable def powerMeasure (x k : ℝ) : Measure ℝ :=
  if x = 0 then Measure.dirac 0 else if x = 1 then Measure.dirac 1 else buyerMeasure x k

variable {x k : ℝ}

@[simp] theorem powerMeasure_zero (k : ℝ) : powerMeasure 0 k = Measure.dirac 0 := by
  simp [powerMeasure]

@[simp] theorem powerMeasure_one (k : ℝ) : powerMeasure 1 k = Measure.dirac 1 := by
  simp [powerMeasure]

theorem powerMeasure_of_mem_Ioo (hx : x ∈ Ioo (0 : ℝ) 1) :
    powerMeasure x k = buyerMeasure x k := by
  simp [powerMeasure, hx.1.ne', hx.2.ne]

/-- A point of `[0, 1]` is `0`, `1`, or interior: the case split used for `powerMeasure`. -/
theorem eq_zero_or_eq_one_or_mem_Ioo (hx : x ∈ Icc (0 : ℝ) 1) :
    x = 0 ∨ x = 1 ∨ x ∈ Ioo (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · exact Or.inl h.symm
  · rcases eq_or_lt_of_le hx.2 with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)

/-- For `x ∈ [0, 1]` and `0 < k` the law of `V_x` is a probability measure. -/
theorem isProbabilityMeasure_powerMeasure (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    IsProbabilityMeasure (powerMeasure x k) := by
  rcases eq_zero_or_eq_one_or_mem_Ioo hx with rfl | rfl | h
  · rw [powerMeasure_zero]; infer_instance
  · rw [powerMeasure_one]; infer_instance
  · rw [powerMeasure_of_mem_Ioo h]; exact isProbabilityMeasure_buyerMeasure h.1 h.2 hk

/-- The law of `V_x` gives mass one to `[x, 1]`. -/
theorem powerMeasure_Icc (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    powerMeasure x k (Icc x 1) = 1 := by
  rcases eq_zero_or_eq_one_or_mem_Ioo hx with rfl | rfl | h
  · rw [powerMeasure_zero]; exact Measure.dirac_apply_of_mem (by simp)
  · rw [powerMeasure_one]; exact Measure.dirac_apply_of_mem (by simp)
  · rw [powerMeasure_of_mem_Ioo h]; exact buyerMeasure_Icc h.1 h.2 hk

/-- Almost surely `V_x ∈ [x, 1]`. -/
theorem ae_mem_Icc_powerMeasure (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    ∀ᵐ v ∂powerMeasure x k, v ∈ Icc x 1 := by
  have := isProbabilityMeasure_powerMeasure hx hk
  exact mem_ae_iff.2 ((prob_compl_eq_zero_iff measurableSet_Icc).2 (powerMeasure_Icc hx hk))

/-- Almost surely `V_x ∈ [0, 1]`. -/
theorem ae_mem_unitInterval_powerMeasure (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    ∀ᵐ v ∂powerMeasure x k, v ∈ Icc (0 : ℝ) 1 :=
  (ae_mem_Icc_powerMeasure hx hk).mono fun _ hv => ⟨hx.1.trans hv.1, hv.2⟩

/-- A measurable function that is bounded on `[0, 1]` is integrable for the law of `V_x`. -/
theorem integrable_powerMeasure (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) {g : ℝ → ℝ}
    (hg : Measurable g) {C : ℝ} (hC : ∀ v ∈ Icc (0 : ℝ) 1, |g v| ≤ C) :
    Integrable g (powerMeasure x k) := by
  have := isProbabilityMeasure_powerMeasure hx hk
  exact Integrable.of_bound hg.aestronglyMeasurable C
    ((ae_mem_unitInterval_powerMeasure hx hk).mono fun v hv => by
      rw [Real.norm_eq_abs]
      exact hC v hv)

/-- The mass of the law of `V_x` at `1` is `x ^ k`, for every `x ∈ [0, 1]` (at `x = 0` both
sides are `0`, as `0 < k`).

Proof sketch.  `eq_zero_or_eq_one_or_mem_Ioo`.  At `x = 0`: `measureReal_def`,
`Measure.dirac_apply' _ (measurableSet_singleton 1)` with `(0 : ℝ) ∉ {1}`, and
`Real.zero_rpow hk.ne'`.  At `x = 1`: `Measure.dirac_apply_of_mem` and `Real.one_rpow`.  For
`0 < x < 1`: `buyerMeasure_real_eq hx hx1 hk (measurableSet_singleton 1)`; the set
`Ioo x 1 ∩ {1}` is empty (`Measure.restrict_empty`, `integral_zero_measure`) and
`Set.indicator_of_mem rfl`. -/
theorem powerMeasure_real_singleton_one (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    (powerMeasure x k).real {1} = x ^ k := by
  sorry

/-- The mean of `V_x` is `buyerMean x k = (x ^ k - k * x) / (1 - k)`, for every `x ∈ [0, 1]`.

Proof sketch.  `eq_zero_or_eq_one_or_mem_Ioo`.  At `x = 0`: `integral_dirac`, and
`buyerMean 0 k = 0` by `Real.zero_rpow hk.1.ne'`.  At `x = 1`: `integral_dirac`, and
`buyerMean 1 k = (1 - k) / (1 - k) = 1` by `Real.one_rpow` and `div_self` (`1 - k ≠ 0`).  For
`0 < x < 1`: `mean_buyerLaw hx hx1 hk hk1`, whose left side is `∫ u, u ∂buyerMeasure x k` by
`rfl` (`ValueLaw.mean`). -/
theorem integral_id_powerMeasure (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    ∫ v, v ∂powerMeasure x k = buyerMean x k := by
  sorry

/-- `∫ t in Ioo a b, t * density x k t = k * x ^ k * (b ^ (1 - k) - a ^ (1 - k)) / (1 - k)` for
`0 < x ≤ a ≤ b` and `k < 1`.

Proof sketch.  As `integral_mul_density`: on `Ioo a b`, `t * density x k t = k * x ^ k * t ^ (-k)`
(`Real.rpow_add` for `t > 0`, `setIntegral_congr_fun measurableSet_Ioo`); then
`integral_Ioc_eq_integral_Ioo`, `intervalIntegral.integral_of_le hab`,
`intervalIntegral.integral_const_mul` and `integral_rpow (Or.inl _)` (exponent `-k > -1`);
`-k + 1 = 1 - k`, `ring`. -/
theorem integral_mul_density_Ioo (hx : 0 < x) (hk1 : k < 1) {a b : ℝ} (ha : x ≤ a)
    (hab : a ≤ b) :
    ∫ t in Ioo a b, t * density x k t = k * x ^ k * (b ^ (1 - k) - a ^ (1 - k)) / (1 - k) := by
  sorry

/-- `∫ t in Ioo x τ, (τ - t) * density x k t = τ - x - (x ^ k * τ ^ (1 - k) - x) / (1 - k)` for
`0 < x ≤ τ` and `0 < k < 1`.

Proof sketch.  `(τ - t) * density x k t = τ * density x k t - t * density x k t`; both terms are
integrable on `Ioo x τ` (continuous on `Icc x τ`, as in `integrableOn_density`), so
`integral_sub`, `integral_const_mul`.  `integral_density_Ioo hx hk le_rfl hxτ` gives
`(x / x) ^ k - (x / τ) ^ k` with `div_self`, `Real.one_rpow`, and
`τ * (x / τ) ^ k = x ^ k * τ ^ (1 - k)` (`Real.div_rpow`, `Real.rpow_sub`, `Real.rpow_one`);
`integral_mul_density_Ioo hx hk1 le_rfl hxτ` with `x ^ k * x ^ (1 - k) = x`
(`Real.rpow_add hx`).  Finish with `field_simp`, `ring`. -/
theorem integral_sub_mul_density (hx : 0 < x) (hk : 0 < k) (hk1 : k < 1) {τ : ℝ}
    (hxτ : x ≤ τ) :
    ∫ t in Ioo x τ, (τ - t) * density x k t =
      τ - x - (x ^ k * τ ^ (1 - k) - x) / (1 - k) := by
  sorry

/-- For `0 < x < 1` and `x ≤ τ ≤ 1`:
`E[(τ - V_x)⁺] = τ - x - (x ^ k * τ ^ (1 - k) - x) / (1 - k)`.

Proof sketch.  `integral_buyerMeasure hx hk` (the integrand is measurable and bounded by
`|τ| + 1` on the support; `integrable_buyerMeasure` after replacing it by a bounded function, or
`Integrable.of_bound` with `(buyerLaw hx hx1 hk).ae_mem_Icc`).  The atom term is
`x ^ k * max (τ - 1) 0 = 0`.  In the set integral over `Ioo x 1` the integrand vanishes on
`Ico τ 1` and equals `(τ - t) * density x k t` on `Ioo x τ`: write it as the indicator of
`Ioo x τ` (`setIntegral_congr_fun`, `integral_indicator`, `Measure.restrict_restrict`,
`Ioo x 1 ∩ Ioo x τ = Ioo x τ`), then `integral_sub_mul_density`. -/
theorem integral_posPart_sub_buyerMeasure (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) (hk1 : k < 1)
    {τ : ℝ} (hxτ : x ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ v, max (τ - v) 0 ∂buyerMeasure x k =
      τ - x - (x ^ k * τ ^ (1 - k) - x) / (1 - k) := by
  sorry

/-- Sanity check: integrals against the two point masses. -/
example (k : ℝ) (g : ℝ → ℝ) :
    ∫ v, g v ∂powerMeasure 0 k = g 0 ∧ ∫ v, g v ∂powerMeasure 1 k = g 1 := by
  simp

/-- Sanity check: at `τ = x` the closed form of `E[(τ - V_x)⁺]` is `0`. -/
example (hx : 0 < x) :
    x - x - (x ^ k * x ^ (1 - k) - x) / (1 - k) = 0 := by
  rw [← Real.rpow_add hx, show k + (1 - k) = 1 by ring, Real.rpow_one]
  simp

end Extremal

end Auctions
