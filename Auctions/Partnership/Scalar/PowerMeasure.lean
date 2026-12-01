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
  rcases eq_zero_or_eq_one_or_mem_Ioo hx with rfl | rfl | h
  · rw [powerMeasure_zero, measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton 1)]
    simp [Real.zero_rpow hk.ne']
  · simp
  · rw [powerMeasure_of_mem_Ioo h, buyerMeasure_real_eq h.1 h.2 hk (measurableSet_singleton 1)]
    have he : Ioo x 1 ∩ {1} = (∅ : Set ℝ) := by
      ext t
      simp only [mem_inter_iff, mem_Ioo, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, h1⟩, rfl⟩
      exact lt_irrefl _ h1
    rw [he, Measure.restrict_empty, integral_zero_measure, indicator_of_mem rfl]
    ring

/-- The mean of `V_x` is `buyerMean x k = (x ^ k - k * x) / (1 - k)`, for every `x ∈ [0, 1]`.

Proof sketch.  `eq_zero_or_eq_one_or_mem_Ioo`.  At `x = 0`: `integral_dirac`, and
`buyerMean 0 k = 0` by `Real.zero_rpow hk.1.ne'`.  At `x = 1`: `integral_dirac`, and
`buyerMean 1 k = (1 - k) / (1 - k) = 1` by `Real.one_rpow` and `div_self` (`1 - k ≠ 0`).  For
`0 < x < 1`: `mean_buyerLaw hx hx1 hk hk1`, whose left side is `∫ u, u ∂buyerMeasure x k` by
`rfl` (`ValueLaw.mean`). -/
theorem integral_id_powerMeasure (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    ∫ v, v ∂powerMeasure x k = buyerMean x k := by
  rcases eq_zero_or_eq_one_or_mem_Ioo hx with rfl | rfl | h
  · simp [buyerMean, Real.zero_rpow hk.1.ne']
  · have h1k : (1 : ℝ) - k ≠ 0 := by linarith [hk.2]
    simp only [powerMeasure_one, integral_dirac, buyerMean, Real.one_rpow, mul_one]
    exact (div_self h1k).symm
  · rw [powerMeasure_of_mem_Ioo h]
    exact mean_buyerLaw h.1 h.2 hk.1 hk.2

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
  have ha0 : 0 < a := hx.trans_le ha
  have hcongr :
      EqOn (fun t => t * density x k t) (fun t => k * x ^ k * t ^ (-k)) (Ioo a b) := by
    intro t ht
    have ht0 : 0 < t := ha0.trans ht.1
    simp only [density]
    have h := Real.rpow_add ht0 1 (-k - 1)
    rw [Real.rpow_one, show (1 : ℝ) + (-k - 1) = -k by ring] at h
    rw [h]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), show -k + 1 = 1 - k by ring]
  ring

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
  have hτ0 : 0 < τ := hx.trans_le hxτ
  have hc : ContinuousOn (density x k) (Icc x τ) := by
    unfold density
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht =>
      Or.inl (ne_of_gt (lt_of_lt_of_le hx ht.1)))
  have hi1 : IntegrableOn (density x k) (Ioo x τ) :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi2 : IntegrableOn (fun t => t * density x k t) (Ioo x τ) :=
    (continuousOn_id.mul hc).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsplit : (fun t => (τ - t) * density x k t) =
      fun t => τ * density x k t - t * density x k t := by
    funext t; ring
  rw [hsplit, integral_sub (hi1.const_mul τ) hi2, integral_const_mul,
    integral_density_Ioo hx hk le_rfl hxτ, integral_mul_density_Ioo hx hk1 le_rfl hxτ,
    div_self hx.ne', Real.one_rpow]
  have h1 : τ * (x / τ) ^ k = x ^ k * τ ^ (1 - k) := by
    rw [Real.div_rpow hx.le hτ0.le, Real.rpow_sub hτ0, Real.rpow_one]
    have : 0 < τ ^ k := Real.rpow_pos_of_pos hτ0 k
    field_simp
  have h2 : x ^ k * x ^ (1 - k) = x := by
    rw [← Real.rpow_add hx, show k + (1 - k) = 1 by ring, Real.rpow_one]
  have h1k : (1 : ℝ) - k ≠ 0 := by linarith
  field_simp
  linear_combination -(1 - k) * h1 + k * h2

/-- A measurable function that is bounded on `[0, 1]` is integrable for `buyerMeasure x k`,
`0 < x < 1` (`integrable_buyerMeasure` asks for a bound on the whole line). -/
theorem integrable_buyerMeasure_of_forall_mem_Icc (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k)
    {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ v ∈ Icc (0 : ℝ) 1, |g v| ≤ C) :
    Integrable g (buyerMeasure x k) := by
  rw [← powerMeasure_of_mem_Ioo (k := k) ⟨hx, hx1⟩]
  exact integrable_powerMeasure ⟨hx.le, hx1.le⟩ hk hg hC

/-- For `τ ≤ 1` the density integral of `(τ - t)⁺` over `(x, 1)` is the one of `τ - t` over
`(x, τ)`: the positive part vanishes on `[τ, 1)`. -/
theorem setIntegral_posPart_mul_density (x k : ℝ) {τ : ℝ} (hτ1 : τ ≤ 1) :
    ∫ t in Ioo x 1, max (τ - t) 0 * density x k t =
      ∫ t in Ioo x τ, (τ - t) * density x k t := by
  have h : (fun t => max (τ - t) 0 * density x k t) =
      (Iio τ).indicator fun t => (τ - t) * density x k t := by
    funext t
    by_cases ht : t < τ
    · rw [indicator_of_mem (mem_Iio.2 ht), max_eq_left (by linarith)]
    · rw [indicator_of_notMem (by simpa using ht), max_eq_right (by linarith [not_lt.1 ht]),
        zero_mul]
  have hs : Ioo x 1 ∩ Iio τ = Ioo x τ := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Iio]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans_le hτ1⟩, h2⟩
  rw [h, setIntegral_indicator measurableSet_Iio, hs]

/-- For `0 < x < 1` and `x ≤ τ ≤ 1`:
`E[(τ - V_x)⁺] = τ - x - (x ^ k * τ ^ (1 - k) - x) / (1 - k)`.

By `integral_buyerMeasure` the expectation is the density integral over `(x, 1)` plus the atom
term `x ^ k * (τ - 1)⁺ = 0`; then `setIntegral_posPart_mul_density` and
`integral_sub_mul_density`. -/
theorem integral_posPart_sub_buyerMeasure (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) (hk1 : k < 1)
    {τ : ℝ} (hxτ : x ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ v, max (τ - v) 0 ∂buyerMeasure x k =
      τ - x - (x ^ k * τ ^ (1 - k) - x) / (1 - k) := by
  have hint : Integrable (fun v : ℝ => max (τ - v) 0) (buyerMeasure x k) := by
    refine integrable_buyerMeasure_of_forall_mem_Icc hx hx1 hk (C := 1) (by fun_prop)
      fun v hv => ?_
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hv.1]) zero_le_one
  rw [integral_buyerMeasure hx hk hint, setIntegral_posPart_mul_density x k hτ1,
    integral_sub_mul_density hx hk hk1 hxτ, max_eq_right (by linarith), mul_zero, add_zero]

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
