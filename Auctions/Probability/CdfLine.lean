/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.CdfTail
import Auctions.Probability.LawIntegral

/-!
# The distribution function on the whole line

The distribution function `F.cdf` of a `ValueDistribution` is defined at every real number: it is
`0` below `F.lo` and `1` above `F.hi`.  This file records that it is continuous on the line, that
it is the expectation of the indicator of a half-line, and that the distribution functions of two
value distributions add up to `1` at some point.

## Main statements

* `ValueDistribution.continuous_cdf`: `F.cdf` is continuous.
* `ValueDistribution.integral_ite_le`: `E[1{v ≤ m}] = F.cdf m`.
* `ValueDistribution.integral_ite_ge`: `E[1{m ≤ v}] = 1 - F.cdf m`.
* `ValueDistribution.integrable_ite_le`, `ValueDistribution.integrable_ite_ge`: the two
  indicators are integrable.
* `ValueDistribution.exists_cdf_add_cdf_eq_one`: for two value distributions `F`, `G` there is a
  point `m` with `F.cdf m + G.cdf m = 1`.
-/

open MeasureTheory Set

namespace Auctions

namespace ValueDistribution

variable (F G : ValueDistribution)

/-- The distribution function of a `ValueDistribution` is continuous on the whole line.

Proof sketch.  `F.cdf u = F.cdf (max F.lo (min u F.hi))` for every `u`: by cases `u ≤ F.lo`
(`cdf_of_le_lo`, `cdf_lo`), `F.hi ≤ u` (`cdf_of_hi_le`, `cdf_hi`), and `u` in between
(`max_eq_right`, `min_eq_left`).  The clamp `u ↦ max F.lo (min u F.hi)` is continuous
(`continuous_const.max (continuous_id.min continuous_const)`) with values in `Icc F.lo F.hi`
(`le_max_left`, `max_le F.lo_le_hi (min_le_right _ _)`), so `F.continuousOn_cdf.comp_continuous`
gives continuity of the composition. -/
theorem continuous_cdf : Continuous F.cdf := by
  have hclamp : ∀ u, F.cdf u = F.cdf (max F.lo (min u F.hi)) := by
    intro u
    rcases le_total u F.lo with h | h
    · rw [F.cdf_of_le_lo h, max_eq_left ((min_le_left _ _).trans h), F.cdf_lo]
    rcases le_total F.hi u with h' | h'
    · rw [F.cdf_of_hi_le h', min_eq_right h', max_eq_right F.lo_le_hi, F.cdf_hi]
    · rw [min_eq_left h', max_eq_right h]
  have hc : Continuous fun u => max F.lo (min u F.hi) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hmem : ∀ u, max F.lo (min u F.hi) ∈ Icc F.lo F.hi :=
    fun u => ⟨le_max_left _ _, max_le F.lo_le_hi (min_le_right _ _)⟩
  have := F.continuousOn_cdf.comp_continuous hc hmem
  simpa [Function.comp_def, ← hclamp] using this

/-- The probability that the valuation is at most `m`, as the integral of an indicator.

Proof sketch.  The integrand is `Set.indicator (Iic m) 1` (`Set.indicator_apply`, `mem_Iic`), so
`MeasureTheory.integral_indicator_one measurableSet_Iic` gives `F.law.real (Iic m)`, which is
`F.cdf m` by definition. -/
theorem integral_ite_le (m : ℝ) :
    ∫ v, (if v ≤ m then (1 : ℝ) else 0) ∂F.law = F.cdf m := by
  have : (fun v => if v ≤ m then (1 : ℝ) else 0) = (Iic m).indicator 1 := by
    funext v; simp [Set.indicator_apply]
  rw [this, integral_indicator_one measurableSet_Iic]
  rfl

/-- The probability that the valuation is at least `m`, as the integral of an indicator.

Proof sketch.  The integrand is `Set.indicator (Ici m) 1`, so
`MeasureTheory.integral_indicator_one measurableSet_Ici` gives `F.law.real (Ici m)`, which is
`1 - F.cdf m` by `law_real_Ici` (the law has no atoms). -/
theorem integral_ite_ge (m : ℝ) :
    ∫ v, (if m ≤ v then (1 : ℝ) else 0) ∂F.law = 1 - F.cdf m := by
  have : (fun v => if m ≤ v then (1 : ℝ) else 0) = (Ici m).indicator 1 := by
    funext v; simp [Set.indicator_apply]
  rw [this, integral_indicator_one measurableSet_Ici, law_real_Ici]

/-- The indicator of the event that the valuation is at most `m` is integrable. -/
theorem integrable_ite_le (m : ℝ) : Integrable (fun v => if v ≤ m then (1 : ℝ) else 0) F.law :=
  Integrable.of_bound
    (Measurable.ite measurableSet_Iic measurable_const measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun v => by split_ifs <;> simp)

/-- The indicator of the event that the valuation is at least `m` is integrable. -/
theorem integrable_ite_ge (m : ℝ) : Integrable (fun v => if m ≤ v then (1 : ℝ) else 0) F.law :=
  Integrable.of_bound
    (Measurable.ite measurableSet_Ici measurable_const measurable_const).aestronglyMeasurable 1
    (ae_of_all _ fun v => by split_ifs <;> simp)

/-- The distribution functions of two value distributions add up to `1` at some point.

Proof sketch.  Let `a = min F.lo G.lo` and `b = max F.hi G.hi`, so `a ≤ b`
(`min_le_left`, `F.lo_le_hi`, `le_max_left`).  The sum `f u = F.cdf u + G.cdf u` is
continuous (`continuous_cdf`, `Continuous.add`), `f a = 0` (`cdf_of_le_lo` with `min_le_left`,
`min_le_right`) and `f b = 2` (`cdf_of_hi_le` with `le_max_left`, `le_max_right`).
`intermediate_value_Icc` applied to `f.continuousOn` gives a point of `[a, b]` with value
`1 ∈ [0, 2]`. -/
theorem exists_cdf_add_cdf_eq_one : ∃ m : ℝ, F.cdf m + G.cdf m = 1 := by
  set a := min F.lo G.lo
  set b := max F.hi G.hi
  have hab : a ≤ b := (min_le_left _ _).trans (F.lo_le_hi.trans (le_max_left _ _))
  have hf : Continuous fun u => F.cdf u + G.cdf u := F.continuous_cdf.add G.continuous_cdf
  have ha : F.cdf a + G.cdf a = 0 := by
    rw [F.cdf_of_le_lo (min_le_left _ _), G.cdf_of_le_lo (min_le_right _ _), add_zero]
  have hb : F.cdf b + G.cdf b = 2 := by
    rw [F.cdf_of_hi_le (le_max_left _ _), G.cdf_of_hi_le (le_max_right _ _)]; norm_num
  have h1 : (1 : ℝ) ∈ Icc (F.cdf a + G.cdf a) (F.cdf b + G.cdf b) := by
    rw [ha, hb]; constructor <;> norm_num
  obtain ⟨m, -, hm⟩ := intermediate_value_Icc hab hf.continuousOn h1
  exact ⟨m, hm⟩

/-- Sanity check: for the uniform distribution on `[0, 1]` twice, the point is the median. -/
example : (uniform 0 1 one_pos).cdf (1 / 2) + (uniform 0 1 one_pos).cdf (1 / 2) = 1 := by
  rw [cdf_uniform one_pos ⟨by norm_num, by norm_num⟩]
  norm_num

end ValueDistribution

end Auctions
