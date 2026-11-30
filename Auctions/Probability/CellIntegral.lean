/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.CdfTail
import Auctions.Probability.VirtualMoments

/-!
# Integrals of the virtual types over a cell

For a value distribution `F` and a cell `(a, c]`:

* `ValueDistribution.law_real_Ioc`: the mass of the cell is `F.cdf c - F.cdf a`.
* `ValueDistribution.setIntegral_virtualCost_one`: for a cell inside `[F.lo, F.hi]` the integral
  of the virtual cost `u + F(u) / f(u)` over the cell telescopes to `c * F c - a * F a`, because
  `u * f u + F u` is the derivative of `u * F u`.
* `ValueDistribution.setIntegral_virtualValue_one`: likewise the virtual value integrates to
  `a * (1 - F a) - c * (1 - F c)`.
* `ValueDistribution.le_setIntegral_virtualValue_one`: for an arbitrary cell the last formula
  is a lower bound.  It is not an identity: a cell that reaches below `F.lo` contains no types
  below `F.lo`, so no information rent is paid there.
* Bounds for the integral of a monotone function, and of the identity, over a cell by its
  values at the end points.

These are the only facts about the distribution that the discretization of bilateral trade on
a grid uses.
-/

open MeasureTheory Set

namespace Auctions

namespace ValueDistribution

variable (F : ValueDistribution)

/-- The virtual cost is measurable in the type. -/
theorem measurable_virtualCost (α : ℝ) : Measurable (F.virtualCost α) :=
  (F.continuous_virtualCost.comp (Continuous.prodMk_right α)).measurable

/-- The virtual cost is integrable for the law.

Proof sketch. As `integrable_virtualValue`: the virtual cost is continuous
(`continuous_virtualCost` composed with `Continuous.prodMk_right α`), hence bounded on the
compact interval (`IsCompact.exists_bound_of_continuousOn isCompact_Icc`); conclude with
`MeasureTheory.Integrable.of_bound` along `F.ae_mem_Icc` and `measurable_virtualCost`. -/
theorem integrable_virtualCost (α : ℝ) : Integrable (F.virtualCost α) F.law := by
  have hcont := F.continuous_virtualCost.comp (Continuous.prodMk_right α)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc F.lo F.hi))
  refine Integrable.of_bound (F.measurable_virtualCost α).aestronglyMeasurable B ?_
  filter_upwards [F.ae_mem_Icc] with v hv
  exact hB v hv

/-- The law gives no mass to the values at or below `F.lo`.

Proof sketch. `F.cdf_lo` is `F.law.real (Iic F.lo) = 0` (unfold `cdf`); conclude with
`MeasureTheory.measureReal_eq_zero_iff` (the measure is finite). -/
theorem law_Iic_lo : F.law (Iic F.lo) = 0 := by
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 F.cdf_lo

/-- The law gives no mass to the values above `F.hi`.

Proof sketch. `F.ae_le_hi` unfolds (`MeasureTheory.ae_iff`) to `F.law {v | ¬v ≤ F.hi} = 0`, and
that set is `Ioi F.hi` (`Set.ext`, `not_le`). -/
theorem law_Ioi_hi : F.law (Ioi F.hi) = 0 := by
  have h := F.ae_le_hi
  rw [ae_iff] at h
  convert h using 2
  ext v
  simp

/-- The mass of a cell `(a, c]`.

Proof sketch. `Ioc a c = Iic c \ Iic a` (`Set.ext`, `simp [and_comm]`), so
`MeasureTheory.measureReal_sdiff (Iic_subset_Iic.2 hac) measurableSet_Iic` gives the difference
of `F.law.real (Iic c)` and `F.law.real (Iic a)`, which are `F.cdf c` and `F.cdf a` by
definition. -/
theorem law_real_Ioc {a c : ℝ} (hac : a ≤ c) : F.law.real (Ioc a c) = F.cdf c - F.cdf a := by
  have h : Ioc a c = Iic c \ Iic a := by
    ext u
    simp [and_comm]
  rw [h, measureReal_sdiff (Iic_subset_Iic.2 hac) measurableSet_Iic]
  rfl

/-- The mass of a cell `[a, c)`: the law has no atoms.

Proof sketch. `MeasureTheory.measureReal_congr MeasureTheory.Ico_ae_eq_Ioc` and
`law_real_Ioc`. -/
theorem law_real_Ico {a c : ℝ} (hac : a ≤ c) : F.law.real (Ico a c) = F.cdf c - F.cdf a := by
  rw [measureReal_congr Ico_ae_eq_Ioc, F.law_real_Ioc hac]

/-- An integral over a cell depends only on the part of the cell inside `[F.lo, F.hi]`.

Proof sketch. `MeasureTheory.setIntegral_congr_set`: the two sets agree almost everywhere for
`F.law`.  Indeed for `u ∈ Icc F.lo F.hi` (`F.ae_mem_Icc`) with `u ≠ F.lo` (almost every `u`,
since `F.law {F.lo} = 0` by `MeasureTheory.measure_singleton`),
`u ∈ Ioc a c ↔ u ∈ Ioc (max F.lo a) (min F.hi c)` by `max_lt_iff` and `le_min_iff`. -/
theorem setIntegral_law_Ioc_inter (h : ℝ → ℝ) (a c : ℝ) :
    ∫ u in Ioc a c, h u ∂F.law = ∫ u in Ioc (max F.lo a) (min F.hi c), h u ∂F.law := by
  refine setIntegral_congr_set (Filter.eventuallyEqSet_iff.2 ?_)
  have hne : ∀ᵐ u ∂F.law, u ∉ ({F.lo} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton F.lo)
  filter_upwards [F.ae_mem_Icc, hne] with u hu hne
  have hlo : F.lo < u := lt_of_le_of_ne hu.1 (Ne.symm hne)
  simp only [mem_Ioc, max_lt_iff, le_min_iff]
  constructor
  · exact fun h => ⟨⟨hlo, h.1⟩, hu.2, h.2⟩
  · exact fun h => ⟨h.1.2, h.2.2⟩

/-- An integral over a cell at or below `F.lo` vanishes.

Proof sketch. `F.law (Ioc a c) = 0` by `measure_mono_null (Ioc_subset_Iic_self.trans
(Iic_subset_Iic.2 hc)) F.law_Iic_lo`; then `MeasureTheory.setIntegral_measure_zero`. -/
theorem setIntegral_law_Ioc_of_le_lo (h : ℝ → ℝ) (a : ℝ) {c : ℝ} (hc : c ≤ F.lo) :
    ∫ u in Ioc a c, h u ∂F.law = 0 := by
  exact setIntegral_measure_zero _ (measure_mono_null
    (Ioc_subset_Iic_self.trans (Iic_subset_Iic.2 hc)) F.law_Iic_lo)

/-- An integral over a cell at or above `F.hi` vanishes.

Proof sketch. `Ioc a c ⊆ Ioi F.hi` (`Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)`), which is
null by `F.law_Ioi_hi`; then `MeasureTheory.setIntegral_measure_zero`. -/
theorem setIntegral_law_Ioc_of_hi_le (h : ℝ → ℝ) {a : ℝ} (c : ℝ) (ha : F.hi ≤ a) :
    ∫ u in Ioc a c, h u ∂F.law = 0 := by
  exact setIntegral_measure_zero _ (measure_mono_null
    (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha)) F.law_Ioi_hi)

/-- The function `u * F u` has derivative `u * f u + F u`: its integral over a cell inside the
interval telescopes. -/
theorem integral_mul_pdf_add_cdf {a c : ℝ} (ha : F.lo ≤ a) (hac : a ≤ c) (hc : c ≤ F.hi) :
    ∫ u in a..c, (u * F.pdf u + F.cdf u) = c * F.cdf c - a * F.cdf a := by
  have hsub : Icc a c ⊆ Icc F.lo F.hi := Icc_subset_Icc ha hc
  have hcont : ContinuousOn (fun u => u * F.cdf u) (Icc a c) :=
    (continuousOn_id.mul F.continuousOn_cdf).mono hsub
  have hderiv : ∀ u ∈ Ioo a c, HasDerivAt (fun u => u * F.cdf u) (u * F.pdf u + F.cdf u) u := by
    intro u hu
    have h1 := (hasDerivAt_id' u).mul
      (F.hasDerivAt_cdf ⟨lt_of_le_of_lt ha hu.1, lt_of_lt_of_le hu.2 hc⟩)
    have h2 : u * F.pdf u + F.cdf u = 1 * F.cdf u + u * F.pdf u := by ring
    rw [h2]
    exact h1
  have hint : IntervalIntegrable (fun u => u * F.pdf u + F.cdf u) volume a c := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hac]
    exact ((continuousOn_id.mul F.continuousOn_pdf).add F.continuousOn_cdf).mono hsub
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hac hcont hderiv hint

/-- An integral over a cell inside the interval, in terms of the density. -/
theorem setIntegral_law_Ioc (h : ℝ → ℝ) {a c : ℝ} (ha : F.lo ≤ a) (hac : a ≤ c) (hc : c ≤ F.hi) :
    ∫ u in Ioc a c, h u ∂F.law = ∫ u in a..c, h u * F.pdf u := by
  have hind : (fun u => (Ioc a c).indicator h u * F.pdf u)
      = (Ioc a c).indicator (fun u => h u * F.pdf u) := by
    funext u
    by_cases hu : u ∈ Ioc a c <;> simp [hu]
  rw [← integral_indicator measurableSet_Ioc, F.integral_law,
    intervalIntegral.integral_of_le F.lo_le_hi, intervalIntegral.integral_of_le hac, hind,
    setIntegral_indicator measurableSet_Ioc, Ioc_inter_Ioc, sup_of_le_right ha,
    inf_of_le_right hc]

/-- **The cell integral of the virtual cost.**  Over a cell inside `[F.lo, F.hi]` the virtual
cost at `α = 1` integrates to `c * F c - a * F a`. -/
theorem setIntegral_virtualCost_one {a c : ℝ} (ha : F.lo ≤ a) (hac : a ≤ c) (hc : c ≤ F.hi) :
    ∫ u in Ioc a c, F.virtualCost 1 u ∂F.law = c * F.cdf c - a * F.cdf a := by
  rw [F.setIntegral_law_Ioc _ ha hac hc, ← F.integral_mul_pdf_add_cdf ha hac hc]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le hac] at hu
  have hu' : u ∈ Icc F.lo F.hi := Icc_subset_Icc ha hc hu
  simp only [virtualCost_def, lowerHazard_of_mem hu', one_mul, add_mul,
    div_mul_cancel₀ _ (F.pdf_pos u hu').ne']

/-- **The cell integral of the virtual value.**  Over a cell inside `[F.lo, F.hi]` the virtual
value at `α = 1` integrates to `a * (1 - F a) - c * (1 - F c)`.

Proof sketch. As `setIntegral_virtualCost_one`: by `setIntegral_law_Ioc` the left side is
`∫ u in a..c, F.virtualValue 1 u * F.pdf u`, and on `[a, c]` the integrand equals
`(u * F.pdf u + F.cdf u) - 1` (`virtualValue_def`, `upperHazard_of_mem`, `sub_mul`,
`div_mul_cancel₀` with `F.pdf_pos`).  Split with `intervalIntegral.integral_sub` (integrable:
continuous on `[a, c]`, as in `integral_mul_pdf_add_cdf`), use `integral_mul_pdf_add_cdf` and
`intervalIntegral.integral_const` (`∫ u in a..c, 1 = c - a`), and finish with `ring`. -/
theorem setIntegral_virtualValue_one {a c : ℝ} (ha : F.lo ≤ a) (hac : a ≤ c) (hc : c ≤ F.hi) :
    ∫ u in Ioc a c, F.virtualValue 1 u ∂F.law = a * (1 - F.cdf a) - c * (1 - F.cdf c) := by
  have hsub : Icc a c ⊆ Icc F.lo F.hi := Icc_subset_Icc ha hc
  have heq : ∫ u in a..c, F.virtualValue 1 u * F.pdf u
      = ∫ u in a..c, ((u * F.pdf u + F.cdf u) - 1) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hac] at hu
    have hu' : u ∈ Icc F.lo F.hi := hsub hu
    simp only [virtualValue_def, upperHazard_of_mem hu', one_mul, sub_mul,
      div_mul_cancel₀ _ (F.pdf_pos u hu').ne']
    ring
  have hint : IntervalIntegrable (fun u => u * F.pdf u + F.cdf u) volume a c := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hac]
    exact ((continuousOn_id.mul F.continuousOn_pdf).add F.continuousOn_cdf).mono hsub
  rw [F.setIntegral_law_Ioc _ ha hac hc, heq, intervalIntegral.integral_sub hint
    intervalIntegrable_const, F.integral_mul_pdf_add_cdf ha hac hc,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Clipping at `F.lo` from below does not change the distribution function. -/
theorem cdf_max_lo (a : ℝ) : F.cdf (max F.lo a) = F.cdf a := by
  rcases le_total a F.lo with h | h
  · rw [max_eq_left h, F.cdf_lo, F.cdf_of_le_lo h]
  · rw [max_eq_right h]

/-- Clipping at `F.hi` from above does not change the distribution function. -/
theorem cdf_min_hi (c : ℝ) : F.cdf (min F.hi c) = F.cdf c := by
  rcases le_total F.hi c with h | h
  · rw [min_eq_left h, F.cdf_hi, F.cdf_of_hi_le h]
  · rw [min_eq_right h]

/-- Clipping the lower end of a cell at `F.lo` does not lower `a * (1 - F a)`. -/
theorem mul_one_sub_cdf_le_max_lo (a : ℝ) :
    a * (1 - F.cdf a) ≤ max F.lo a * (1 - F.cdf (max F.lo a)) := by
  rw [F.cdf_max_lo]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.2 (F.cdf_le_one a))

/-- Clipping the upper end of a cell at `F.hi` does not change `c * (1 - F c)`. -/
theorem min_hi_mul_one_sub_cdf (c : ℝ) :
    min F.hi c * (1 - F.cdf (min F.hi c)) = c * (1 - F.cdf c) := by
  rcases le_total F.hi c with h | h
  · rw [min_eq_left h, F.cdf_hi, F.cdf_of_hi_le h, sub_self, mul_zero, mul_zero]
  · rw [min_eq_right h]

/-- **A lower bound for the cell integral of the virtual value, for an arbitrary cell.**  A cell
at or below `F.lo` and a cell at or above `F.hi` carry no mass; any other cell is clipped to
`[F.lo, F.hi]`, where `setIntegral_virtualValue_one` applies.  Equality can fail only when the
cell reaches below `F.lo`. -/
theorem le_setIntegral_virtualValue_one {a c : ℝ} (hac : a ≤ c) :
    a * (1 - F.cdf a) - c * (1 - F.cdf c) ≤ ∫ u in Ioc a c, F.virtualValue 1 u ∂F.law := by
  rcases le_or_gt c F.lo with hc | hc
  · rw [F.setIntegral_law_Ioc_of_le_lo _ a hc, F.cdf_of_le_lo hc, F.cdf_of_le_lo (hac.trans hc)]
    linarith
  rcases le_or_gt F.hi a with ha | ha
  · rw [F.setIntegral_law_Ioc_of_hi_le _ c ha, F.cdf_of_hi_le ha, F.cdf_of_hi_le (ha.trans hac)]
    simp
  have h1 : F.lo ≤ max F.lo a := le_max_left _ _
  have h2 : max F.lo a ≤ min F.hi c := max_le (le_min F.lo_le_hi hc.le) (le_min ha.le hac)
  have h3 : min F.hi c ≤ F.hi := min_le_left _ _
  rw [F.setIntegral_law_Ioc_inter, F.setIntegral_virtualValue_one h1 h2 h3,
    F.min_hi_mul_one_sub_cdf]
  linarith [F.mul_one_sub_cdf_le_max_lo a]

/-- The integral of a function that is monotone on the interval, over a cell inside the
interval, is at least its value at the lower end times the mass of the cell.

Proof sketch. `ψ` is integrable on `Ioc a c` for `F.law`: `MonotoneOn.integrableOn_isCompact
isCompact_Icc (hψ.mono (Icc_subset_Icc ha hc))` and `IntegrableOn.mono_set` along
`Ioc_subset_Icc_self`.  Then `MeasureTheory.setIntegral_mono_on` against the constant `ψ a`
(`hψ` at `a ≤ u`), `MeasureTheory.setIntegral_const`, `smul_eq_mul`, `law_real_Ioc`,
`mul_comm`. -/
theorem mul_le_setIntegral_of_monotoneOn {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Icc F.lo F.hi))
    {a c : ℝ} (ha : F.lo ≤ a) (hac : a ≤ c) (hc : c ≤ F.hi) :
    ψ a * (F.cdf c - F.cdf a) ≤ ∫ u in Ioc a c, ψ u ∂F.law := by
  have hint : IntegrableOn ψ (Ioc a c) F.law :=
    ((hψ.mono (Icc_subset_Icc ha hc)).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have h := setIntegral_mono_on (integrableOn_const (C := ψ a)) hint measurableSet_Ioc
    fun u hu => hψ ⟨ha, hac.trans hc⟩ ⟨ha.trans hu.1.le, hu.2.trans hc⟩ hu.1.le
  rwa [setIntegral_const, smul_eq_mul, F.law_real_Ioc hac, mul_comm] at h

/-- The integral of a function that is monotone on the interval, over a cell inside the
interval, is at most its value at the upper end times the mass of the cell.

Proof sketch. As `mul_le_setIntegral_of_monotoneOn`, comparing with the constant `ψ c`. -/
theorem setIntegral_le_mul_of_monotoneOn {ψ : ℝ → ℝ} (hψ : MonotoneOn ψ (Icc F.lo F.hi))
    {a c : ℝ} (ha : F.lo ≤ a) (hac : a ≤ c) (hc : c ≤ F.hi) :
    ∫ u in Ioc a c, ψ u ∂F.law ≤ ψ c * (F.cdf c - F.cdf a) := by
  have hint : IntegrableOn ψ (Ioc a c) F.law :=
    ((hψ.mono (Icc_subset_Icc ha hc)).integrableOn_isCompact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have h := setIntegral_mono_on hint (integrableOn_const (C := ψ c)) measurableSet_Ioc
    fun u hu => hψ ⟨ha.trans hu.1.le, hu.2.trans hc⟩ ⟨ha.trans hac, hc⟩ hu.2
  rwa [setIntegral_const, smul_eq_mul, F.law_real_Ioc hac, mul_comm] at h

/-- The mean over a cell is at least the lower end of the cell.

Proof sketch. `MeasureTheory.setIntegral_mono_on` (`integrableOn_const`,
`F.integrable_id_law.integrableOn`, `measurableSet_Ioc`, `u ∈ Ioc a c → a ≤ u`),
`MeasureTheory.setIntegral_const`, `law_real_Ioc`. -/
theorem mul_le_setIntegral_id {a c : ℝ} (hac : a ≤ c) :
    a * (F.cdf c - F.cdf a) ≤ ∫ u in Ioc a c, u ∂F.law := by
  have h := setIntegral_mono_on (s := Ioc a c) (integrableOn_const (C := a))
    F.integrable_id_law.integrableOn
    measurableSet_Ioc fun u hu => hu.1.le
  rwa [setIntegral_const, smul_eq_mul, F.law_real_Ioc hac, mul_comm] at h

/-- The mean over a cell is at most the upper end of the cell.

Proof sketch. As `mul_le_setIntegral_id`, with `u ≤ c` on `Ioc a c`. -/
theorem setIntegral_id_le_mul {a c : ℝ} (hac : a ≤ c) :
    ∫ u in Ioc a c, u ∂F.law ≤ c * (F.cdf c - F.cdf a) := by
  have h := setIntegral_mono_on (s := Ioc a c) F.integrable_id_law.integrableOn
    (integrableOn_const (C := c))
    measurableSet_Ioc fun u hu => hu.2
  rwa [setIntegral_const, smul_eq_mul, F.law_real_Ioc hac, mul_comm] at h

end ValueDistribution

end Auctions
