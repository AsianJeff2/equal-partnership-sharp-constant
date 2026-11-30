/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.LawIntegral

/-!
# Hazard terms and virtual types

For a `ValueDistribution` `F` with density `f` and distribution function `F` on `[lo, hi]`, the
two *hazard terms* are `F v / f v` and `(1 - F v) / f v`.  Since `F.pdf` is arbitrary outside the
interval, both are defined by clamping `v` to `[lo, hi]` first (`Set.IccExtend`); this makes
them continuous on all of `ℝ` and leaves their values on the interval unchanged.

## Main definitions

* `ValueDistribution.lowerHazard`: `v ↦ F.cdf v / F.pdf v` on the interval.
* `ValueDistribution.upperHazard`: `v ↦ (1 - F.cdf v) / F.pdf v` on the interval.
* `ValueDistribution.virtualCost α v = v + α * lowerHazard v`: the virtual cost of a seller,
  `c₁(v, α)` in Myerson and Satterthwaite.
* `ValueDistribution.virtualValue α v = v - α * upperHazard v`: the virtual value of a buyer,
  `c₂(v, α)` in Myerson and Satterthwaite; for `α = 1` this is Myerson's virtual valuation.

## Main statements

* `continuous_lowerHazard`, `continuous_upperHazard`, `continuous_virtualCost`,
  `continuous_virtualValue`: continuity on all of `ℝ` (jointly in `α` and `v`).
* `integral_mul_cdf`, `integral_mul_one_sub_cdf`: an interval integral against the distribution
  function is an expectation against the hazard term.
* `monotoneOn_virtualCost`, `strictMonoOn_virtualCost`, `monotoneOn_virtualValue`: if the
  virtual type at `α = 1` is monotone on the interval (*regularity*), so is the virtual type at
  every `α ∈ [0, 1]`, strictly for `α < 1`.
-/

open MeasureTheory Set

namespace Auctions

namespace ValueDistribution

variable (F : ValueDistribution)

/-- The lower hazard term `cdf / pdf`, with the argument clamped to `[lo, hi]`. -/
noncomputable def lowerHazard (v : ℝ) : ℝ :=
  IccExtend F.lo_le_hi (fun u : Icc F.lo F.hi => F.cdf u / F.pdf u) v

/-- The upper hazard term `(1 - cdf) / pdf`, with the argument clamped to `[lo, hi]`. -/
noncomputable def upperHazard (v : ℝ) : ℝ :=
  IccExtend F.lo_le_hi (fun u : Icc F.lo F.hi => (1 - F.cdf u) / F.pdf u) v

/-- The virtual cost `v + α * cdf v / pdf v` of a seller with cost `v`. -/
noncomputable def virtualCost (α v : ℝ) : ℝ :=
  v + α * F.lowerHazard v

/-- The virtual value `v - α * (1 - cdf v) / pdf v` of a buyer with value `v`. -/
noncomputable def virtualValue (α v : ℝ) : ℝ :=
  v - α * F.upperHazard v

variable {F}

theorem lowerHazard_of_mem {v : ℝ} (hv : v ∈ Icc F.lo F.hi) :
    F.lowerHazard v = F.cdf v / F.pdf v := by
  rw [lowerHazard, IccExtend_of_mem _ _ hv]

theorem upperHazard_of_mem {v : ℝ} (hv : v ∈ Icc F.lo F.hi) :
    F.upperHazard v = (1 - F.cdf v) / F.pdf v := by
  rw [upperHazard, IccExtend_of_mem _ _ hv]

variable (F)

/-- At every real `v`, the lower hazard term is its value at a point of the interval. -/
theorem exists_lowerHazard_eq (v : ℝ) :
    ∃ u ∈ Icc F.lo F.hi, F.lowerHazard v = F.cdf u / F.pdf u :=
  ⟨projIcc F.lo F.hi F.lo_le_hi v, (projIcc F.lo F.hi F.lo_le_hi v).2, rfl⟩

/-- At every real `v`, the upper hazard term is its value at a point of the interval. -/
theorem exists_upperHazard_eq (v : ℝ) :
    ∃ u ∈ Icc F.lo F.hi, F.upperHazard v = (1 - F.cdf u) / F.pdf u :=
  ⟨projIcc F.lo F.hi F.lo_le_hi v, (projIcc F.lo F.hi F.lo_le_hi v).2, rfl⟩

/-- The lower hazard term is nonnegative everywhere.

Proof sketch. `exists_lowerHazard_eq`, then `div_nonneg (F.cdf_nonneg u) (F.pdf_pos u hu).le`. -/
theorem lowerHazard_nonneg (v : ℝ) : 0 ≤ F.lowerHazard v := by
  obtain ⟨u, hu, h⟩ := F.exists_lowerHazard_eq v
  rw [h]
  exact div_nonneg (F.cdf_nonneg u) (F.pdf_pos u hu).le

/-- The upper hazard term is nonnegative everywhere.

Proof sketch. `exists_upperHazard_eq`, then `div_nonneg` with `F.cdf_le_one`. -/
theorem upperHazard_nonneg (v : ℝ) : 0 ≤ F.upperHazard v := by
  obtain ⟨u, hu, h⟩ := F.exists_upperHazard_eq v
  rw [h]
  exact div_nonneg (sub_nonneg.mpr (F.cdf_le_one u)) (F.pdf_pos u hu).le

@[simp]
theorem lowerHazard_lo : F.lowerHazard F.lo = 0 := by
  rw [lowerHazard_of_mem F.lo_mem_Icc, cdf_lo, zero_div]

@[simp]
theorem upperHazard_hi : F.upperHazard F.hi = 0 := by
  rw [upperHazard_of_mem F.hi_mem_Icc, cdf_hi, sub_self, zero_div]

/-- The lower hazard term is continuous on all of `ℝ`.

Proof sketch. `Continuous.Icc_extend'` reduces the claim to continuity of
`fun u : Icc F.lo F.hi => F.cdf u / F.pdf u`, which follows from `F.continuousOn_cdf` and
`F.continuousOn_pdf` through `continuousOn_iff_continuous_domRestrict` and `Continuous.div`
(the density does not vanish on the interval: `(F.pdf_pos u u.2).ne'`). -/
theorem continuous_lowerHazard : Continuous F.lowerHazard := by
  refine Continuous.Icc_extend' ?_
  exact (continuousOn_iff_continuous_domRestrict.mp F.continuousOn_cdf).div
    (continuousOn_iff_continuous_domRestrict.mp F.continuousOn_pdf) fun u => (F.pdf_pos u u.2).ne'

/-- The upper hazard term is continuous on all of `ℝ`.

Proof sketch. As `continuous_lowerHazard`, with `continuous_const.sub`. -/
theorem continuous_upperHazard : Continuous F.upperHazard := by
  refine Continuous.Icc_extend' ?_
  exact (continuous_const.sub (continuousOn_iff_continuous_domRestrict.mp F.continuousOn_cdf)).div
    (continuousOn_iff_continuous_domRestrict.mp F.continuousOn_pdf) fun u => (F.pdf_pos u u.2).ne'

theorem virtualCost_def (α v : ℝ) : F.virtualCost α v = v + α * F.lowerHazard v :=
  rfl

theorem virtualValue_def (α v : ℝ) : F.virtualValue α v = v - α * F.upperHazard v :=
  rfl

@[simp]
theorem virtualCost_zero (v : ℝ) : F.virtualCost 0 v = v := by
  simp [virtualCost]

@[simp]
theorem virtualValue_zero (v : ℝ) : F.virtualValue 0 v = v := by
  simp [virtualValue]

@[simp]
theorem virtualCost_lo (α : ℝ) : F.virtualCost α F.lo = F.lo := by
  simp [virtualCost]

@[simp]
theorem virtualValue_hi (α : ℝ) : F.virtualValue α F.hi = F.hi := by
  simp [virtualValue]

/-- The virtual cost is at least the cost. -/
theorem le_virtualCost {α : ℝ} (hα : 0 ≤ α) (v : ℝ) : v ≤ F.virtualCost α v :=
  le_add_of_nonneg_right (mul_nonneg hα (F.lowerHazard_nonneg v))

/-- The virtual value is at most the value. -/
theorem virtualValue_le {α : ℝ} (hα : 0 ≤ α) (v : ℝ) : F.virtualValue α v ≤ v :=
  sub_le_self _ (mul_nonneg hα (F.upperHazard_nonneg v))

/-- The virtual cost at `α` is the convex combination of the cost and the virtual cost at `1`. -/
theorem virtualCost_eq_combination (α v : ℝ) :
    F.virtualCost α v = (1 - α) * v + α * F.virtualCost 1 v := by
  simp only [virtualCost]; ring

/-- The virtual value at `α` is the convex combination of the value and the virtual value at
`1`. -/
theorem virtualValue_eq_combination (α v : ℝ) :
    F.virtualValue α v = (1 - α) * v + α * F.virtualValue 1 v := by
  simp only [virtualValue]; ring

/-- The virtual cost is jointly continuous in `(α, v)`.

Proof sketch. `continuous_snd.add (continuous_fst.mul (F.continuous_lowerHazard.comp
continuous_snd))`. -/
theorem continuous_virtualCost : Continuous fun z : ℝ × ℝ => F.virtualCost z.1 z.2 :=
  continuous_snd.add (continuous_fst.mul (F.continuous_lowerHazard.comp continuous_snd))

/-- The virtual value is jointly continuous in `(α, v)`. -/
theorem continuous_virtualValue : Continuous fun z : ℝ × ℝ => F.virtualValue z.1 z.2 :=
  continuous_snd.sub (continuous_fst.mul (F.continuous_upperHazard.comp continuous_snd))

/-- Costs just above the lowest cost have a virtual cost below any given level above the lowest
cost. -/
theorem exists_gt_forall_virtualCost_lt (α : ℝ) {c : ℝ} (hc : F.lo < c) :
    ∃ x, F.lo < x ∧ ∀ v ∈ Ico F.lo x, F.virtualCost α v < c := by
  have hcont : ContinuousAt (fun v => F.virtualCost α v) F.lo :=
    (F.continuous_virtualCost.comp (Continuous.prodMk_right α)).continuousAt
  have hev : ∀ᶠ v in nhds F.lo, F.virtualCost α v < c :=
    hcont.eventually_lt continuousAt_const (by rw [F.virtualCost_lo]; exact hc)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨F.lo + δ, by linarith, fun v hv => h ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hv.1, hv.2]

/-- Values just below the highest value have a virtual value above any given level below the
highest value. -/
theorem exists_lt_forall_lt_virtualValue (α : ℝ) {c : ℝ} (hc : c < F.hi) :
    ∃ y, y < F.hi ∧ ∀ v ∈ Ioc y F.hi, c < F.virtualValue α v := by
  have hcont : ContinuousAt (fun v => F.virtualValue α v) F.hi :=
    (F.continuous_virtualValue.comp (Continuous.prodMk_right α)).continuousAt
  have hev : ∀ᶠ v in nhds F.hi, c < F.virtualValue α v :=
    continuousAt_const.eventually_lt hcont (by rw [F.virtualValue_hi]; exact hc)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨F.hi - δ, by linarith, fun v hv => h ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hv.1, hv.2]

/-- **An integral against the distribution function is an expectation against the lower hazard
term.**  No assumption on `h`.

Proof sketch. By `integral_law` the right side is
`∫ s in F.lo..F.hi, h s * F.lowerHazard s * F.pdf s`.  Use `intervalIntegral.integral_congr`:
for `s ∈ uIcc F.lo F.hi = Icc F.lo F.hi` (`uIcc_of_le F.lo_le_hi`), `lowerHazard_of_mem` and
`div_mul_cancel₀` with `(F.pdf_pos s hs).ne'` give `h s * F.cdf s`. -/
theorem integral_mul_cdf (h : ℝ → ℝ) :
    ∫ s in F.lo..F.hi, h s * F.cdf s = ∫ s, h s * F.lowerHazard s ∂F.law := by
  rw [integral_law]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le F.lo_le_hi] at hs
  simp only [lowerHazard_of_mem hs, mul_assoc, div_mul_cancel₀ _ (F.pdf_pos s hs).ne']

/-- **An integral against the survival function is an expectation against the upper hazard
term.**  No assumption on `h`.

Proof sketch. As `integral_mul_cdf`, with `upperHazard_of_mem`. -/
theorem integral_mul_one_sub_cdf (h : ℝ → ℝ) :
    ∫ s in F.lo..F.hi, h s * (1 - F.cdf s) = ∫ s, h s * F.upperHazard s ∂F.law := by
  rw [integral_law]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le F.lo_le_hi] at hs
  simp only [upperHazard_of_mem hs, mul_assoc, div_mul_cancel₀ _ (F.pdf_pos s hs).ne']

variable {F}

/-- If the virtual cost at `α = 1` is monotone on the interval, so is the virtual cost at every
`α ∈ [0, 1]`.

Proof sketch. `virtualCost_eq_combination`; for `s ≤ t` in the interval add
`mul_le_mul_of_nonneg_left hst (sub_nonneg.mpr hα.2)` and
`mul_le_mul_of_nonneg_left (h hs ht hst) hα.1`. -/
theorem monotoneOn_virtualCost (h : MonotoneOn (F.virtualCost 1) (Icc F.lo F.hi)) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) : MonotoneOn (F.virtualCost α) (Icc F.lo F.hi) := by
  intro s hs t ht hst
  rw [F.virtualCost_eq_combination α s, F.virtualCost_eq_combination α t]
  exact add_le_add (mul_le_mul_of_nonneg_left hst (sub_nonneg.mpr hα.2))
    (mul_le_mul_of_nonneg_left (h hs ht hst) hα.1)

/-- If the virtual cost at `α = 1` is monotone on the interval, the virtual cost at every
`α ∈ [0, 1)` is strictly monotone there.

Proof sketch. As `monotoneOn_virtualCost`, with `mul_lt_mul_of_pos_left hst (sub_pos.mpr hα.2)`
for the first term (`add_lt_add_of_lt_of_le`). -/
theorem strictMonoOn_virtualCost (h : MonotoneOn (F.virtualCost 1) (Icc F.lo F.hi)) {α : ℝ}
    (hα : α ∈ Ico (0 : ℝ) 1) : StrictMonoOn (F.virtualCost α) (Icc F.lo F.hi) := by
  intro s hs t ht hst
  rw [F.virtualCost_eq_combination α s, F.virtualCost_eq_combination α t]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hst (sub_pos.mpr hα.2))
    (mul_le_mul_of_nonneg_left (h hs ht hst.le) hα.1)

/-- If the virtual value at `α = 1` is monotone on the interval, so is the virtual value at
every `α ∈ [0, 1]`.

Proof sketch. As `monotoneOn_virtualCost`, with `virtualValue_eq_combination`. -/
theorem monotoneOn_virtualValue (h : MonotoneOn (F.virtualValue 1) (Icc F.lo F.hi)) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) : MonotoneOn (F.virtualValue α) (Icc F.lo F.hi) := by
  intro s hs t ht hst
  rw [F.virtualValue_eq_combination α s, F.virtualValue_eq_combination α t]
  exact add_le_add (mul_le_mul_of_nonneg_left hst (sub_nonneg.mpr hα.2))
    (mul_le_mul_of_nonneg_left (h hs ht hst) hα.1)

end ValueDistribution

end Auctions
