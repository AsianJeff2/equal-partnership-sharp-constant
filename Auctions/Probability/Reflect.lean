/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.VirtualType

/-!
# Reflection of a value distribution

`ValueDistribution.reflect F c` is the distribution of `c - v` when `v` has distribution `F`: the
interval `[c - F.hi, c - F.lo]` with the density `u ↦ F.pdf (c - u)`.  Reflection exchanges the
roles of a seller and a buyer: lower and upper hazard terms are swapped, and the virtual value of
the reflected distribution is `c` minus the virtual cost of the original one.

## Main definitions

* `ValueDistribution.reflect`.

## Main statements

* `ValueDistribution.cdf_reflect`: `(F.reflect c).cdf u = 1 - F.cdf (c - u)` on the interval.
* `ValueDistribution.upperHazard_reflect`, `ValueDistribution.lowerHazard_reflect`.
* `ValueDistribution.virtualValue_reflect`, `ValueDistribution.virtualCost_reflect`.
-/

open MeasureTheory Set

namespace Auctions

namespace ValueDistribution

variable (F : ValueDistribution) (c : ℝ)

/-- The distribution of `c - v` when `v` has distribution `F`. -/
noncomputable def reflect : ValueDistribution where
  lo := c - F.hi
  hi := c - F.lo
  lo_lt_hi := sub_lt_sub_left F.lo_lt_hi c
  pdf u := F.pdf (c - u)
  continuousOn_pdf := F.continuousOn_pdf.comp (continuous_const.sub continuous_id).continuousOn
    fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩
  pdf_pos u hu := F.pdf_pos _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  integral_pdf := by
    rw [intervalIntegral.integral_comp_sub_left F.pdf c, sub_sub_cancel, sub_sub_cancel,
      F.integral_pdf]

@[simp] theorem reflect_lo : (F.reflect c).lo = c - F.hi := rfl
@[simp] theorem reflect_hi : (F.reflect c).hi = c - F.lo := rfl
@[simp] theorem reflect_pdf (u : ℝ) : (F.reflect c).pdf u = F.pdf (c - u) := rfl

variable {F c}

/-- A point lies in the reflected interval if and only if its reflection lies in the original
one. -/
theorem mem_Icc_reflect_iff {u : ℝ} :
    u ∈ Icc (F.reflect c).lo (F.reflect c).hi ↔ c - u ∈ Icc F.lo F.hi := by
  simp only [reflect_lo, reflect_hi, mem_Icc]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The distribution function of the reflected distribution.

Proof sketch.  `cdf_eq_integral _ hu` for `F.reflect c` gives `∫ x in c - F.hi..u, F.pdf (c - x)`;
`intervalIntegral.integral_comp_sub_left F.pdf c` turns it into `∫ x in c - u..F.hi, F.pdf x`
(`sub_sub_cancel`).  With `hu' : c - u ∈ Icc F.lo F.hi` (`mem_Icc_reflect_iff`),
`F.cdf_sub_cdf hu' F.hi_mem_Icc` identifies this with `F.cdf F.hi - F.cdf (c - u)`, and
`F.cdf_hi` finishes. -/
theorem cdf_reflect {u : ℝ} (hu : u ∈ Icc (F.reflect c).lo (F.reflect c).hi) :
    (F.reflect c).cdf u = 1 - F.cdf (c - u) := by
  have hu' : c - u ∈ Icc F.lo F.hi := mem_Icc_reflect_iff.mp hu
  rw [cdf_eq_integral _ hu]
  change ∫ x in c - F.hi..u, F.pdf (c - x) = _
  rw [intervalIntegral.integral_comp_sub_left F.pdf c, sub_sub_cancel,
    ← F.cdf_sub_cdf hu' F.hi_mem_Icc, F.cdf_hi]

/-- The upper hazard term of the reflected distribution is the lower hazard term of the original
one at the reflected point.

Proof sketch.  `upperHazard_of_mem hu`, `cdf_reflect hu`, `reflect_pdf`, `sub_sub_cancel` and
`lowerHazard_of_mem (mem_Icc_reflect_iff.mp hu)`. -/
theorem upperHazard_reflect {u : ℝ} (hu : u ∈ Icc (F.reflect c).lo (F.reflect c).hi) :
    (F.reflect c).upperHazard u = F.lowerHazard (c - u) := by
  rw [upperHazard_of_mem hu, cdf_reflect hu, reflect_pdf, sub_sub_cancel,
    lowerHazard_of_mem (mem_Icc_reflect_iff.mp hu)]

/-- The lower hazard term of the reflected distribution is the upper hazard term of the original
one at the reflected point.

Proof sketch.  `lowerHazard_of_mem hu`, `cdf_reflect hu`, `reflect_pdf` and
`upperHazard_of_mem (mem_Icc_reflect_iff.mp hu)`. -/
theorem lowerHazard_reflect {u : ℝ} (hu : u ∈ Icc (F.reflect c).lo (F.reflect c).hi) :
    (F.reflect c).lowerHazard u = F.upperHazard (c - u) := by
  rw [lowerHazard_of_mem hu, cdf_reflect hu, reflect_pdf,
    upperHazard_of_mem (mem_Icc_reflect_iff.mp hu)]

/-- The virtual value of the reflected distribution is `c` minus the virtual cost of the original
one at the reflected point. -/
theorem virtualValue_reflect (α : ℝ) {u : ℝ} (hu : u ∈ Icc (F.reflect c).lo (F.reflect c).hi) :
    (F.reflect c).virtualValue α u = c - F.virtualCost α (c - u) := by
  rw [virtualValue_def, virtualCost_def, upperHazard_reflect hu]; ring

/-- The virtual cost of the reflected distribution is `c` minus the virtual value of the original
one at the reflected point. -/
theorem virtualCost_reflect (α : ℝ) {u : ℝ} (hu : u ∈ Icc (F.reflect c).lo (F.reflect c).hi) :
    (F.reflect c).virtualCost α u = c - F.virtualValue α (c - u) := by
  rw [virtualValue_def, virtualCost_def, lowerHazard_reflect hu]; ring

example : ((uniform 0 1 one_pos).reflect 1).lo = 0 := by simp [uniform]

example : ((uniform 0 1 one_pos).reflect 1).pdf (1 / 3) = 1 := by simp [uniform]

end ValueDistribution

end Auctions
