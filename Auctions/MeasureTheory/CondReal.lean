/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Conditional probabilities as real numbers

For a finite measure `μ` and a measurable event `s`, the conditional probability of `t` given
`s` (`ProbabilityTheory.cond`) is `μ.real (s ∩ t) / μ.real s` as a real number, also when `s`
is a null event, where both sides are `0`.  Hence it is at most `μ.real t / μ.real s`.

## Main statements

* `ProbabilityTheory.measureReal_cond`, `ProbabilityTheory.measureReal_cond_le_div`.
-/

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {s : Set Ω}

/-- The conditional probability as a ratio of real numbers.  If `μ s = 0` both sides are `0`.

Proof sketch. `Measure.real`, `cond_apply hs`, `ENNReal.toReal_mul`, `ENNReal.toReal_inv`,
then `inv_mul_eq_div`. -/
theorem measureReal_cond (hs : MeasurableSet s) (t : Set Ω) :
    (cond μ s).real t = μ.real (s ∩ t) / μ.real s := by
  rw [measureReal_def, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div,
    measureReal_def, measureReal_def]

/-- The conditional probability of `t` given `s` is at most `μ.real t / μ.real s`.

Proof sketch. `measureReal_cond hs t`, then `div_le_div_of_nonneg_right` with
`measureReal_mono Set.inter_subset_right` and `measureReal_nonneg`. -/
theorem measureReal_cond_le_div (hs : MeasurableSet s) (t : Set Ω) :
    (cond μ s).real t ≤ μ.real t / μ.real s := by
  rw [measureReal_cond hs t]
  exact div_le_div_of_nonneg_right (measureReal_mono Set.inter_subset_right)
    measureReal_nonneg

end ProbabilityTheory
