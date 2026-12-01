/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Chebyshev's integral inequality on an interval

For a real function `f` that is nonincreasing on `[a, b]` and a real function `g` that is
nondecreasing on `[a, b]`, both interval integrable together with their product,

`(b - a) * ∫ t in a..b, f t * g t ≤ (∫ t in a..b, f t) * ∫ t in a..b, g t`.

## Main statements

* `Auctions.intervalIntegral_sub_mul_sub_nonpos`: for `t ∈ [a, b]` the integral over `s` of
  `(f s - f t) * (g s - g t)`, written out by linearity, is nonpositive.
* `Auctions.intervalIntegral_mul_le_of_antitoneOn_of_monotoneOn`: the inequality above.
-/

open MeasureTheory Set

namespace Auctions

/-- For `f` nonincreasing and `g` nondecreasing on `[a, b]` and `t ∈ [a, b]`,
`∫ f g - f t * ∫ g - g t * ∫ f + (b - a) * (f t * g t) ≤ 0` (integrals over `a..b`).

Proof sketch.  The left side is `∫ s in a..b, (f s - f t) * (g s - g t)`: expand the product and
use `intervalIntegral.integral_add`, `intervalIntegral.integral_sub`,
`intervalIntegral.integral_const_mul`, `intervalIntegral.integral_const` (integrability:
`hfg`, `hgi.const_mul`, `hfi.const_mul`, `intervalIntegrable_const`).  For `s ∈ [a, b]` the
integrand is nonpositive: if `s ≤ t` then `f t ≤ f s` and `g s ≤ g t`, and symmetrically
(`le_total`, `mul_nonpos_of_nonneg_of_nonpos`, `mul_nonpos_of_nonpos_of_nonneg`).  Conclude with
`intervalIntegral.integral_mono_on hab` against the zero function (or
`intervalIntegral.integral_nonneg hab` applied to the negative). -/
theorem intervalIntegral_sub_mul_sub_nonpos {f g : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (ht : t ∈ Icc a b) (hf : AntitoneOn f (Icc a b)) (hg : MonotoneOn g (Icc a b))
    (hfi : IntervalIntegrable f volume a b) (hgi : IntervalIntegrable g volume a b)
    (hfg : IntervalIntegrable (fun s => f s * g s) volume a b) :
    (∫ s in a..b, f s * g s) - f t * (∫ s in a..b, g s) - g t * (∫ s in a..b, f s)
      + (b - a) * (f t * g t) ≤ 0 := by
  sorry

/-- Chebyshev's integral inequality: for `f` nonincreasing and `g` nondecreasing on `[a, b]`,
`(b - a) * ∫ f g ≤ (∫ f) * (∫ g)` (integrals over `a..b`).

Proof sketch.  Write `I`, `F`, `G` for the integrals of `f * g`, `f`, `g`.  The function
`t ↦ I - f t * G - g t * F + (b - a) * (f t * g t)` is interval integrable and nonpositive on
`[a, b]` by `intervalIntegral_sub_mul_sub_nonpos`, so its integral over `a..b` is nonpositive
(`intervalIntegral.integral_mono_on hab` against `0`).  By linearity
(`intervalIntegral.integral_add`, `integral_sub`, `integral_const_mul`, `integral_mul_const`,
`integral_const`) that integral is `2 * ((b - a) * I - F * G)`.  `linarith`. -/
theorem intervalIntegral_mul_le_of_antitoneOn_of_monotoneOn {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : AntitoneOn f (Icc a b)) (hg : MonotoneOn g (Icc a b))
    (hfi : IntervalIntegrable f volume a b) (hgi : IntervalIntegrable g volume a b)
    (hfg : IntervalIntegrable (fun s => f s * g s) volume a b) :
    (b - a) * ∫ t in a..b, f t * g t ≤ (∫ t in a..b, f t) * ∫ t in a..b, g t := by
  sorry

/-- Sanity check: for constant functions the two sides of the inequality agree. -/
example (c d a b : ℝ) :
    (b - a) * ∫ _t in a..b, c * d = (∫ _t in a..b, c) * ∫ _t in a..b, d := by
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

end Auctions
