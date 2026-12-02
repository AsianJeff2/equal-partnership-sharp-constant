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

* `Auctions.intervalIntegral_sub_mul_sub`: the integral over `s` of
  `(f s - f t) * (g s - g t)`, written out by linearity.
* `Auctions.intervalIntegral_sub_mul_sub_nonpos`: for `t ∈ [a, b]` that expression is
  nonpositive.
* `Auctions.intervalIntegral_mul_le_of_antitoneOn_of_monotoneOn`: the inequality above.
-/

open MeasureTheory Set

namespace Auctions

/-- Linearity: for `f`, `g` and `f * g` interval integrable on `a..b` and every real `t`,
`∫ s in a..b, (f s - f t) * (g s - g t)
  = ∫ f g - f t * ∫ g - g t * ∫ f + (b - a) * (f t * g t)` (integrals over `a..b`).

Proof sketch.  Rewrite the integrand as `f s * g s - f t * g s - g t * f s + f t * g t`
(`intervalIntegral.integral_congr` or `simp only` with `ring`).  Then
`intervalIntegral.integral_add`, `intervalIntegral.integral_sub` (twice),
`intervalIntegral.integral_const_mul` (twice), `intervalIntegral.integral_const` and
`smul_eq_mul`; the integrability side goals are `hfg`, `hgi.const_mul _`, `hfi.const_mul _`,
`intervalIntegrable_const` and their sums and differences (`IntervalIntegrable.sub`). -/
theorem intervalIntegral_sub_mul_sub {f g : ℝ → ℝ} {a b : ℝ} (t : ℝ)
    (hfi : IntervalIntegrable f volume a b) (hgi : IntervalIntegrable g volume a b)
    (hfg : IntervalIntegrable (fun s => f s * g s) volume a b) :
    ∫ s in a..b, (f s - f t) * (g s - g t) =
      (∫ s in a..b, f s * g s) - f t * (∫ s in a..b, g s) - g t * (∫ s in a..b, f s)
        + (b - a) * (f t * g t) := by
  have hexp : (fun s => (f s - f t) * (g s - g t)) =
      fun s => f s * g s - f t * g s - g t * f s + f t * g t := by
    funext s; ring
  rw [hexp, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_sub, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  · exact hfg
  · exact hgi.const_mul _
  · exact hfg.sub (hgi.const_mul _)
  · exact hfi.const_mul _
  · exact (hfg.sub (hgi.const_mul _)).sub (hfi.const_mul _)
  · exact intervalIntegrable_const

/-- For `f` nonincreasing and `g` nondecreasing on `[a, b]` and `t ∈ [a, b]`,
`∫ f g - f t * ∫ g - g t * ∫ f + (b - a) * (f t * g t) ≤ 0` (integrals over `a..b`).

Proof sketch.  By `intervalIntegral_sub_mul_sub` the left side is
`∫ s in a..b, (f s - f t) * (g s - g t)` (rewrite from right to left).  For `s ∈ [a, b]` the
integrand is nonpositive: if `s ≤ t` then `f t ≤ f s` and `g s ≤ g t`, and symmetrically
(`le_total`, then `nlinarith` or `mul_nonpos_of_nonneg_of_nonpos`).  Conclude with
`intervalIntegral.integral_nonneg hab` applied to the negative of the integrand and
`intervalIntegral.integral_neg`. -/
theorem intervalIntegral_sub_mul_sub_nonpos {f g : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b)
    (ht : t ∈ Icc a b) (hf : AntitoneOn f (Icc a b)) (hg : MonotoneOn g (Icc a b))
    (hfi : IntervalIntegrable f volume a b) (hgi : IntervalIntegrable g volume a b)
    (hfg : IntervalIntegrable (fun s => f s * g s) volume a b) :
    (∫ s in a..b, f s * g s) - f t * (∫ s in a..b, g s) - g t * (∫ s in a..b, f s)
      + (b - a) * (f t * g t) ≤ 0 := by
  rw [← intervalIntegral_sub_mul_sub t hfi hgi hfg]
  have h : 0 ≤ ∫ s in a..b, -((f s - f t) * (g s - g t)) := by
    refine intervalIntegral.integral_nonneg hab fun s hs => ?_
    rcases le_total s t with hst | hts
    · have h1 := hf hs ht hst
      have h2 := hg hs ht hst
      nlinarith
    · have h1 := hf ht hs hts
      have h2 := hg ht hs hts
      nlinarith
  rw [intervalIntegral.integral_neg] at h
  linarith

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
  set I := ∫ t in a..b, f t * g t with hI
  set F := ∫ t in a..b, f t with hF
  set G := ∫ t in a..b, g t with hG
  have hle : (∫ t in a..b, (I - f t * G - g t * F + (b - a) * (f t * g t))) ≤
      ∫ _t in a..b, (0 : ℝ) := by
    refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const ?_
    · exact ((intervalIntegrable_const.sub (hfi.mul_const _)).sub (hgi.mul_const _)).add
        (hfg.const_mul _)
    · intro t ht
      exact intervalIntegral_sub_mul_sub_nonpos hab ht hf hg hfi hgi hfg
  have hcalc : (∫ t in a..b, (I - f t * G - g t * F + (b - a) * (f t * g t))) =
      2 * ((b - a) * I - F * G) := by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul, ← hI, ← hF, ← hG]
    · ring
    · exact intervalIntegrable_const
    · exact hfi.mul_const _
    · exact intervalIntegrable_const.sub (hfi.mul_const _)
    · exact hgi.mul_const _
    · exact (intervalIntegrable_const.sub (hfi.mul_const _)).sub (hgi.mul_const _)
    · exact hfg.const_mul _
  rw [hcalc, intervalIntegral.integral_zero] at hle
  linarith

/-- Sanity check: for constant functions the two sides of the inequality agree. -/
example (c d a b : ℝ) :
    (b - a) * ∫ _t in a..b, c * d = (∫ _t in a..b, c) * ∫ _t in a..b, d := by
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  ring

end Auctions
