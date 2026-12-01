/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Lowering the argument of a monotone function by at most `δ`

Let `Q` be nondecreasing on `[a, b]` and let `m` satisfy `a ≤ m u ≤ u` and `u - δ ≤ m u` for
`u ∈ [a, b]` (for example, `m` rounds `u` down to a grid of width `δ` based at `a`).  Then

  `0 ≤ ∫ u in a..b, (Q u - Q (m u)) ≤ δ * (Q b - Q a)`,

and the two primitives `t ↦ ∫ u in a..t, Q (m u)` and `t ↦ ∫ u in a..t, Q u` differ by at most
`δ * (Q b - Q a)` at every `t ∈ [a, b]`.  The bound is the width times the total variation of
`Q`; it does not depend on the length of the interval.

The proof compares `Q (m u)` with `Q a` on `[a, a + δ]` and with the shifted function
`Q (u - δ)` on `[a + δ, b]`; the integral of `Q u - Q (u - δ)` telescopes.

## Main statements

* `integral_sub_comp_sub_le`, `integral_sub_comp_le_of_monotoneOn`,
  `abs_integral_comp_sub_integral_le`.
-/

open MeasureTheory Set

namespace Auctions

variable {Q m : ℝ → ℝ} {a b δ : ℝ}

/-- For `Q` nondecreasing on `[a, b]` and a shift `δ ≥ 0` with `a + δ ≤ b`, the integral of
`Q u - Q (u - δ)` over `[a + δ, b]` is at most `δ * Q b` minus the integral of `Q` over
`[a, a + δ]`.

Proof sketch.  `Q` is interval integrable between any two points of `[a, b]`
(`MonotoneOn.intervalIntegrable` on the corresponding `uIcc`, with `MonotoneOn.mono` and
`uIcc_subset_Icc`), and so is `u ↦ Q (u - δ)` on `[a + δ, b]` (it is nondecreasing there).
`intervalIntegral.integral_sub` and `intervalIntegral.integral_comp_sub_right` give
`∫ u in (a + δ)..b, Q u - ∫ u in a..(b - δ), Q u` (`add_sub_cancel_right`); two uses of
`intervalIntegral.integral_add_adjacent_intervals` (through the point `b - δ`, resp. `a + δ`;
the order of the points does not matter) turn this into
`∫ u in (b - δ)..b, Q u - ∫ u in a..(a + δ), Q u`.  Finally `Q u ≤ Q b` on `[b - δ, b]`, so
`intervalIntegral.integral_mono_on` and `intervalIntegral.integral_const` bound the first term
by `δ * Q b` (`smul_eq_mul`, `sub_sub_cancel`). -/
theorem integral_sub_comp_sub_le (hδ : 0 ≤ δ) (hab : a + δ ≤ b) (hQ : MonotoneOn Q (Icc a b)) :
    ∫ u in (a + δ)..b, (Q u - Q (u - δ)) ≤ δ * Q b - ∫ u in a..(a + δ), Q u := by
  sorry

/-- Let `Q` be nondecreasing on `[a, b]` and let `m` satisfy `a ≤ m u ≤ u` and `u - δ ≤ m u` on
`[a, b]`.  Then the integral of `Q u - Q (m u)` over `[a, b]` is at most `δ * (Q b - Q a)`.

Proof sketch.  For `u ∈ [a, b]` the point `m u` lies in `[a, u]`, so `Q a ≤ Q (m u) ≤ Q u ≤ Q b`.
If `b ≤ a + δ`: the integrand is at most `Q b - Q a`, so the integral is at most
`(b - a) * (Q b - Q a) ≤ δ * (Q b - Q a)` (`intervalIntegral.integral_mono_on`,
`intervalIntegral.integral_const`, `mul_le_mul_of_nonneg_right`).
If `a + δ < b`: split the integral at `a + δ`
(`intervalIntegral.integral_add_adjacent_intervals`; the integrand is integrable as the
difference of `hQ.intervalIntegrable`-type facts and `hQm`, restricted with
`IntervalIntegrable.mono_set`).  On `[a, a + δ]` use `Q a ≤ Q (m u)`, which bounds the first
part by `∫ u in a..(a + δ), Q u - δ * Q a`.  On `[a + δ, b]` use `Q (u - δ) ≤ Q (m u)` (both
points lie in `[a, b]` and `u - δ ≤ m u`), which bounds the second part by
`∫ u in (a + δ)..b, (Q u - Q (u - δ))`, at most `δ * Q b - ∫ u in a..(a + δ), Q u` by
`integral_sub_comp_sub_le`.  Add the two bounds. -/
theorem integral_sub_comp_le_of_monotoneOn (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hQ : MonotoneOn Q (Icc a b)) (hm : ∀ u ∈ Icc a b, a ≤ m u ∧ m u ≤ u ∧ u - δ ≤ m u)
    (hQm : IntervalIntegrable (fun u => Q (m u)) volume a b) :
    ∫ u in a..b, (Q u - Q (m u)) ≤ δ * (Q b - Q a) := by
  sorry

/-- Under the hypotheses of `integral_sub_comp_le_of_monotoneOn`, the primitives of `Q ∘ m` and
of `Q` from `a` differ by at most `δ * (Q b - Q a)` at every point of `[a, b]`.

Proof sketch.  Let `g u := Q u - Q (m u)`; it is nonnegative on `[a, b]` (`m u ∈ [a, u]` and
`hQ`) and interval integrable on subintervals of `[a, b]`.  By `intervalIntegral.integral_sub`
the difference of the two primitives at `t` is `-∫ u in a..t, g u`.  Now
`0 ≤ ∫ u in a..t, g u` (`intervalIntegral.integral_nonneg`), and
`∫ u in a..t, g u ≤ ∫ u in a..b, g u` because the integral over `[t, b]` is nonnegative
(`intervalIntegral.integral_add_adjacent_intervals`); the right side is at most
`δ * (Q b - Q a)` by `integral_sub_comp_le_of_monotoneOn`.  Conclude with `abs_le`. -/
theorem abs_integral_comp_sub_integral_le {t : ℝ} (hδ : 0 ≤ δ) (hQ : MonotoneOn Q (Icc a b))
    (hm : ∀ u ∈ Icc a b, a ≤ m u ∧ m u ≤ u ∧ u - δ ≤ m u)
    (hQm : IntervalIntegrable (fun u => Q (m u)) volume a b) (ht : t ∈ Icc a b) :
    |(∫ u in a..t, Q (m u)) - ∫ u in a..t, Q u| ≤ δ * (Q b - Q a) := by
  sorry

/-- Sanity check: for the identity map and `δ = 0` both sides of the bound vanish. -/
example (hab : a ≤ b) (hQ : MonotoneOn Q (Icc a b)) :
    ∫ u in a..b, (Q u - Q (id u)) ≤ 0 * (Q b - Q a) :=
  integral_sub_comp_le_of_monotoneOn hab le_rfl hQ
    (fun u hu => ⟨hu.1, le_rfl, by simp⟩)
    (MonotoneOn.intervalIntegrable (by rwa [uIcc_of_le hab]))

/-- Sanity check: for the constant map `m u = a` on an interval of length `δ` the bound reads
`∫ u in a..(a + δ), (Q u - Q a) ≤ δ * (Q (a + δ) - Q a)`. -/
example (hδ : 0 ≤ δ) (hQ : MonotoneOn Q (Icc a (a + δ))) :
    ∫ u in a..(a + δ), (Q u - Q ((fun _ => a) u)) ≤ δ * (Q (a + δ) - Q a) :=
  integral_sub_comp_le_of_monotoneOn (by linarith) hδ hQ
    (fun u hu => ⟨le_rfl, hu.1, by linarith [hu.2]⟩) intervalIntegrable_const

end Auctions
