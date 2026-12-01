/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Lowering the argument of a monotone function by at most `δ`

Let `Q` be nondecreasing on `[a, b]` and let `m` satisfy `a ≤ m u ≤ u` and `u - δ ≤ m u` for
`u ∈ [a, b]` (for example, `m` rounds `u` down to a grid of width `δ` based at `a`), with `Q ∘ m`
interval integrable on `[a, b]`.  Then

  `0 ≤ ∫ u in a..b, (Q u - Q (m u))`  (`integral_sub_comp_nonneg`, which does not use `δ`),

  `∫ u in a..b, (Q u - Q (m u)) ≤ δ * (Q b - Q a)`  (`integral_sub_comp_le_of_monotoneOn`),

and the two primitives `t ↦ ∫ u in a..t, Q (m u)` and `t ↦ ∫ u in a..t, Q u` differ by at most
`δ * (Q b - Q a)` at every `t ∈ [a, b]` (`abs_integral_comp_sub_integral_le`).  The bound is the
width times the total variation of `Q`; it does not depend on the length of the interval.

The proof compares `Q (m u)` with `Q a` on `[a, a + δ]` and with the shifted function
`Q (u - δ)` on `[a + δ, b]`; the integral of `Q u - Q (u - δ)` telescopes.

## Main statements

* `integral_sub_comp_nonneg`, `integral_sub_comp_le_of_monotoneOn`,
  `abs_integral_comp_sub_integral_le`.
* Steps: `intervalIntegrable_of_monotoneOn_Icc`, `integral_sub_comp_sub_eq`,
  `integral_le_mul_of_monotoneOn`, `integral_sub_comp_sub_le`, `integral_sub_comp_le_of_le_add`,
  `integral_sub_comp_le_integral_sub_mul`, `integral_sub_comp_le_integral_sub_shift`.
-/

open MeasureTheory Set

namespace Auctions

variable {Q m : ℝ → ℝ} {a b δ : ℝ}

/-! ### Integrability and the sign of the integrand -/

/-- A function that is nondecreasing on `[a, b]` is interval integrable between any two points
of `[a, b]`. -/
theorem intervalIntegrable_of_monotoneOn_Icc {s t : ℝ} (hQ : MonotoneOn Q (Icc a b))
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : IntervalIntegrable Q volume s t :=
  (hQ.mono (uIcc_subset_Icc hs ht)).intervalIntegrable

/-- If `Q` is nondecreasing on `[a, b]` and `a ≤ m u ≤ u` on `[a, b]`, the integral of
`Q u - Q (m u)` over a subinterval `[s, t]` of `[a, b]` is nonnegative.  No integrability is
needed. -/
theorem integral_sub_comp_nonneg {s t : ℝ} (hQ : MonotoneOn Q (Icc a b))
    (hm : ∀ u ∈ Icc a b, a ≤ m u ∧ m u ≤ u) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    0 ≤ ∫ u in s..t, (Q u - Q (m u)) := by
  refine intervalIntegral.integral_nonneg hst fun u hu => ?_
  have hu' : u ∈ Icc a b := ⟨hs.trans hu.1, hu.2.trans ht⟩
  exact sub_nonneg.2 (hQ ⟨(hm u hu').1, (hm u hu').2.trans hu'.2⟩ hu' (hm u hu').2)

/-! ### The shift by `δ` -/

/-- For `Q` nondecreasing on `[a, b]` and a shift `δ ≥ 0` with `a + δ ≤ b`, the integral of
`Q u - Q (u - δ)` over `[a + δ, b]` is the integral of `Q` over `[b - δ, b]` minus the integral
of `Q` over `[a, a + δ]`.

Proof sketch.  The points `a`, `a + δ`, `b - δ`, `b` lie in `[a, b]`, so `Q` is interval
integrable between any two of them (`intervalIntegrable_of_monotoneOn_Icc`).  The function
`u ↦ Q (u - δ)` is interval integrable on `[a + δ, b]`: `IntervalIntegrable.comp_sub_right`
applied to `Q` on `[a, b - δ]` (`sub_add_cancel`).  `intervalIntegral.integral_sub` and
`intervalIntegral.integral_comp_sub_right` (`add_sub_cancel_right`) give
`∫ u in (a + δ)..b, Q u - ∫ u in a..(b - δ), Q u`.  Two uses of
`intervalIntegral.integral_add_adjacent_intervals` (through `a + δ`, resp. `b - δ`; the order of
the points does not matter) write `∫ u in a..b, Q u` in two ways; `linarith`. -/
theorem integral_sub_comp_sub_eq (hδ : 0 ≤ δ) (hab : a + δ ≤ b) (hQ : MonotoneOn Q (Icc a b)) :
    ∫ u in (a + δ)..b, (Q u - Q (u - δ)) =
      (∫ u in (b - δ)..b, Q u) - ∫ u in a..(a + δ), Q u := by
  have hA : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have hB : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  have hAd : a + δ ∈ Icc a b := ⟨by linarith, hab⟩
  have hBd : b - δ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hI1 : IntervalIntegrable Q volume (a + δ) b :=
    intervalIntegrable_of_monotoneOn_Icc hQ hAd hB
  have hI2 : IntervalIntegrable (fun u => Q (u - δ)) volume (a + δ) b := by
    simpa [sub_add_cancel] using
      (intervalIntegrable_of_monotoneOn_Icc hQ hA hBd).comp_sub_right δ
  rw [intervalIntegral.integral_sub hI1 hI2,
    intervalIntegral.integral_comp_sub_right (fun u => Q u) δ, add_sub_cancel_right]
  have e1 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_monotoneOn_Icc hQ hA hAd) hI1
  have e2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_monotoneOn_Icc hQ hA hBd)
    (intervalIntegrable_of_monotoneOn_Icc hQ hBd hB)
  linarith

/-- For `Q` nondecreasing on `[a, b]` and `δ ≥ 0` with `a + δ ≤ b`, the integral of `Q` over
`[b - δ, b]` is at most `δ * Q b`.

Proof sketch.  `Q u ≤ Q b` for `u ∈ [b - δ, b] ⊆ [a, b]`.  `intervalIntegral.integral_mono_on`
(`b - δ ≤ b`; `intervalIntegrable_of_monotoneOn_Icc` and `intervalIntegrable_const`) and
`intervalIntegral.integral_const` (`sub_sub_cancel`, `smul_eq_mul`). -/
theorem integral_le_mul_of_monotoneOn (hδ : 0 ≤ δ) (hab : a + δ ≤ b)
    (hQ : MonotoneOn Q (Icc a b)) : ∫ u in (b - δ)..b, Q u ≤ δ * Q b := by
  have hB : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  have hBd : b - δ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have h := intervalIntegral.integral_mono_on (by linarith : b - δ ≤ b)
    (intervalIntegrable_of_monotoneOn_Icc hQ hBd hB) (intervalIntegrable_const (c := Q b))
    (fun u hu => hQ ⟨hBd.1.trans hu.1, hu.2⟩ hB hu.2)
  rwa [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h

/-- For `Q` nondecreasing on `[a, b]` and a shift `δ ≥ 0` with `a + δ ≤ b`, the integral of
`Q u - Q (u - δ)` over `[a + δ, b]` is at most `δ * Q b` minus the integral of `Q` over
`[a, a + δ]`. -/
theorem integral_sub_comp_sub_le (hδ : 0 ≤ δ) (hab : a + δ ≤ b) (hQ : MonotoneOn Q (Icc a b)) :
    ∫ u in (a + δ)..b, (Q u - Q (u - δ)) ≤ δ * Q b - ∫ u in a..(a + δ), Q u := by
  rw [integral_sub_comp_sub_eq hδ hab hQ]
  linarith [integral_le_mul_of_monotoneOn hδ hab hQ]

/-! ### Lowering the argument -/

/-- The bound for an interval of length at most `δ`: if `Q` is nondecreasing on `[a, b]`,
`b ≤ a + δ` and `a ≤ m u ≤ u` on `[a, b]`, the integral of `Q u - Q (m u)` over `[a, b]` is at
most `δ * (Q b - Q a)`.

Proof sketch.  For `u ∈ [a, b]`: `Q a ≤ Q (m u)` and `Q u ≤ Q b`, so the integrand is at most
`Q b - Q a`, which is nonnegative.  `intervalIntegral.integral_mono_on` (the integrand is
integrable as the difference of `intervalIntegrable_of_monotoneOn_Icc` and `hQm`; the constant by
`intervalIntegrable_const`) and `intervalIntegral.integral_const` give the bound
`(b - a) * (Q b - Q a)` (`smul_eq_mul`), at most `δ * (Q b - Q a)` by
`mul_le_mul_of_nonneg_right`. -/
theorem integral_sub_comp_le_of_le_add (hab : a ≤ b) (hbδ : b ≤ a + δ)
    (hQ : MonotoneOn Q (Icc a b)) (hm : ∀ u ∈ Icc a b, a ≤ m u ∧ m u ≤ u)
    (hQm : IntervalIntegrable (fun u => Q (m u)) volume a b) :
    ∫ u in a..b, (Q u - Q (m u)) ≤ δ * (Q b - Q a) := by
  have hA : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hB : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have h := intervalIntegral.integral_mono_on hab
    ((intervalIntegrable_of_monotoneOn_Icc hQ hA hB).sub hQm)
    (intervalIntegrable_const (c := Q b - Q a)) (fun u hu => by
      have h1 := hQ hA ⟨(hm u hu).1, (hm u hu).2.trans hu.2⟩ (hm u hu).1
      have h2 := hQ hu hB hu.2
      linarith)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  have hQab : 0 ≤ Q b - Q a := sub_nonneg.2 (hQ hA hB hab)
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hQab)

/-- The first cell: if `Q` is nondecreasing on `[a, b]`, `0 ≤ δ`, `a + δ ≤ b` and
`a ≤ m u ≤ u` on `[a, b]`, the integral of `Q u - Q (m u)` over `[a, a + δ]` is at most the
integral of `Q` over `[a, a + δ]` minus `δ * Q a`.

Proof sketch.  For `u ∈ [a, a + δ] ⊆ [a, b]`: `Q a ≤ Q (m u)`, so the integrand is at most
`Q u - Q a`.  `intervalIntegral.integral_mono_on` (`a ≤ a + δ`; the left side is integrable as
the difference of `intervalIntegrable_of_monotoneOn_Icc` and `hQm.mono_set`, the right side as a
difference with `intervalIntegrable_const`), then `intervalIntegral.integral_sub` and
`intervalIntegral.integral_const` (`add_sub_cancel_left`, `smul_eq_mul`). -/
theorem integral_sub_comp_le_integral_sub_mul (hδ : 0 ≤ δ) (hab : a + δ ≤ b)
    (hQ : MonotoneOn Q (Icc a b)) (hm : ∀ u ∈ Icc a b, a ≤ m u ∧ m u ≤ u)
    (hQm : IntervalIntegrable (fun u => Q (m u)) volume a b) :
    ∫ u in a..(a + δ), (Q u - Q (m u)) ≤ (∫ u in a..(a + δ), Q u) - δ * Q a := by
  have hA : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have hAd : a + δ ∈ Icc a b := ⟨by linarith, hab⟩
  have hQm' : IntervalIntegrable (fun u => Q (m u)) volume a (a + δ) :=
    hQm.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc le_rfl hab)
  have hQi := intervalIntegrable_of_monotoneOn_Icc hQ hA hAd
  have h := intervalIntegral.integral_mono_on (by linarith : a ≤ a + δ) (hQi.sub hQm')
    (hQi.sub (intervalIntegrable_const (c := Q a))) (fun u hu => by
      have hu' : u ∈ Icc a b := ⟨hu.1, hu.2.trans hab⟩
      have h1 := hQ hA ⟨(hm u hu').1, (hm u hu').2.trans hu'.2⟩ (hm u hu').1
      linarith)
  rwa [intervalIntegral.integral_sub hQi intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at h

/-- Beyond the first cell: if `Q` is nondecreasing on `[a, b]`, `0 ≤ δ`, `a + δ ≤ b`, and
`a ≤ m u ≤ u`, `u - δ ≤ m u` on `[a, b]`, the integral of `Q u - Q (m u)` over `[a + δ, b]` is
at most the integral of `Q u - Q (u - δ)`.

Proof sketch.  For `u ∈ [a + δ, b]` the points `u - δ` and `m u` lie in `[a, b]` and
`u - δ ≤ m u`, so `Q (u - δ) ≤ Q (m u)`.  `intervalIntegral.integral_mono_on` (`a + δ ≤ b`): the
left side is integrable as the difference of `intervalIntegrable_of_monotoneOn_Icc` and
`hQm.mono_set`; on the right, `u ↦ Q (u - δ)` is integrable on `[a + δ, b]` by
`IntervalIntegrable.comp_sub_right` applied to `Q` on `[a, b - δ]` (`sub_add_cancel`). -/
theorem integral_sub_comp_le_integral_sub_shift (hδ : 0 ≤ δ) (hab : a + δ ≤ b)
    (hQ : MonotoneOn Q (Icc a b)) (hm : ∀ u ∈ Icc a b, a ≤ m u ∧ m u ≤ u ∧ u - δ ≤ m u)
    (hQm : IntervalIntegrable (fun u => Q (m u)) volume a b) :
    ∫ u in (a + δ)..b, (Q u - Q (m u)) ≤ ∫ u in (a + δ)..b, (Q u - Q (u - δ)) := by
  have hA : a ∈ Icc a b := ⟨le_rfl, by linarith⟩
  have hB : b ∈ Icc a b := ⟨by linarith, le_rfl⟩
  have hAd : a + δ ∈ Icc a b := ⟨by linarith, hab⟩
  have hBd : b - δ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hQi := intervalIntegrable_of_monotoneOn_Icc hQ hAd hB
  have hQm' : IntervalIntegrable (fun u => Q (m u)) volume (a + δ) b :=
    hQm.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) le_rfl)
  have hI2 : IntervalIntegrable (fun u => Q (u - δ)) volume (a + δ) b := by
    simpa [sub_add_cancel] using
      (intervalIntegrable_of_monotoneOn_Icc hQ hA hBd).comp_sub_right δ
  refine intervalIntegral.integral_mono_on hab (hQi.sub hQm') (hQi.sub hI2) fun u hu => ?_
  have hu' : u ∈ Icc a b := ⟨by linarith [hu.1], hu.2⟩
  have hs : u - δ ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h1 := hQ hs ⟨(hm u hu').1, (hm u hu').2.1.trans hu'.2⟩ (hm u hu').2.2
  linarith

/-- Let `Q` be nondecreasing on `[a, b]` and let `m` satisfy `a ≤ m u ≤ u` and `u - δ ≤ m u` on
`[a, b]`.  Then the integral of `Q u - Q (m u)` over `[a, b]` is at most `δ * (Q b - Q a)`.

If `b ≤ a + δ` this is `integral_sub_comp_le_of_le_add`.  Otherwise the integral is split at
`a + δ`: the part over `[a, a + δ]` is at most `∫ u in a..(a + δ), Q u - δ * Q a`
(`integral_sub_comp_le_integral_sub_mul`), and the part over `[a + δ, b]` is at most
`δ * Q b - ∫ u in a..(a + δ), Q u` (`integral_sub_comp_le_integral_sub_shift`,
`integral_sub_comp_sub_le`). -/
theorem integral_sub_comp_le_of_monotoneOn (hab : a ≤ b) (hδ : 0 ≤ δ)
    (hQ : MonotoneOn Q (Icc a b)) (hm : ∀ u ∈ Icc a b, a ≤ m u ∧ m u ≤ u ∧ u - δ ≤ m u)
    (hQm : IntervalIntegrable (fun u => Q (m u)) volume a b) :
    ∫ u in a..b, (Q u - Q (m u)) ≤ δ * (Q b - Q a) := by
  have hm' : ∀ u ∈ Icc a b, a ≤ m u ∧ m u ≤ u := fun u hu => ⟨(hm u hu).1, (hm u hu).2.1⟩
  rcases le_total b (a + δ) with h | h
  · exact integral_sub_comp_le_of_le_add hab h hQ hm' hQm
  · have ha : a ∈ Icc a b := left_mem_Icc.2 hab
    have hb : b ∈ Icc a b := right_mem_Icc.2 hab
    have hc : a + δ ∈ Icc a b := ⟨le_add_of_nonneg_right hδ, h⟩
    have hint : ∀ {s t : ℝ}, s ∈ Icc a b → t ∈ Icc a b →
        IntervalIntegrable (fun u => Q u - Q (m u)) volume s t := fun hs ht =>
      (intervalIntegrable_of_monotoneOn_Icc hQ hs ht).sub
        (hQm.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hs ht))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint ha hc) (hint hc hb)]
    have h1 := integral_sub_comp_le_integral_sub_mul hδ h hQ hm' hQm
    have h2 := integral_sub_comp_le_integral_sub_shift hδ h hQ hm hQm
    have h3 := integral_sub_comp_sub_le hδ h hQ
    linarith [mul_sub δ (Q b) (Q a)]

/-- Under the hypotheses of `integral_sub_comp_le_of_monotoneOn`, the primitives of `Q ∘ m` and
of `Q` from `a` differ by at most `δ * (Q b - Q a)` at every point of `[a, b]`.

The difference of the two primitives at `t` is minus the integral of `Q u - Q (m u)` over
`[a, t]`.  That integral is nonnegative, and so is the integral over `[t, b]`
(`integral_sub_comp_nonneg`); their sum, the integral over `[a, b]`, is at most
`δ * (Q b - Q a)` by `integral_sub_comp_le_of_monotoneOn`. -/
theorem abs_integral_comp_sub_integral_le {t : ℝ} (hδ : 0 ≤ δ) (hQ : MonotoneOn Q (Icc a b))
    (hm : ∀ u ∈ Icc a b, a ≤ m u ∧ m u ≤ u ∧ u - δ ≤ m u)
    (hQm : IntervalIntegrable (fun u => Q (m u)) volume a b) (ht : t ∈ Icc a b) :
    |(∫ u in a..t, Q (m u)) - ∫ u in a..t, Q u| ≤ δ * (Q b - Q a) := by
  have hab : a ≤ b := ht.1.trans ht.2
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb : b ∈ Icc a b := right_mem_Icc.2 hab
  have hm' : ∀ u ∈ Icc a b, a ≤ m u ∧ m u ≤ u := fun u hu => ⟨(hm u hu).1, (hm u hu).2.1⟩
  have hmi : ∀ {s t : ℝ}, s ∈ Icc a b → t ∈ Icc a b →
      IntervalIntegrable (fun u => Q (m u)) volume s t := fun hs ht =>
    hQm.mono_set (by rw [uIcc_of_le hab]; exact uIcc_subset_Icc hs ht)
  have e : (∫ u in a..t, Q (m u)) - ∫ u in a..t, Q u = -∫ u in a..t, (Q u - Q (m u)) := by
    rw [intervalIntegral.integral_sub (intervalIntegrable_of_monotoneOn_Icc hQ ha ht)
      (hmi ha ht)]
    ring
  have h0 := integral_sub_comp_nonneg hQ hm' le_rfl ht.1 ht.2
  have h1 := integral_sub_comp_nonneg hQ hm' ht.1 ht.2 le_rfl
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_of_monotoneOn_Icc hQ ha ht).sub (hmi ha ht))
    ((intervalIntegrable_of_monotoneOn_Icc hQ ht hb).sub (hmi ht hb))
  have h3 := integral_sub_comp_le_of_monotoneOn hab hδ hQ hm hQm
  rw [e, abs_neg, abs_of_nonneg h0]
  linarith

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

/-- Sanity check: the lower bound on the whole interval, for a map with `a ≤ m u ≤ u`. -/
example (hab : a ≤ b) (hQ : MonotoneOn Q (Icc a b)) (hm : ∀ u ∈ Icc a b, a ≤ m u ∧ m u ≤ u) :
    0 ≤ ∫ u in a..b, (Q u - Q (m u)) :=
  integral_sub_comp_nonneg hQ hm le_rfl hab le_rfl

end Auctions
