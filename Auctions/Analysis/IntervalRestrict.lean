/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Interval integrals of bounded functions and of functions carried by a subinterval

Three elementary facts about Lebesgue interval integrals of real functions.

## Main statements

* `Auctions.intervalIntegrable_of_abs_le`: a measurable function that is bounded in absolute
  value is interval integrable on every interval.
* `Auctions.intervalIntegral_ite_mem_Ioc`: for `c ≤ p ≤ q ≤ d`, the integral over `c..d` of the
  function equal to `f` on `(p, q]` and to `0` elsewhere is `∫ z in p..q, f z`.
* `Auctions.intervalIntegral_eq_of_eq_on_Ioo`: for `c ≤ p ≤ q ≤ d`, a function that vanishes on
  `(c, p)` and on `(q, d)` and agrees with `f` on `(p, q)` has integral `∫ z in p..q, f z` over
  `c..d`.

No integrability assumption is needed in the last two statements.
-/

open MeasureTheory Set

namespace Auctions

/-- A measurable real function that is bounded in absolute value is interval integrable on every
interval. -/
theorem intervalIntegrable_of_abs_le {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) (u v : ℝ) : IntervalIntegrable f volume u v :=
  intervalIntegrable_iff.2 <|
    Measure.integrableOn_of_bounded (measure_Ioc_lt_top (a := min u v) (b := max u v)).ne
      hf.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
        simpa [Real.norm_eq_abs] using hC z)

/-- For `c ≤ p ≤ q ≤ d`, the integral over `c..d` of the function equal to `f` on `(p, q]` and
to `0` elsewhere is the integral of `f` over `p..q`. -/
theorem intervalIntegral_ite_mem_Ioc (f : ℝ → ℝ) {c p q d : ℝ} (hcp : c ≤ p) (hpq : p ≤ q)
    (hqd : q ≤ d) :
    ∫ z in c..d, (if p < z ∧ z ≤ q then f z else 0) = ∫ z in p..q, f z := by
  have h : (fun z => if p < z ∧ z ≤ q then f z else 0) = (Ioc p q).indicator f := by
    funext z
    simp [indicator_apply, mem_Ioc]
  rw [intervalIntegral.integral_of_le (hcp.trans (hpq.trans hqd)),
    intervalIntegral.integral_of_le hpq, h, setIntegral_indicator measurableSet_Ioc,
    Ioc_inter_Ioc, sup_of_le_right hcp, inf_of_le_right hqd]

/-- For `c ≤ p ≤ q ≤ d`, a function that vanishes on `(c, p)` and on `(q, d)` and agrees with
`f` on `(p, q)` has the integral `∫ z in p..q, f z` over `c..d`. -/
theorem intervalIntegral_eq_of_eq_on_Ioo {g f : ℝ → ℝ} {c p q d : ℝ} (hcp : c ≤ p)
    (hpq : p ≤ q) (hqd : q ≤ d) (hlow : ∀ z ∈ Ioo c p, g z = 0)
    (hmid : ∀ z ∈ Ioo p q, g z = f z) (hhigh : ∀ z ∈ Ioo q d, g z = 0) :
    ∫ z in c..d, g z = ∫ z in p..q, f z := by
  rw [← intervalIntegral_ite_mem_Ioc f hcp hpq hqd]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ z ∂(volume : Measure ℝ), z ∉ ({p, q, d} : Set ℝ) :=
    (Set.toFinite {p, q, d}).countable.ae_notMem volume
  filter_upwards [hne] with z hz hzcd
  rw [uIoc_of_le (hcp.trans (hpq.trans hqd))] at hzcd
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
  rcases lt_or_gt_of_ne hz.1 with h1 | h1
  · have : ¬(p < z ∧ z ≤ q) := fun h => absurd h.1 (not_lt.2 h1.le)
    simp [hlow z ⟨hzcd.1, h1⟩, this]
  rcases lt_or_gt_of_ne hz.2.1 with h2 | h2
  · have : p < z ∧ z ≤ q := ⟨h1, h2.le⟩
    simp [hmid z ⟨h1, h2⟩, this]
  · have : ¬(p < z ∧ z ≤ q) := fun h => absurd h.2 (not_le.2 h2)
    simp [hhigh z ⟨h2, lt_of_le_of_ne hzcd.2 hz.2.2⟩, this]

/-- Sanity check: the indicator of `(0, 1]` has integral `1` over `-1..2`. -/
example : ∫ z in (-1 : ℝ)..2, (if 0 < z ∧ z ≤ 1 then (1 : ℝ) else 0) = 1 := by
  rw [intervalIntegral_ite_mem_Ioc (fun _ => (1 : ℝ)) (by norm_num) zero_le_one (by norm_num)]
  simp

end Auctions
