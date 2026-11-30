/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone

/-!
# Substitution along the primitive of a function with countably many discontinuities

Let `g : ℝ → ℝ` be measurable, interval integrable on every interval and continuous outside a
countable set, and let `V z = ∫ u in a..z, g u`.  If `Φ` has the continuous derivative `φ`, then
`∫ z in z₁..z₂, φ (V z) * g z = Φ (V z₂) - Φ (V z₁)`.  The product of a monotone and an antitone
function is such a `g`.  No continuity of `g` is assumed, so the usual change of variables for
continuously differentiable substitutions does not apply; the proof uses the fundamental
theorem of calculus with countably many exceptional points.

## Main statements

* `Auctions.integral_comp_primitive_mul`.
* `Auctions.monotoneOn_primitive`, `Auctions.exists_primitive_eq`.
* `Auctions.countable_not_continuousAt_mul`.
-/

open MeasureTheory Set

namespace Auctions

variable {g : ℝ → ℝ} {a b : ℝ}

/-- **Substitution along a primitive.**

Proof sketch.  Put `V z = ∫ u in a..z, g u`; it is continuous
(`intervalIntegral.continuous_primitive hg a`).  At a point `z` of continuity of `g`,
`HasDerivAt V (g z) z` (`intervalIntegral.integral_hasDerivAt_right (hg a z)
hgm.stronglyMeasurable.stronglyMeasurableAtFilter`), so
`HasDerivAt (Φ ∘ V) (φ (V z) * g z) z` (`HasDerivAt.comp`).  The integrand is interval integrable
(`IntervalIntegrable.continuousOn_mul` with the continuous `φ ∘ V`).  Apply
`MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le` with the countable set `hc`. -/
theorem integral_comp_primitive_mul (hgm : Measurable g)
    (hg : ∀ u v, IntervalIntegrable g volume u v)
    (hc : {z | ¬ContinuousAt g z}.Countable) {Φ φ : ℝ → ℝ}
    (hΦ : ∀ x, HasDerivAt Φ (φ x) x) (hφ : Continuous φ) {z₁ z₂ : ℝ} (h : z₁ ≤ z₂) :
    ∫ z in z₁..z₂, φ (∫ u in a..z, g u) * g z =
      Φ (∫ u in a..z₂, g u) - Φ (∫ u in a..z₁, g u) := by
  have hV : Continuous (fun z => ∫ u in a..z, g u) := intervalIntegral.continuous_primitive hg a
  have hφV : Continuous (fun z => φ (∫ u in a..z, g u)) := hφ.comp hV
  refine integral_eq_of_hasDerivAt_off_countable_of_le (fun z => Φ (∫ u in a..z, g u))
    (fun z => φ (∫ u in a..z, g u) * g z) h hc ?_ ?_ ?_
  · have hΦc : Continuous Φ := continuous_iff_continuousAt.2 fun x => (hΦ x).continuousAt
    exact (hΦc.comp hV).continuousOn
  · intro z hz
    have hgz : ContinuousAt g z := by
      have := hz.2
      simpa using this
    have hVd : HasDerivAt (fun z => ∫ u in a..z, g u) (g z) z :=
      intervalIntegral.integral_hasDerivAt_right (hg a z)
        hgm.stronglyMeasurable.stronglyMeasurableAtFilter hgz
    exact (hΦ _).comp z hVd
  · exact (hg z₁ z₂).continuousOn_mul hφV.continuousOn

/-- The primitive of a function that is nonnegative on `(a, b)` is monotone on `[a, b]`.

Proof sketch.  For `a ≤ z ≤ z' ≤ b`,
`(∫ u in a..z', g u) - ∫ u in a..z, g u = ∫ u in z..z', g u`
(`intervalIntegral.integral_interval_sub_left`), which is nonnegative by
`intervalIntegral.integral_nonneg_of_ae_restrict`: on `Icc z z'` minus its two end points (a
null set) the integrand is nonnegative since `Ioo z z' ⊆ Ioo a b`. -/
theorem monotoneOn_primitive (hg : ∀ u v, IntervalIntegrable g volume u v)
    (hnn : ∀ z ∈ Ioo a b, 0 ≤ g z) :
    MonotoneOn (fun z => ∫ u in a..z, g u) (Icc a b) := by
  intro z hz z' hz' hzz'
  have hsub : (∫ u in a..z', g u) - ∫ u in a..z, g u = ∫ u in z..z', g u :=
    intervalIntegral.integral_interval_sub_left (hg a z') (hg a z)
  have hnn' : 0 ≤ ∫ u in z..z', g u := by
    rw [intervalIntegral.integral_of_le hzz', setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
    refine setIntegral_nonneg measurableSet_Ioo fun u hu => hnn u ?_
    exact ⟨lt_of_le_of_lt hz.1 hu.1, lt_of_lt_of_le hu.2 hz'.2⟩
  show (∫ u in a..z, g u) ≤ ∫ u in a..z', g u
  linarith

/-- Intermediate values of a primitive.

Proof sketch.  `intermediate_value_Icc hz` applied to the continuous primitive
(`(intervalIntegral.continuous_primitive hg a).continuousOn`) on `[z₀, b]`. -/
theorem exists_primitive_eq (hg : ∀ u v, IntervalIntegrable g volume u v) {z₀ : ℝ}
    (hz : z₀ ≤ b) {v : ℝ} (hv₁ : ∫ u in a..z₀, g u ≤ v) (hv₂ : v ≤ ∫ u in a..b, g u) :
    ∃ z ∈ Icc z₀ b, ∫ u in a..z, g u = v := by
  exact intermediate_value_Icc hz (intervalIntegral.continuous_primitive hg a).continuousOn
    ⟨hv₁, hv₂⟩

/-- The product of a monotone and an antitone function is continuous outside a countable set.

Proof sketch.  If both factors are continuous at `z` so is the product (`ContinuousAt.mul`), so
the set is contained in the union of the two sets of discontinuities, which are countable by
`Monotone.countable_not_continuousAt` and `Antitone.countable_not_continuousAt`
(`Set.Countable.union`, `Set.Countable.mono`). -/
theorem countable_not_continuousAt_mul {X Y : ℝ → ℝ} (hX : Monotone X) (hY : Antitone Y) :
    {z | ¬ContinuousAt (fun u => X u * Y u) z}.Countable := by
  refine (hX.countable_not_continuousAt.union hY.countable_not_continuousAt).mono ?_
  intro z hz
  by_contra h
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact hz (h.1.mul h.2)

/-- Sanity check: for the constant function `1` the primitive from `a` is `z - a`. -/
example (z : ℝ) : ∫ _u in a..z, (1 : ℝ) = z - a := by
  simp

end Auctions
