/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.IntegratingFactor

/-!
# The solution of a singular linear differential equation as an average

For `s` continuous and nonnegative on `(0, w]` whose integrating factor `L(y | w)` tends to `0`
as `y → 0` (that is, `s` is not integrable at `0`) and `φ` continuous on `[0, w]`, the function
`factorAverage s φ x = ∫ y in 0..x, φ y * (s y * integratingFactor s x y)`
is the average of `φ` against the distribution function `L(· | x) = integratingFactor s x` on
`[0, x]`.  It solves `b' = (φ - b) * s` on `(0, w)`, and it is the first-price equilibrium
strategy `∫ v(y, y) dL(y | x)` of Milgrom and Weber when `s` is the diagonal reverse hazard
rate and `φ y = v y y`.

The calculus is done through the quotient form `factorAverage s φ x = B x / L(x | w)` with
`B x = ∫ y in 0..x, φ y * (s y * L(y | w))` (`factorAverage_eq_div`), whose numerator and
denominator are differentiated separately.

## Main statements

* `Auctions.hasDerivAt_factorAverage`: the differential equation, on the open interval.
* `Auctions.factorAverage_le`, `Auctions.factorAverage_lt`, `Auctions.le_factorAverage`: for
  monotone `φ` the average lies between `φ 0` and `φ x`.
* `Auctions.continuousOn_factorAverage`, `Auctions.monotoneOn_factorAverage`,
  `Auctions.strictMonoOn_factorAverage`: on the closed interval, when `φ 0 = 0`.
-/

open Set MeasureTheory intervalIntegral Filter Topology

namespace Auctions

/-- The average of `φ` against the distribution function `integratingFactor s x` on `[0, x]`:
`∫ y in 0..x, φ y * (s y * integratingFactor s x y)`. -/
noncomputable def factorAverage (s φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..x, φ y * (s y * integratingFactor s x y)

/-- The numerator `B x = ∫ y in 0..x, φ y * (s y * L(y | w))` of the quotient form of
`factorAverage`. -/
noncomputable def factorPrimitive (s φ : ℝ → ℝ) (w x : ℝ) : ℝ :=
  ∫ y in (0:ℝ)..x, φ y * (s y * integratingFactor s w y)

variable {w : ℝ} {s φ : ℝ → ℝ}

@[simp] theorem factorAverage_zero (s φ : ℝ → ℝ) : factorAverage s φ 0 = 0 := by
  simp [factorAverage]

/-- `φ` times the density of the integrating factor is interval integrable on `[0, x]`
(`IntegrableOn.continuousOn_mul_of_subset`). -/
theorem intervalIntegrable_mul_factor (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t)
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0))
    (hφ : ContinuousOn φ (Icc 0 w)) {x : ℝ} (hx : x ∈ Icc 0 w) :
    IntervalIntegrable (fun y => φ y * (s y * integratingFactor s w y)) volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.1]
  have h1 : IntegrableOn (fun y => s y * integratingFactor s w y) (Ioc 0 x) :=
    (integrableOn_mul_integratingFactor hw hs hs0 hlim).mono_set (Ioc_subset_Ioc_right hx.2)
  exact IntegrableOn.continuousOn_mul_of_subset (hφ.mono (Icc_subset_Icc_right hx.2)) h1
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self

/-- The derivative of the numerator `B` at `x ∈ (0, w)` is `φ x * (s x * L(x | w))`. -/
theorem hasDerivAt_factorPrimitive (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t)
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0))
    (hφ : ContinuousOn φ (Icc 0 w)) {x : ℝ} (hx : x ∈ Ioo 0 w) :
    HasDerivAt (factorPrimitive s φ w) (φ x * (s x * integratingFactor s w x)) x := by
  have hco : ContinuousOn (fun y => φ y * (s y * integratingFactor s w y)) (Ioo 0 w) :=
    (hφ.mono Ioo_subset_Icc_self).mul
      ((hs.mono Ioo_subset_Ioc_self).mul ((continuousOn_integratingFactor hs).mono
          Ioo_subset_Ioc_self))
  exact integral_hasDerivAt_right
    (intervalIntegrable_mul_factor hw hs hs0 hlim hφ (Ioo_subset_Icc_self hx))
    (hco.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hco.continuousAt (Ioo_mem_nhds hx.1 hx.2))

/-- The quotient form: `factorAverage s φ x = B x / L(x | w)` for `x ∈ (0, w]`
(`integratingFactor_eq_div` under the integral). -/
theorem factorAverage_eq_div (hs : ContinuousOn s (Ioc 0 w)) {x : ℝ} (hx : x ∈ Ioc 0 w) :
    factorAverage s φ x = factorPrimitive s φ w x / integratingFactor s w x := by
  rw [factorAverage, factorPrimitive, div_eq_mul_inv, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr_ae' (Eventually.of_forall fun y hy => ?_)
    (Eventually.of_forall fun y hy => absurd hy.1 (not_lt.2 (hy.2.trans hx.1.le)))
  rw [integratingFactor_eq_div hs ⟨hy.1, hy.2.trans hx.2⟩ hx]
  ring

/-- The differential equation `b' = (φ - b) * s` on `(0, w)`: quotient rule on the quotient form
(`HasDerivAt.div`, `hasDerivAt_factorPrimitive`, `hasDerivAt_integratingFactor`). -/
theorem hasDerivAt_factorAverage (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t)
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0))
    (hφ : ContinuousOn φ (Icc 0 w)) {x : ℝ} (hx : x ∈ Ioo 0 w) :
    HasDerivAt (factorAverage s φ) ((φ x - factorAverage s φ x) * s x) x := by
  have hL : integratingFactor s w x ≠ 0 := (integratingFactor_pos s w x).ne'
  have h := (hasDerivAt_factorPrimitive hw hs hs0 hlim hφ hx).div (hasDerivAt_integratingFactor hs
      hx) hL
  have e : (φ x * (s x * integratingFactor s w x) * integratingFactor s w x
      - factorPrimitive s φ w x * (s x * integratingFactor s w x)) / integratingFactor s w x ^ 2
      = (φ x - factorAverage s φ x) * s x := by
    rw [factorAverage_eq_div hs (Ioo_subset_Ioc_self hx)]; field_simp
  rw [← e]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  exact factorAverage_eq_div hs (Ioo_subset_Ioc_self hz)

/-- For monotone `φ` the average is at most `φ x`: `B x ≤ φ x * ∫ y in 0..x, s y * L(y | w)
= φ x * L(x | w)` (`intervalIntegral.integral_mono_on_of_le_Ioo`,
`integral_mul_integratingFactor`). -/
theorem factorAverage_le (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t)
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0)) (hφ : ContinuousOn φ (Icc 0 w))
    (hmono : MonotoneOn φ (Icc 0 w)) {x : ℝ} (hx : x ∈ Ioc 0 w) : factorAverage s φ x ≤ φ x := by
  have hxI : x ∈ Icc 0 w := Ioc_subset_Icc_self hx
  have hL : 0 < integratingFactor s w x := Real.exp_pos _
  rw [factorAverage_eq_div hs hx, div_le_iff₀ hL,
    ← integral_mul_integratingFactor hw hs hs0 hlim hx,
    ← intervalIntegral.integral_const_mul]
  refine integral_mono_on_of_le_Ioo hx.1.le (intervalIntegrable_mul_factor hw hs hs0 hlim hφ hxI) ?_
      ?_
  · exact (intervalIntegrable_mul_factor hw hs hs0 hlim (φ := fun _ => φ x) continuousOn_const hxI)
  · intro y hy
    have hy' : y ∈ Ioc 0 w := ⟨hy.1, hy.2.le.trans hx.2⟩
    have : 0 ≤ s y * integratingFactor s w y :=
      mul_nonneg (hs0 y hy') (Real.exp_pos _).le
    exact mul_le_mul_of_nonneg_right (hmono (Ioc_subset_Icc_self hy') hxI hy.2.le) this

/-- For strictly monotone `φ` the average is below `φ x` (as `factorAverage_le`, with
`intervalIntegral_pos_of_pos_on`). -/
theorem factorAverage_lt (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 < s t)
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0)) (hφ : ContinuousOn φ (Icc 0 w))
    (hmono : StrictMonoOn φ (Icc 0 w)) {x : ℝ} (hx : x ∈ Ioc 0 w) : factorAverage s φ x < φ x := by
  have hxI : x ∈ Icc 0 w := Ioc_subset_Icc_self hx
  have hs0' : ∀ t ∈ Ioc 0 w, 0 ≤ s t := fun t ht => (hs0 t ht).le
  have hL : 0 < integratingFactor s w x := Real.exp_pos _
  rw [factorAverage_eq_div hs hx, div_lt_iff₀ hL,
    ← integral_mul_integratingFactor hw hs hs0' hlim hx,
    ← intervalIntegral.integral_const_mul, ← sub_pos, factorPrimitive, ←
        intervalIntegral.integral_sub
      ((intervalIntegrable_mul_factor hw hs hs0' hlim (φ := fun _ => φ x) continuousOn_const hxI))
      (intervalIntegrable_mul_factor hw hs hs0' hlim hφ hxI)]
  refine intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_mul_factor hw hs hs0' hlim (φ := fun _ => φ x) continuousOn_const hxI).sub
      (intervalIntegrable_mul_factor hw hs hs0' hlim hφ hxI)) (fun y hy => ?_) hx.1
  have hy' : y ∈ Ioc 0 w := ⟨hy.1, hy.2.le.trans hx.2⟩
  have h1 : 0 < s y * integratingFactor s w y :=
    mul_pos (hs0 y hy') (Real.exp_pos _)
  have h2 : φ y < φ x := hmono (Ioc_subset_Icc_self hy') hxI hy.2
  nlinarith

/-- For monotone `φ` the average is at least `φ 0`.  Proof: as `factorAverage_le` with the
inequality reversed: `φ 0 * L(x | w) = ∫ y in 0..x, φ 0 * (s y * L(y | w)) ≤ B x`
(`factorAverage_eq_div`, `le_div_iff₀`, `integral_mul_integratingFactor`,
`intervalIntegral.integral_mono_on_of_le_Ioo`). -/
theorem le_factorAverage (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t)
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0)) (hφ : ContinuousOn φ (Icc 0 w))
    (hmono : MonotoneOn φ (Icc 0 w)) {x : ℝ} (hx : x ∈ Ioc 0 w) : φ 0 ≤ factorAverage s φ x := by
  have hxI : x ∈ Icc 0 w := Ioc_subset_Icc_self hx
  have hL : 0 < integratingFactor s w x := Real.exp_pos _
  rw [factorAverage_eq_div hs hx, le_div_iff₀ hL,
    ← integral_mul_integratingFactor hw hs hs0 hlim hx,
    ← intervalIntegral.integral_const_mul]
  refine integral_mono_on_of_le_Ioo hx.1.le
    (intervalIntegrable_mul_factor hw hs hs0 hlim (φ := fun _ => φ 0) continuousOn_const hxI)
    (intervalIntegrable_mul_factor hw hs hs0 hlim hφ hxI) fun y hy => ?_
  have hy' : y ∈ Ioc 0 w := ⟨hy.1, hy.2.le.trans hx.2⟩
  exact mul_le_mul_of_nonneg_right (hmono ⟨le_rfl, hw.le⟩ (Ioc_subset_Icc_self hy') hy.1.le)
    (mul_nonneg (hs0 y hy') (Real.exp_pos _).le)

/-- The numerator `B` is continuous on `[0, w]`.  Proof: its integrand is integrable on
`(0, w]` (`intervalIntegrable_mul_factor` at `x = w`), so
`intervalIntegral.continuousOn_primitive_interval` applies (`uIcc_of_le`,
`intervalIntegrable_iff_integrableOn_Icc_of_le` or `IntervalIntegrable.def'`). -/
theorem continuousOn_factorPrimitive (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t)
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0)) (hφ : ContinuousOn φ (Icc 0 w)) :
    ContinuousOn (factorPrimitive s φ w) (Icc 0 w) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_mul_factor hw hs hs0 hlim hφ (right_mem_Icc.2 hw.le))
    (left_mem_uIcc (a := (0:ℝ)) (b := w))
  rwa [uIcc_of_le hw.le] at h

/-- The average is continuous on `(0, w]`.  Proof: there it equals `B / L(· | w)`
(`factorAverage_eq_div`, `ContinuousOn.congr`), a quotient of continuous functions with
positive denominator (`continuousOn_factorPrimitive`, `continuousOn_integratingFactor`,
`ContinuousOn.div`, `integratingFactor_pos`). -/
theorem continuousOn_factorAverage_Ioc (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t)
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0)) (hφ : ContinuousOn φ (Icc 0 w)) :
    ContinuousOn (factorAverage s φ) (Ioc 0 w) := by
  refine (((continuousOn_factorPrimitive hw hs hs0 hlim hφ).mono Ioc_subset_Icc_self).div
    (continuousOn_integratingFactor hs) fun x _ => (integratingFactor_pos s w x).ne').congr ?_
  intro x hx
  exact factorAverage_eq_div hs hx

/-- If `φ` is monotone with `φ 0 = 0`, the average tends to `0 = factorAverage s φ 0` at `0`
within `[0, w]`.  Proof: squeeze `φ 0 ≤ factorAverage s φ x ≤ φ x` on `(0, w]`
(`le_factorAverage`, `factorAverage_le`), `φ x → φ 0 = 0` by continuity of `φ` within `[0, w]`
at `0`; the value at `0` itself is `factorAverage_zero`
(`tendsto_of_tendsto_of_tendsto_of_le_of_le'`, `eventually_nhdsWithin_of_forall`, splitting
`x = 0` from `x ∈ (0, w]`). -/
theorem continuousWithinAt_factorAverage_zero (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t)
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0)) (hφ : ContinuousOn φ (Icc 0 w))
    (hmono : MonotoneOn φ (Icc 0 w)) (hφ0 : φ 0 = 0) :
    ContinuousWithinAt (factorAverage s φ) (Icc 0 w) 0 := by
  have hφc : Tendsto φ (𝓝[Icc 0 w] 0) (𝓝 0) := by
    have h := hφ 0 (left_mem_Icc.2 hw.le)
    rwa [ContinuousWithinAt, hφ0] at h
  rw [ContinuousWithinAt, factorAverage_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hφc ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp
    · rw [← hφ0]; exact le_factorAverage hw hs hs0 hlim hφ hmono ⟨hx0, hx.2⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · simp [hφ0]
    · exact factorAverage_le hw hs hs0 hlim hφ hmono ⟨hx0, hx.2⟩

/-- If `φ` is monotone with `φ 0 = 0`, the average is continuous on `[0, w]`.  Proof: at `0` by
`continuousWithinAt_factorAverage_zero`; at `x ∈ (0, w]` by `continuousOn_factorAverage_Ioc`,
since `(0, w]` is a neighbourhood of `x` within `[0, w]`
(`ContinuousWithinAt.mono_of_mem_nhdsWithin`, as in `continuousOn_integratingFactorExt`). -/
theorem continuousOn_factorAverage (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t)
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0)) (hφ : ContinuousOn φ (Icc 0 w))
    (hmono : MonotoneOn φ (Icc 0 w)) (hφ0 : φ 0 = 0) :
    ContinuousOn (factorAverage s φ) (Icc 0 w) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · exact continuousWithinAt_factorAverage_zero hw hs hs0 hlim hφ hmono hφ0
  · exact (continuousOn_factorAverage_Ioc hw hs hs0 hlim hφ x ⟨hx0, hx.2⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, hx0, fun y hy => ⟨hy.1, hy.2.2⟩⟩)

/-- If `φ` is monotone with `φ 0 = 0`, the average is monotone on `[0, w]`.  Proof:
`monotoneOn_of_hasDerivWithinAt_nonneg` on `Icc 0 w` (`convex_Icc`, `interior_Icc`) with
`continuousOn_factorAverage`, the derivative `(φ x - b x) * s x` of `hasDerivAt_factorAverage`,
which is nonnegative by `factorAverage_le` and `0 ≤ s x`. -/
theorem monotoneOn_factorAverage (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 ≤ s t)
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0)) (hφ : ContinuousOn φ (Icc 0 w))
    (hmono : MonotoneOn φ (Icc 0 w)) (hφ0 : φ 0 = 0) :
    MonotoneOn (factorAverage s φ) (Icc 0 w) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w)
    (continuousOn_factorAverage hw hs hs0 hlim hφ hmono hφ0)
    (f' := fun x => (φ x - factorAverage s φ x) * s x) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Icc] at hx ⊢
    exact (hasDerivAt_factorAverage hw hs hs0 hlim hφ hx).hasDerivWithinAt
  · rw [interior_Icc] at hx
    exact mul_nonneg
      (sub_nonneg.2 (factorAverage_le hw hs hs0 hlim hφ hmono (Ioo_subset_Ioc_self hx)))
      (hs0 x (Ioo_subset_Ioc_self hx))

/-- If `φ` is strictly monotone with `φ 0 = 0`, the average is strictly monotone on `[0, w]`.
Proof: `strictMonoOn_of_hasDerivWithinAt_pos` with `continuousOn_factorAverage` and the
derivative `(φ x - b x) * s x > 0` (`factorAverage_lt`, `0 < s x`). -/
theorem strictMonoOn_factorAverage (hw : 0 < w) (hs : ContinuousOn s (Ioc 0 w))
    (hs0 : ∀ t ∈ Ioc 0 w, 0 < s t)
    (hlim : Tendsto (integratingFactor s w) (𝓝[>] 0) (𝓝 0)) (hφ : ContinuousOn φ (Icc 0 w))
    (hmono : StrictMonoOn φ (Icc 0 w)) (hφ0 : φ 0 = 0) :
    StrictMonoOn (factorAverage s φ) (Icc 0 w) := by
  have hs0' : ∀ t ∈ Ioc 0 w, 0 ≤ s t := fun t ht => (hs0 t ht).le
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 w)
    (continuousOn_factorAverage hw hs hs0' hlim hφ hmono.monotoneOn hφ0)
    (f' := fun x => (φ x - factorAverage s φ x) * s x) (fun x hx => ?_) (fun x hx => ?_)
  · rw [interior_Icc] at hx ⊢
    exact (hasDerivAt_factorAverage hw hs hs0' hlim hφ hx).hasDerivWithinAt
  · rw [interior_Icc] at hx
    exact mul_pos
      (sub_pos.2 (factorAverage_lt hw hs hs0 hlim hφ hmono (Ioo_subset_Ioc_self hx)))
      (hs0 x (Ioo_subset_Ioc_self hx))

end Auctions
