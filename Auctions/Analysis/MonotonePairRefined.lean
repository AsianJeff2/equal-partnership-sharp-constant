/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.MonotonePair
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A monotone and an antitone function on an interval: the refined end bounds

In the setting of `MonotonePair a b X Y M`, with `V z = ∫ u in a..z, X u * Y u` and `J = V b`:
if `V z ≤ J - M` then `∫ u in z..b, Y u ≥ ((J - V z) ^ 2 + M ^ 2) / (2 * M)`, and if `M ≤ V z`
then `∫ u in a..z, X u ≥ (V z ^ 2 + M ^ 2) / (2 * M)`.  When `3 * M ≤ 2 * J` these bounds
improve the weighted bounds near the two ends by the term `M * (J - M - V) ^ 2 / 2`.

## Main statements

* `MonotonePair.right_ge_of_cum_le`, `MonotonePair.left_ge_of_le_cum`.
* `refined_weight_mul_sub_le`: the arithmetic of the refined weight.
* `MonotonePair.lowEnd_refined_weight_le`, `MonotonePair.highEnd_refined_weight_le`.
-/

open MeasureTheory Set

namespace Auctions

/-- The weight of the refined end bounds: for `0 < M ≤ J` and `0 ≤ v`,
`(M ^ 3 + (J - M) * (M ^ 2 + M * v + v ^ 2) + M * (J - M - v) ^ 2 / 2) * (M - v)
  ≤ M ^ 3 * (((J - v) ^ 2 + M ^ 2) / (2 * M))`; the difference of the two sides is
`(J - M) * v ^ 3 + M * v * (J - M - v) ^ 2 / 2`. -/
theorem refined_weight_mul_sub_le {J M v : ℝ} (hM : 0 < M) (hMJ : M ≤ J) (hv0 : 0 ≤ v) :
    (M ^ 3 + (J - M) * (M ^ 2 + M * v + v ^ 2) + M * (J - M - v) ^ 2 / 2) * (M - v) ≤
      M ^ 3 * (((J - v) ^ 2 + M ^ 2) / (2 * M)) := by
  have e : M ^ 3 * (((J - v) ^ 2 + M ^ 2) / (2 * M)) = M ^ 2 * ((J - v) ^ 2 + M ^ 2) / 2 := by
    field_simp
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.2 hMJ) (pow_nonneg hv0 3),
    mul_nonneg (mul_nonneg hM.le hv0) (sq_nonneg (J - M - v))]

namespace MonotonePair

variable {a b M : ℝ} {X Y : ℝ → ℝ} (h : MonotonePair a b X Y M)

include h

/-- On a subinterval `[z, z₀]` of `[a, b]`,
`((J - V z) ^ 2 - (J - V z₀) ^ 2) / 2 ≤ M * ∫ u in z..z₀, Y u`.

Proof sketch.  For `w ∈ Ioo z z₀ ⊆ Ioo a b`: `h.bound` and `0 ≤ Y w * ∫ u in a..w, X u` give
`X w * ∫ u in w..b, Y u ≤ M`; with `h.sub_cum_le_right`, `(J - V w) * X w ≤ M`, hence
`(J - V w) * (X w * Y w) ≤ M * Y w`.  Integrate over `z..z₀`
(`intervalIntegral.integral_mono_ae_restrict`; the end points are null).  The left integral is
`integral_comp_primitive_mul` with `φ v = J - v`, `Φ v = -(J - v) ^ 2 / 2`
(`h.measurable_mul`, `h.intervalIntegrable_mul`, `h.countable_not_continuousAt`); the right one
is `intervalIntegral.integral_const_mul`. -/
theorem integral_right_ge {z z₀ : ℝ} (hz : a ≤ z) (hzz : z ≤ z₀) (hz₀ : z₀ ≤ b) :
    ((cum X Y a b - cum X Y a z) ^ 2 - (cum X Y a b - cum X Y a z₀) ^ 2) / 2 ≤
      M * ∫ u in z..z₀, Y u := by
  have hcont : Continuous fun w => cum X Y a w :=
    intervalIntegral.continuous_primitive h.intervalIntegrable_mul a
  have hpt : ∀ w ∈ Ioo z z₀,
      (cum X Y a b - cum X Y a w) * (X w * Y w) ≤ M * Y w := by
    intro w hw
    have hw' : w ∈ Ioo a b := ⟨lt_of_le_of_lt hz hw.1, lt_of_lt_of_le hw.2 hz₀⟩
    have hwc := Ioo_subset_Icc_self hw'
    have hX := h.X_mem w hw'
    have hY := h.Y_mem w hw'
    have h0 : 0 ≤ cum X Y a w := (h.cum_mem hwc).1
    have hA : 0 ≤ Y w * ∫ u in a..w, X u :=
      mul_nonneg hY.1 (h0.trans (h.cum_le_left hwc))
    have hB := mul_le_mul_of_nonneg_left (h.sub_cum_le_right hwc) hX.1
    have hb := h.bound w hw'
    have h1 : (cum X Y a b - cum X Y a w) * X w ≤ M := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hY.1
    calc (cum X Y a b - cum X Y a w) * (X w * Y w)
        = (cum X Y a b - cum X Y a w) * X w * Y w := by ring
      _ ≤ M * Y w := h2
  have hint : IntervalIntegrable
      (fun w => (cum X Y a b - cum X Y a w) * (X w * Y w)) volume z z₀ :=
    (h.intervalIntegrable_mul z z₀).continuousOn_mul
      ((continuous_const.sub hcont).continuousOn)
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hzz hint
    ((h.anti.intervalIntegrable (a := z) (b := z₀)).const_mul M) hpt
  have hsub := integral_comp_primitive_mul (a := a) h.measurable_mul h.intervalIntegrable_mul
    h.countable_not_continuousAt (Φ := fun v => -(cum X Y a b - v) ^ 2 / 2)
    (φ := fun v => cum X Y a b - v)
    (fun x => by
      have := HasDerivAt.div_const
        (HasDerivAt.neg (HasDerivAt.pow (HasDerivAt.const_sub (cum X Y a b) (hasDerivAt_id x)) 2))
        (2 : ℝ)
      convert this using 1
      · funext v; simp
      · simp)
    (continuous_const.sub continuous_id) hzz
  rw [intervalIntegral.integral_const_mul] at hmono
  simp only [cum] at hmono hsub ⊢
  linarith

/-- If `V z ≤ J - M` then `∫ u in z..b, Y u ≥ ((J - V z) ^ 2 + M ^ 2) / (2 * M)`.

Proof sketch.  `exists_primitive_eq` gives `z₀ ∈ Icc z b` with `V z₀ = J - M`
(`J - M ≤ J` as `0 < M`).  `integral_right_ge` on `[z, z₀]` gives
`((J - V z) ^ 2 - M ^ 2) / 2 ≤ M * ∫ u in z..z₀, Y u`, and `h.sub_cum_le_right` at `z₀` gives
`M ≤ ∫ u in z₀..b, Y u`.  Add the two integrals
(`intervalIntegral.integral_add_adjacent_intervals`, `h.anti.intervalIntegrable`) and divide by
`2 * M` (`div_le_iff₀`). -/
theorem right_ge_of_cum_le {z : ℝ} (hz : z ∈ Icc a b) (hM : 0 < M)
    (hv : cum X Y a z ≤ cum X Y a b - M) :
    ((cum X Y a b - cum X Y a z) ^ 2 + M ^ 2) / (2 * M) ≤ ∫ u in z..b, Y u := by
  obtain ⟨z₀, hz₀, hV⟩ := exists_primitive_eq (a := a) (b := b) (z₀ := z)
    h.intervalIntegrable_mul hz.2 (v := cum X Y a b - M) hv (by
      show cum X Y a b - M ≤ cum X Y a b
      linarith)
  have hV' : cum X Y a z₀ = cum X Y a b - M := hV
  have h1 := h.integral_right_ge hz.1 hz₀.1 hz₀.2
  have h2 := h.sub_cum_le_right ⟨hz.1.trans hz₀.1, hz₀.2⟩
  rw [hV'] at h1 h2
  have hsplit : (∫ u in z..z₀, Y u) + (∫ u in z₀..b, Y u) = ∫ u in z..b, Y u :=
    intervalIntegral.integral_add_adjacent_intervals h.anti.intervalIntegrable
      h.anti.intervalIntegrable
  have h3 := mul_le_mul_of_nonneg_left h2 hM.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- On a subinterval `[z₀, z]` of `[a, b]`,
`(V z ^ 2 - V z₀ ^ 2) / 2 ≤ M * ∫ u in z₀..z, X u`.

Proof sketch.  As `integral_right_ge`: for `w ∈ Ioo z₀ z`, `h.bound` and `h.cum_le_left` give
`V w * Y w ≤ M`, hence `V w * (X w * Y w) ≤ M * X w`; integrate, with
`integral_comp_primitive_mul` for `φ v = v`, `Φ v = v ^ 2 / 2`. -/
theorem integral_left_ge {z₀ z : ℝ} (hz₀ : a ≤ z₀) (hzz : z₀ ≤ z) (hz : z ≤ b) :
    (cum X Y a z ^ 2 - cum X Y a z₀ ^ 2) / 2 ≤ M * ∫ u in z₀..z, X u := by
  have hcont : Continuous fun w => cum X Y a w :=
    intervalIntegral.continuous_primitive h.intervalIntegrable_mul a
  have hpt : ∀ w ∈ Ioo z₀ z, cum X Y a w * (X w * Y w) ≤ M * X w := by
    intro w hw
    have hw' : w ∈ Ioo a b := ⟨lt_of_le_of_lt hz₀ hw.1, lt_of_lt_of_le hw.2 hz⟩
    have hwc := Ioo_subset_Icc_self hw'
    have hX := h.X_mem w hw'
    have hY := h.Y_mem w hw'
    have hJ : 0 ≤ cum X Y a b - cum X Y a w := sub_nonneg.2 (h.cum_mem hwc).2
    have hB : 0 ≤ X w * ∫ u in w..b, Y u :=
      mul_nonneg hX.1 (hJ.trans (h.sub_cum_le_right hwc))
    have hA := mul_le_mul_of_nonneg_left (h.cum_le_left hwc) hY.1
    have hb := h.bound w hw'
    have h1 : cum X Y a w * Y w ≤ M := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hX.1
    calc cum X Y a w * (X w * Y w) = cum X Y a w * Y w * X w := by ring
      _ ≤ M * X w := h2
  have hint : IntervalIntegrable (fun w => cum X Y a w * (X w * Y w)) volume z₀ z :=
    (h.intervalIntegrable_mul z₀ z).continuousOn_mul hcont.continuousOn
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo hzz hint
    ((h.mono.intervalIntegrable (a := z₀) (b := z)).const_mul M) hpt
  have hsub := integral_comp_primitive_mul (a := a) h.measurable_mul h.intervalIntegrable_mul
    h.countable_not_continuousAt (Φ := fun v => v ^ 2 / 2) (φ := fun v => v)
    (fun x => by
      have := HasDerivAt.div_const (HasDerivAt.pow (hasDerivAt_id x) 2) (2 : ℝ)
      convert this using 1
      · funext v; simp
      · simp)
    continuous_id hzz
  rw [intervalIntegral.integral_const_mul] at hmono
  simp only [cum] at hmono hsub ⊢
  linarith

/-- If `M ≤ V z` then `∫ u in a..z, X u ≥ (V z ^ 2 + M ^ 2) / (2 * M)`.

Proof sketch.  `exists_primitive_eq` on `[a, z]` gives `z₀ ∈ Icc a z` with `V z₀ = M`
(`V a = 0 ≤ M`).  `integral_left_ge` on `[z₀, z]` and `h.cum_le_left` at `z₀`
(`M ≤ ∫ u in a..z₀, X u`); add the two integrals and divide by `2 * M`. -/
theorem left_ge_of_le_cum {z : ℝ} (hz : z ∈ Icc a b) (hM : 0 < M) (hv : M ≤ cum X Y a z) :
    (cum X Y a z ^ 2 + M ^ 2) / (2 * M) ≤ ∫ u in a..z, X u := by
  obtain ⟨z₀, hz₀, hV⟩ := exists_primitive_eq (a := a) (b := z) (z₀ := a)
    h.intervalIntegrable_mul hz.1 (v := M) (by simp [hM.le]) hv
  have hV' : cum X Y a z₀ = M := hV
  have h1 := h.integral_left_ge hz₀.1 hz₀.2 hz.2
  have h2 := h.cum_le_left ⟨hz₀.1, hz₀.2.trans hz.2⟩
  rw [hV'] at h1 h2
  have hsplit : (∫ u in a..z₀, X u) + (∫ u in z₀..z, X u) = ∫ u in a..z, X u :=
    intervalIntegral.integral_add_adjacent_intervals h.mono.intervalIntegrable
      h.mono.intervalIntegrable
  have h3 := mul_le_mul_of_nonneg_left h2 hM.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- The refined weighted bound near the lower end, for `3 * M ≤ 2 * J`: if `V z ≤ M / 2` then
`(M ^ 3 + (J - M) * (M ^ 2 + M * V + V ^ 2) + M * (J - M - V) ^ 2 / 2) * (X * Y) ≤ M ^ 3`.

Proof.  `weight_mul_le` with `v = V z`, `x = X z`, `y = Y z`, `A = ∫ u in a..z, X u`,
`B = ∫ u in z..b, Y u` and `B₀ = ((J - v) ^ 2 + M ^ 2) / (2 * M)`, a lower bound for `B` by
`right_ge_of_cum_le` (`v ≤ M / 2 ≤ J - M`); the weight condition is
`refined_weight_mul_sub_le`. -/
theorem lowEnd_refined_weight_le {z : ℝ} (hz : z ∈ Ioo a b) (hM : 0 < M)
    (h32 : 3 * M ≤ 2 * cum X Y a b) (hv : cum X Y a z ≤ M / 2) :
    (M ^ 3 + (cum X Y a b - M) * (M ^ 2 + M * cum X Y a z + cum X Y a z ^ 2) +
        M * (cum X Y a b - M - cum X Y a z) ^ 2 / 2) * (X z * Y z) ≤ M ^ 3 := by
  have hzc := Ioo_subset_Icc_self hz
  have hv0 := (h.cum_mem hzc).1
  have hB := h.right_ge_of_cum_le hzc hM (by linarith)
  exact weight_mul_le hM hv0 hv (h.X_mem z hz) (h.Y_mem z hz) (h.cum_le_left hzc) hB
    (h.bound z hz) (refined_weight_mul_sub_le hM (by linarith) hv0)

/-- The refined weighted bound near the upper end, for `3 * M ≤ 2 * J`: if `J - M / 2 ≤ V z`
then `(M ^ 3 + (J - M) * (M ^ 2 + M * (J - V) + (J - V) ^ 2) + M * (V - M) ^ 2 / 2) * (X * Y)
≤ M ^ 3`.

Proof.  `weight_mul_le` with `v = J - V z ≤ M / 2`, the roles of `X` and `Y` exchanged,
`A = ∫ u in z..b, Y u`, `B = ∫ u in a..z, X u` and `B₀ = (V z ^ 2 + M ^ 2) / (2 * M)`, a lower
bound for `B` by `left_ge_of_le_cum` (`M ≤ J - M / 2 ≤ V z`); the weight condition is
`refined_weight_mul_sub_le` at `v = J - V z`, where `J - M - v = V z - M`. -/
theorem highEnd_refined_weight_le {z : ℝ} (hz : z ∈ Ioo a b) (hM : 0 < M)
    (h32 : 3 * M ≤ 2 * cum X Y a b) (hv : cum X Y a b - M / 2 ≤ cum X Y a z) :
    (M ^ 3 + (cum X Y a b - M) *
        (M ^ 2 + M * (cum X Y a b - cum X Y a z) + (cum X Y a b - cum X Y a z) ^ 2) +
        M * (cum X Y a z - M) ^ 2 / 2) * (X z * Y z) ≤ M ^ 3 := by
  have hzc := Ioo_subset_Icc_self hz
  have hb : X z * (∫ u in z..b, Y u) + Y z * (∫ u in a..z, X u) ≤ M := by
    linarith [h.bound z hz]
  have hw0 : 0 ≤ cum X Y a b - cum X Y a z := sub_nonneg.2 (h.cum_mem hzc).2
  have hB := h.left_ge_of_le_cum hzc hM (by linarith)
  have hW := refined_weight_mul_sub_le (J := cum X Y a b) (v := cum X Y a b - cum X Y a z) hM
    (by linarith) hw0
  have e : cum X Y a b - M - (cum X Y a b - cum X Y a z) = cum X Y a z - M := by ring
  rw [e, sub_sub_cancel] at hW
  have key := weight_mul_le hM hw0 (by linarith) (h.Y_mem z hz) (h.X_mem z hz)
    (h.sub_cum_le_right hzc) hB hb hW
  rwa [mul_comm (Y z) (X z)] at key

end MonotonePair

/-- Sanity check: the two forms of the refined lower bound agree. -/
example {J v M : ℝ} (hM : M ≠ 0) :
    ((J - v) ^ 2 + M ^ 2) / (2 * M) = (J - v) + (J - M - v) ^ 2 / (2 * M) := by
  field_simp
  ring

end Auctions
