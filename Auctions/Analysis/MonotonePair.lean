/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.PrimitiveSubst

/-!
# A monotone and an antitone function on an interval: pointwise bounds

`MonotonePair a b X Y M` collects the data of the scalar inequality behind the lower bound
`7/8` at equal shares: `a < b`, `X` is nondecreasing on `ℝ`, `Y` is nonincreasing on `ℝ`, both
take values in `[0, 1]` on `(a, b)`, and
`Y z * ∫ u in a..z, X u + X z * ∫ u in z..b, Y u ≤ M` at every `z ∈ (a, b)`.  With `V z = ∫ u in a..z, X u * Y u` (`MonotonePair.cum`) and `J = V b`, this file
proves the pointwise consequences used later: `V z * Y z + (J - V z) * X z ≤ M`,
`4 * V z * (J - V z) * (X z * Y z) ≤ M ^ 2`, and the two weighted bounds near the ends.

## Main definitions

* `MonotonePair`, `MonotonePair.cum`.

## Main statements

* `MonotonePair.cum_mul_add_le`, `MonotonePair.four_mul_cum_mul_le`.
* `weight_mul_le`, `plain_weight_mul_sub_le`: the arithmetic of the end bounds.
* `MonotonePair.lowEnd_weight_le`, `MonotonePair.highEnd_weight_le`.
-/

open MeasureTheory Set

namespace Auctions

/-- The arithmetic behind the weighted end bounds.  Let `0 < M`, `0 ≤ v ≤ M / 2`,
`x, y ∈ [0, 1]`, `v ≤ A`, `B₀ ≤ B` and `y * A + x * B ≤ M`.  If the weight `W` satisfies
`W * (M - v) ≤ M ^ 3 * B₀`, then `W * (x * y) ≤ M ^ 3`.

Proof sketch.  `y * v + x * B₀ ≤ M`, so `B₀ * (x * y) ≤ M * y - v * y ^ 2 ≤ M - v`, the last
step because `(1 - y) * (M - v * (1 + y)) ≥ 0` (`v * (1 + y) ≤ 2 * v ≤ M`).  Hence
`W * (M - v) * (x * y) ≤ M ^ 3 * B₀ * (x * y) ≤ M ^ 3 * (M - v)`, and `M - v > 0`. -/
theorem weight_mul_le {M v x y A B B₀ W : ℝ} (hM : 0 < M) (hv0 : 0 ≤ v) (hv : v ≤ M / 2)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hA : v ≤ A) (hB : B₀ ≤ B)
    (hb : y * A + x * B ≤ M) (hW : W * (M - v) ≤ M ^ 3 * B₀) : W * (x * y) ≤ M ^ 3 := by
  have hxy : 0 ≤ x * y := mul_nonneg hx.1 hy.1
  have h1 : y * v + x * B₀ ≤ M := by
    nlinarith [mul_le_mul_of_nonneg_left hA hy.1, mul_le_mul_of_nonneg_left hB hx.1]
  have h2 : B₀ * (x * y) ≤ M - v := by
    have h3 : x * B₀ * y ≤ (M - y * v) * y := mul_le_mul_of_nonneg_right (by linarith) hy.1
    have h4 : 0 ≤ (1 - y) * (M - v * (1 + y)) :=
      mul_nonneg (by linarith [hy.2]) (by nlinarith [mul_le_mul_of_nonneg_left hy.2 hv0])
    nlinarith
  have hMv : 0 < M - v := by linarith
  have h5 : W * (M - v) * (x * y) ≤ M ^ 3 * (M - v) :=
    calc W * (M - v) * (x * y) ≤ M ^ 3 * B₀ * (x * y) := mul_le_mul_of_nonneg_right hW hxy
      _ = M ^ 3 * (B₀ * (x * y)) := by ring
      _ ≤ M ^ 3 * (M - v) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h6 : W * (x * y) * (M - v) ≤ M ^ 3 * (M - v) := by linarith
  exact le_of_mul_le_mul_right h6 hMv

/-- The weight of the end bounds: for `M ≤ J` and `0 ≤ v`,
`(M ^ 3 + (J - M) * (M ^ 2 + M * v + v ^ 2)) * (M - v) ≤ M ^ 3 * (J - v)`; the difference of
the two sides is `(J - M) * v ^ 3`. -/
theorem plain_weight_mul_sub_le {J M v : ℝ} (hMJ : M ≤ J) (hv0 : 0 ≤ v) :
    (M ^ 3 + (J - M) * (M ^ 2 + M * v + v ^ 2)) * (M - v) ≤ M ^ 3 * (J - v) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hMJ) (pow_nonneg hv0 3)]

/-- The data of the scalar inequality: `a < b`, a function `X` nondecreasing on `ℝ` and a
function `Y` nonincreasing on `ℝ`, both with values in `[0, 1]` on `(a, b)`, and a bound `M` for
`Y z * ∫ u in a..z, X u + X z * ∫ u in z..b, Y u` at every `z ∈ (a, b)`. -/
structure MonotonePair (a b : ℝ) (X Y : ℝ → ℝ) (M : ℝ) : Prop where
  lt : a < b
  mono : Monotone X
  anti : Antitone Y
  X_mem : ∀ z ∈ Ioo a b, X z ∈ Icc (0 : ℝ) 1
  Y_mem : ∀ z ∈ Ioo a b, Y z ∈ Icc (0 : ℝ) 1
  bound : ∀ z ∈ Ioo a b, Y z * (∫ u in a..z, X u) + X z * (∫ u in z..b, Y u) ≤ M

namespace MonotonePair

/-- The cumulative product `V z = ∫ u in a..z, X u * Y u`. -/
noncomputable def cum (X Y : ℝ → ℝ) (a z : ℝ) : ℝ :=
  ∫ u in a..z, X u * Y u

variable {a b M : ℝ} {X Y : ℝ → ℝ} (h : MonotonePair a b X Y M)

include h

theorem measurable_mul : Measurable fun z => X z * Y z :=
  h.mono.measurable.mul h.anti.measurable

/-- The product is interval integrable on every interval.

Proof sketch.  `h.mono.intervalIntegrable` and `h.anti.intervalIntegrable`; a monotone function
is bounded on `uIcc u v` by its values at the end points, so `IntervalIntegrable.mul_bdd` (or
`IntervalIntegrable.bdd_mul`) applies with `h.anti.measurable.aestronglyMeasurable`. -/
theorem intervalIntegrable_mul (u v : ℝ) :
    IntervalIntegrable (fun z => X z * Y z) volume u v := by
  have hX : IntervalIntegrable X volume u v := h.mono.intervalIntegrable
  rw [intervalIntegrable_iff] at hX ⊢
  refine hX.mul_bdd (c := |Y u| + |Y v|) h.anti.measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Filter.Eventually.of_forall fun x hx => ?_)
  have hx' := uIoc_subset_uIcc hx
  rw [Real.norm_eq_abs, abs_le]
  have h1 := le_abs_self (Y u)
  have h2 := neg_abs_le (Y u)
  have h3 := le_abs_self (Y v)
  have h4 := neg_abs_le (Y v)
  have h5 := abs_nonneg (Y u)
  have h6 := abs_nonneg (Y v)
  rcases le_total u v with huv | huv
  · rw [uIcc_of_le huv] at hx'
    have := h.anti hx'.1
    have := h.anti hx'.2
    constructor <;> linarith
  · rw [uIcc_of_ge huv] at hx'
    have := h.anti hx'.1
    have := h.anti hx'.2
    constructor <;> linarith

theorem countable_not_continuousAt :
    {z | ¬ContinuousAt (fun u => X u * Y u) z}.Countable :=
  countable_not_continuousAt_mul h.mono h.anti

/-- On `[a, b]` the cumulative product lies between `0` and its value at `b`.

Proof sketch.  `monotoneOn_primitive h.intervalIntegrable_mul` (the product is nonnegative on
`Ioo a b` by `h.X_mem`, `h.Y_mem`, `mul_nonneg`) between `a`, `z` and `b`;
`cum X Y a a = 0` by `intervalIntegral.integral_same`. -/
theorem cum_mem {z : ℝ} (hz : z ∈ Icc a b) : cum X Y a z ∈ Icc 0 (cum X Y a b) := by
  have hmono := monotoneOn_primitive (g := fun u => X u * Y u) h.intervalIntegrable_mul
    (fun u hu => mul_nonneg (h.X_mem u hu).1 (h.Y_mem u hu).1)
  have ha : a ∈ Icc a b := left_mem_Icc.2 h.lt.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 h.lt.le
  have h0 := hmono ha hz hz.1
  have h1 := hmono hz hb hz.2
  simp only [intervalIntegral.integral_same] at h0
  exact ⟨h0, h1⟩

/-- The cumulative product is at most the integral of `X`, because `Y ≤ 1`.

Proof sketch.  `intervalIntegral.integral_mono_ae_restrict hz.1` (or
`integral_mono_on_of_le_Ioo`) with `h.intervalIntegrable_mul a z` and
`h.mono.intervalIntegrable`: for `u ∈ Ioo a z ⊆ Ioo a b`,
`X u * Y u ≤ X u * 1` (`mul_le_mul_of_nonneg_left (h.Y_mem u _).2 (h.X_mem u _).1`); the end
points are null. -/
theorem cum_le_left {z : ℝ} (hz : z ∈ Icc a b) : cum X Y a z ≤ ∫ u in a..z, X u := by
  refine intervalIntegral.integral_mono_on_of_le_Ioo hz.1 (h.intervalIntegrable_mul a z)
    h.mono.intervalIntegrable fun u hu => ?_
  have hu' : u ∈ Ioo a b := ⟨hu.1, hu.2.trans_le hz.2⟩
  simpa using mul_le_mul_of_nonneg_left (h.Y_mem u hu').2 (h.X_mem u hu').1

/-- The rest of the cumulative product is at most the integral of `Y` over `[z, b]`, because
`X ≤ 1`.

Proof sketch.  `cum X Y a b - cum X Y a z = ∫ u in z..b, X u * Y u`
(`intervalIntegral.integral_interval_sub_left`), then as `cum_le_left` with
`X u * Y u ≤ 1 * Y u` on `Ioo z b`. -/
theorem sub_cum_le_right {z : ℝ} (hz : z ∈ Icc a b) :
    cum X Y a b - cum X Y a z ≤ ∫ u in z..b, Y u := by
  unfold cum
  rw [intervalIntegral.integral_interval_sub_left (h.intervalIntegrable_mul a b)
    (h.intervalIntegrable_mul a z)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo hz.2 (h.intervalIntegrable_mul z b)
    h.anti.intervalIntegrable fun u hu => ?_
  have hu' : u ∈ Ioo a b := ⟨hz.1.trans_lt hu.1, hu.2⟩
  simpa using mul_le_mul_of_nonneg_right (h.X_mem u hu').2 (h.Y_mem u hu').1

/-- The basic pointwise constraint `V z * Y z + (J - V z) * X z ≤ M`. -/
theorem cum_mul_add_le {z : ℝ} (hz : z ∈ Ioo a b) :
    cum X Y a z * Y z + (cum X Y a b - cum X Y a z) * X z ≤ M := by
  have hA := h.cum_le_left (Ioo_subset_Icc_self hz)
  have hB := h.sub_cum_le_right (Ioo_subset_Icc_self hz)
  have h1 := mul_le_mul_of_nonneg_left hA (h.Y_mem z hz).1
  have h2 := mul_le_mul_of_nonneg_left hB (h.X_mem z hz).1
  have h3 := h.bound z hz
  linarith

/-- The bound is nonnegative.

Proof sketch.  At the midpoint `z = (a + b) / 2 ∈ Ioo a b`, `cum_mul_add_le` bounds a sum of two
products of nonnegative numbers (`h.cum_mem`, `h.X_mem`, `h.Y_mem`, `mul_nonneg`). -/
theorem M_nonneg : 0 ≤ M := by
  have hz : (a + b) / 2 ∈ Ioo a b := ⟨by linarith [h.lt], by linarith [h.lt]⟩
  have hc := h.cum_mem (Ioo_subset_Icc_self hz)
  have := h.cum_mul_add_le hz
  nlinarith [mul_nonneg hc.1 (h.Y_mem _ hz).1,
    mul_nonneg (sub_nonneg.2 hc.2) (h.X_mem _ hz).1]

/-- The middle bound `4 * V * (J - V) * (X * Y) ≤ M ^ 2`.

Proof sketch.  With `p = V z * Y z ≥ 0` and `q = (J - V z) * X z ≥ 0`, `cum_mul_add_le` gives
`p + q ≤ M`, so `(p + q) ^ 2 ≤ M ^ 2` (`pow_le_pow_left₀`), and `4 * p * q ≤ (p + q) ^ 2`
(`nlinarith [sq_nonneg (p - q)]`); the left side is `4 * p * q` by `ring`. -/
theorem four_mul_cum_mul_le {z : ℝ} (hz : z ∈ Ioo a b) :
    4 * cum X Y a z * (cum X Y a b - cum X Y a z) * (X z * Y z) ≤ M ^ 2 := by
  have hc := h.cum_mem (Ioo_subset_Icc_self hz)
  have hp : 0 ≤ cum X Y a z * Y z := mul_nonneg hc.1 (h.Y_mem z hz).1
  have hq : 0 ≤ (cum X Y a b - cum X Y a z) * X z :=
    mul_nonneg (sub_nonneg.2 hc.2) (h.X_mem z hz).1
  have hpq := h.cum_mul_add_le hz
  have hsq : (cum X Y a z * Y z + (cum X Y a b - cum X Y a z) * X z) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (add_nonneg hp hq) hpq 2
  have h4 : 4 * (cum X Y a z * Y z) * ((cum X Y a b - cum X Y a z) * X z) ≤
      (cum X Y a z * Y z + (cum X Y a b - cum X Y a z) * X z) ^ 2 := by
    nlinarith [sq_nonneg (cum X Y a z * Y z - (cum X Y a b - cum X Y a z) * X z)]
  calc 4 * cum X Y a z * (cum X Y a b - cum X Y a z) * (X z * Y z)
      = 4 * (cum X Y a z * Y z) * ((cum X Y a b - cum X Y a z) * X z) := by ring
    _ ≤ M ^ 2 := h4.trans hsq

/-- The weighted bound near the lower end: if `V z ≤ M / 2` then
`(M ^ 3 + (J - M) * (M ^ 2 + M * V + V ^ 2)) * (X * Y) ≤ M ^ 3`.

Proof.  `weight_mul_le` with `v = V z`, `x = X z`, `y = Y z`, `A = ∫ u in a..z, X u`,
`B = ∫ u in z..b, Y u` and `B₀ = J - V z` (`cum_le_left`, `sub_cum_le_right`, `h.bound`); the
weight condition is `plain_weight_mul_sub_le`. -/
theorem lowEnd_weight_le {z : ℝ} (hz : z ∈ Ioo a b) (hM : 0 < M) (hMJ : M ≤ cum X Y a b)
    (hv : cum X Y a z ≤ M / 2) :
    (M ^ 3 + (cum X Y a b - M) * (M ^ 2 + M * cum X Y a z + cum X Y a z ^ 2)) * (X z * Y z) ≤
      M ^ 3 :=
  have hzc := Ioo_subset_Icc_self hz
  weight_mul_le hM (h.cum_mem hzc).1 hv (h.X_mem z hz) (h.Y_mem z hz) (h.cum_le_left hzc)
    (h.sub_cum_le_right hzc) (h.bound z hz) (plain_weight_mul_sub_le hMJ (h.cum_mem hzc).1)

/-- The weighted bound near the upper end: if `J - M / 2 ≤ V z` then
`(M ^ 3 + (J - M) * (M ^ 2 + M * (J - V) + (J - V) ^ 2)) * (X * Y) ≤ M ^ 3`.

Proof.  `weight_mul_le` with `v = J - V z ≤ M / 2`, the roles of `X` and `Y` exchanged,
`A = ∫ u in z..b, Y u`, `B = ∫ u in a..z, X u` and `B₀ = V z = J - v`; the weight condition is
`plain_weight_mul_sub_le`. -/
theorem highEnd_weight_le {z : ℝ} (hz : z ∈ Ioo a b) (hM : 0 < M) (hMJ : M ≤ cum X Y a b)
    (hv : cum X Y a b - M / 2 ≤ cum X Y a z) :
    (M ^ 3 + (cum X Y a b - M) *
        (M ^ 2 + M * (cum X Y a b - cum X Y a z) + (cum X Y a b - cum X Y a z) ^ 2)) *
      (X z * Y z) ≤ M ^ 3 := by
  have hzc := Ioo_subset_Icc_self hz
  have hb : X z * (∫ u in z..b, Y u) + Y z * (∫ u in a..z, X u) ≤ M := by
    linarith [h.bound z hz]
  have hw0 : 0 ≤ cum X Y a b - cum X Y a z := sub_nonneg.2 (h.cum_mem hzc).2
  have hW := plain_weight_mul_sub_le (v := cum X Y a b - cum X Y a z) hMJ hw0
  rw [sub_sub_cancel] at hW
  have key := weight_mul_le hM hw0 (by linarith) (h.Y_mem z hz) (h.X_mem z hz)
    (h.sub_cum_le_right hzc) (h.cum_le_left hzc) hb hW
  rwa [mul_comm (Y z) (X z)] at key

end MonotonePair

/-- Sanity check: the constant functions `1` on `(0, 1)` form a `MonotonePair` with the bound
`1`, the value of `z + (1 - z)`. -/
example : MonotonePair 0 1 (fun _ => 1) (fun _ => 1) 1 where
  lt := zero_lt_one
  mono := monotone_const
  anti := antitone_const
  X_mem _ _ := ⟨zero_le_one, le_rfl⟩
  Y_mem _ _ := ⟨zero_le_one, le_rfl⟩
  bound z _ := by simp

end Auctions
