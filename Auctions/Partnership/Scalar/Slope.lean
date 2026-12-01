/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Overlap

/-!
# The scalar problem: derivatives in `y` on the overlap region

Fix `0 < x < 1` and `k`, write `A = x ^ k`, and regard

`F y = psi A (y ^ k) - DxyOverlap x y k`

as a function of `y`.  This file introduces

`overlapSlope x k y
  = 2 * A - 2 - y ^ (1 - k) + 2 * (1 - x) ^ (1 - k) - 2 * (1 - k) * A * Hint x y k`,

the derivative of `F` with respect to the mass `B = y ^ k`, and proves for `0 < y < 1`

* `F' y = k * y ^ (k - 1) * overlapSlope x k y` (`hasDerivAt_psi_sub_DxyOverlap`);
* `overlapSlope' y = (1 - k) * y ^ (-k) * (2 * A * (1 - y) ^ (-k) - 1)`
  (`hasDerivAt_overlapSlope`);

together with the continuity of `F` on `[0, 1 - x]` and its values at the two ends,
`F 0 = k * (1 - x)` and `F (1 - x) = 2 * (1 - A) * (1 - (1 - x) ^ k)`.  The continuity of
`y ↦ Hint x y k` up to `y = 0` rests on the integrability of the integrand up to the endpoint
`1` (`intervalIntegrable_hintIntegrand_one`).
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

variable {x y k : ℝ}

/-- The derivative of `psi (x ^ k) B - DxyOverlap` with respect to the mass `B = y ^ k`, as a
function of `y`. -/
noncomputable def overlapSlope (x k y : ℝ) : ℝ :=
  2 * x ^ k - 2 - y ^ (1 - k) + 2 * (1 - x) ^ (1 - k) - 2 * (1 - k) * x ^ k * Hint x y k

/-- The difference `psi - DxyOverlap` with the mass `y ^ k` factored out of the terms that
carry it. -/
theorem psi_sub_DxyOverlap_eq (x y k : ℝ) :
    psi (x ^ k) (y ^ k) - DxyOverlap x y k =
      k - k * x - 2 * x ^ k - k * y + 2 * x ^ k * (1 - y) ^ (1 - k)
        + y ^ k * (overlapSlope x k y + y ^ (1 - k)) := by
  unfold psi DxyOverlap overlapSlope
  ring

/-- The derivative of `Hint x · k` at `y`, for `0 < x < 1` and `0 < y < 1`:
`-((1 - y) ^ (-k) * y ^ (-k))`.

Proof sketch.  Let `f t = t ^ (-k) * (1 - t) ^ (-k)`.  `intervalIntegral.integral_hasDerivAt_right`
at the upper limit `1 - y ∈ Ioo 0 1`: interval integrability on `x..(1 - y)` is
`ContinuousOn.intervalIntegrable` (the interval `uIcc x (1 - y)` lies in `Ioo 0 1`,
`continuousOn_hintIntegrand`); `StronglyMeasurableAtFilter` is
`ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo (continuousOn_hintIntegrand k)`; continuity
at `1 - y` is `ContinuousOn.continuousAt` with `Ioo_mem_nhds`.  The value is
`f (1 - y) = (1 - y) ^ (-k) * y ^ (-k)` (`sub_sub_cancel`).  Compose with `s ↦ 1 - s`
(`HasDerivAt.comp` with `(hasDerivAt_id y).const_sub 1`), which multiplies by `-1`. -/
theorem hasDerivAt_Hint (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) (k : ℝ) :
    HasDerivAt (fun s : ℝ => Hint x s k) (-((1 - y) ^ (-k) * y ^ (-k))) y := by
  have hsub : uIcc x (1 - y) ⊆ Ioo 0 1 :=
    Set.ordConnected_Ioo.uIcc_subset ⟨hx, hx1⟩ ⟨by linarith, by linarith⟩
  have hmem : (1 - y) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hint : IntervalIntegrable (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) volume x (1 - y) :=
    ((continuousOn_hintIntegrand k).mono hsub).intervalIntegrable
  have hG := intervalIntegral.integral_hasDerivAt_right hint
    ((continuousOn_hintIntegrand k).stronglyMeasurableAtFilter isOpen_Ioo _ hmem)
    ((continuousOn_hintIntegrand k).continuousAt (Ioo_mem_nhds hmem.1 hmem.2))
  have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub 1
  have h := hG.comp y h1
  rw [sub_sub_cancel] at h
  unfold Hint
  exact h.congr_deriv (by ring)

/-- The derivative of `overlapSlope x k s + s ^ (1 - k)` at `y`, for `0 < x < 1`, `0 < y < 1`:
`2 * (1 - k) * x ^ k * ((1 - y) ^ (-k) * y ^ (-k))`.

Proof sketch.  The function is `s ↦ 2 * x ^ k - 2 + 2 * (1 - x) ^ (1 - k)
- 2 * (1 - k) * x ^ k * Hint x s k` (unfold `overlapSlope`, `ring`/`funext`).  Use
`(hasDerivAt_Hint hx hx1 hy hy1 k).const_mul _` and `HasDerivAt.const_sub`, then
`HasDerivAt.congr_deriv` (or `convert ... using 1`) with `ring`. -/
theorem hasDerivAt_overlapSlope_add (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1)
    (k : ℝ) :
    HasDerivAt (fun s : ℝ => overlapSlope x k s + s ^ (1 - k))
      (2 * (1 - k) * x ^ k * ((1 - y) ^ (-k) * y ^ (-k))) y := by
  have e : (fun s : ℝ => overlapSlope x k s + s ^ (1 - k)) =
      fun s => (2 * x ^ k - 2 + 2 * (1 - x) ^ (1 - k)) - 2 * (1 - k) * x ^ k * Hint x s k := by
    funext s
    unfold overlapSlope
    ring
  rw [e]
  convert ((hasDerivAt_Hint hx hx1 hy hy1 k).const_mul (2 * (1 - k) * x ^ k)).const_sub
    (2 * x ^ k - 2 + 2 * (1 - x) ^ (1 - k)) using 1
  ring

/-- The derivative of `overlapSlope x k` at `y`, for `0 < x < 1` and `0 < y < 1`:
`(1 - k) * y ^ (-k) * (2 * x ^ k * (1 - y) ^ (-k) - 1)`.

Proof sketch.  Subtract from `hasDerivAt_overlapSlope_add` the derivative of `s ↦ s ^ (1 - k)`,
which is `(1 - k) * y ^ (1 - k - 1)` by `Real.hasDerivAt_rpow_const (Or.inl hy.ne')`; rewrite
`1 - k - 1 = -k` and finish with `HasDerivAt.sub`, `add_sub_cancel_right` on the function, and
`ring` on the value. -/
theorem hasDerivAt_overlapSlope (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) (k : ℝ) :
    HasDerivAt (overlapSlope x k) ((1 - k) * y ^ (-k) * (2 * x ^ k * (1 - y) ^ (-k) - 1)) y := by
  have h2 := Real.hasDerivAt_rpow_const (x := y) (p := 1 - k) (Or.inl hy.ne')
  have e : (1 : ℝ) - k - 1 = -k := by ring
  rw [e] at h2
  have h := (hasDerivAt_overlapSlope_add hx hx1 hy hy1 k).sub h2
  convert h using 1
  · funext s
    simp only [Pi.sub_apply]
    ring
  · ring

/-- The derivative of `s ↦ (1 - s) ^ (1 - k)` at `y < 1`, for every real `k`:
`-((1 - k) * (1 - y) ^ (-k))`.

Proof sketch.  `((hasDerivAt_id y).const_sub 1).rpow_const (Or.inl (by linarith : 1 - y ≠ 0))`
(`HasDerivAt.rpow_const`) has derivative `-1 * (1 - k) * (1 - y) ^ (1 - k - 1)`; rewrite
`1 - k - 1 = -k` and close with `HasDerivAt.congr_deriv` (or `convert ... using 1`) and
`ring`. -/
theorem hasDerivAt_one_sub_rpow (hy1 : y < 1) (k : ℝ) :
    HasDerivAt (fun s : ℝ => (1 - s) ^ (1 - k)) (-((1 - k) * (1 - y) ^ (-k))) y := by
  have h := ((hasDerivAt_id y).const_sub 1).rpow_const (p := 1 - k)
    (Or.inl (by simp only [id]; linarith))
  have e : (1 : ℝ) - k - 1 = -k := by ring
  rw [e] at h
  simp only [id] at h
  convert h using 1
  ring

/-- The derivative of `s ↦ psi (x ^ k) (s ^ k) - DxyOverlap x s k` at `y`, for `0 < x < 1` and
`0 < y < 1`: `k * y ^ (k - 1) * overlapSlope x k y`.

Proof sketch.  Rewrite the function with `psi_sub_DxyOverlap_eq`.  Derivatives of the pieces:
`s ↦ k * s` is `k`; `s ↦ (1 - s) ^ (1 - k)` is `-((1 - k) * (1 - y) ^ (-k))`
(`hasDerivAt_one_sub_rpow hy1 k`); `s ↦ s ^ k` is
`k * y ^ (k - 1)` (`Real.hasDerivAt_rpow_const (Or.inl hy.ne')`); the bracket is
`hasDerivAt_overlapSlope_add`.  Product rule (`HasDerivAt.mul`).  The total is
`-k - 2 * x ^ k * (1 - k) * (1 - y) ^ (-k) + k * y ^ (k - 1) * (overlapSlope x k y + y ^ (1 - k))
+ y ^ k * (2 * (1 - k) * x ^ k * ((1 - y) ^ (-k) * y ^ (-k)))`; with
`y ^ k * y ^ (-k) = 1` and `y ^ (k - 1) * y ^ (1 - k) = 1` (`← Real.rpow_add hy`,
`Real.rpow_zero`)
it equals `k * y ^ (k - 1) * overlapSlope x k y` (`linear_combination` with these two facts). -/
theorem hasDerivAt_psi_sub_DxyOverlap (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1)
    (k : ℝ) :
    HasDerivAt (fun s : ℝ => psi (x ^ k) (s ^ k) - DxyOverlap x s k)
      (k * y ^ (k - 1) * overlapSlope x k y) y := by
  have hA := (hasDerivAt_one_sub_rpow hy1 k).const_mul (2 * x ^ k)
  have hl := ((hasDerivAt_id y).const_mul k).const_sub (k - k * x - 2 * x ^ k)
  have hp := Real.hasDerivAt_rpow_const (x := y) (p := k) (Or.inl hy.ne')
  have hb := hasDerivAt_overlapSlope_add hx hx1 hy hy1 k
  have h := (hl.add hA).add (hp.mul hb)
  have e1 : y ^ (k - 1) * y ^ (1 - k) = 1 := by
    rw [← Real.rpow_add hy]
    norm_num
  have e2 : y ^ k * y ^ (-k) = 1 := by
    rw [← Real.rpow_add hy]
    norm_num
  convert h using 1
  · funext s
    rw [psi_sub_DxyOverlap_eq]
    simp only [id, Pi.add_apply, Pi.mul_apply]
  · linear_combination (-k) * e1 - 2 * x ^ k * (1 - k) * (1 - y) ^ (-k) * e2

/-- The integrand of `Hint` is interval integrable from `x` up to the endpoint `1`, for `0 < x`
and `k < 1`.

Proof sketch.  `t ↦ (1 - t) ^ (-k)` is interval integrable on `x..1`:
`intervalIntegral.intervalIntegrable_rpow'` (exponent `-k > -1`) on `(1 - x)..(1 - 1)` followed
by `IntervalIntegrable.comp_sub_left` with the constant `1` (`simpa`).  `t ↦ t ^ (-k)` is
continuous on `uIcc x 1`, which lies in `Ioi 0` since `0 < x` and `0 < 1`
(`ContinuousOn.rpow_const` with `Or.inl` of `t ≠ 0`; `lt_min hx one_pos` and `Set.mem_uIcc` or
`uIcc_subset_Ioi`-style reasoning).  Combine with `IntervalIntegrable.continuousOn_mul` (or
`IntervalIntegrable.mul_continuousOn`, after `mul_comm`). -/
theorem intervalIntegrable_hintIntegrand_one (hx : 0 < x) (hk1 : k < 1) :
    IntervalIntegrable (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) volume x 1 := by
  have h1 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-k)) volume x 1 := by
    simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 1 - x) (b := 1 - 1)
      (by linarith : -1 < -k)).comp_sub_left 1
  have h2 : ContinuousOn (fun t : ℝ => t ^ (-k)) (uIcc x 1) := by
    refine ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl ?_
    have h3 : min x 1 ≤ t := ht.1
    have h4 : 0 < min x 1 := lt_min hx one_pos
    show t ≠ 0
    linarith
  exact h1.continuousOn_mul h2

/-- `s ↦ Hint x s k` is continuous on `[0, 1 - x]` for `0 < x < 1` and `k < 1` (the integrand is
integrable up to the endpoint `1`).

Proof sketch.  The integrand `t ^ (-k) * (1 - t) ^ (-k)` is interval integrable on `x..1` by
`intervalIntegrable_hintIntegrand_one hx hk1`; pass to `IntegrableOn` on `uIcc x 1` with
`IntervalIntegrable.def'` (or `intervalIntegrable_iff_integrableOn_Icc_of_le`, `uIcc_of_le`).
Then `intervalIntegral.continuousOn_primitive_interval` gives continuity of
`u ↦ ∫ t in x..u, _` on `uIcc x 1`; compose with `s ↦ 1 - s`, which maps `Icc 0 (1 - x)` into
`uIcc x 1 = Icc x 1` (`ContinuousOn.comp`, `MapsTo`). -/
theorem continuousOn_Hint (hx : 0 < x) (hx1 : x < 1) (hk1 : k < 1) :
    ContinuousOn (fun s : ℝ => Hint x s k) (Icc 0 (1 - x)) := by
  have hG := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_hintIntegrand_one hx hk1) (left_mem_uIcc (a := x) (b := 1))
  have hc : ContinuousOn (fun s : ℝ => 1 - s) (Icc 0 (1 - x)) :=
    (continuous_const.sub continuous_id).continuousOn
  have hmaps : MapsTo (fun s : ℝ => 1 - s) (Icc 0 (1 - x)) (uIcc x 1) := by
    intro s hs
    rw [uIcc_of_le hx1.le]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  exact hG.comp hc hmaps

/-- `s ↦ psi (x ^ k) (s ^ k) - DxyOverlap x s k` is continuous on `[0, 1 - x]` for `0 < x < 1`
and `0 < k < 1`.

Proof sketch.  Unfold `psi`, `DxyOverlap`.  `s ↦ s ^ k` and `s ↦ (1 - s) ^ (1 - k)` are
continuous on `ℝ` because the exponents are nonnegative (`Real.continuous_rpow_const`,
`Continuous.rpow_const` with `Or.inr`), and `s ↦ Hint x s k` is `continuousOn_Hint`.  Assemble
with `ContinuousOn.add`, `.sub`, `.mul`, `continuousOn_const` (or `fun_prop` after providing
the three facts). -/
theorem continuousOn_psi_sub_DxyOverlap (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) (hk1 : k < 1) :
    ContinuousOn (fun s : ℝ => psi (x ^ k) (s ^ k) - DxyOverlap x s k) (Icc 0 (1 - x)) := by
  have hs : ContinuousOn (fun s : ℝ => s ^ k) (Icc 0 (1 - x)) :=
    (Real.continuous_rpow_const hk.le).continuousOn
  have h1 : ContinuousOn (fun s : ℝ => (1 - s) ^ (1 - k)) (Icc 0 (1 - x)) :=
    ((continuous_const.sub continuous_id).rpow_const
      (fun _ => Or.inr (by linarith))).continuousOn
  have hH := continuousOn_Hint hx hx1 hk1
  have hc : ∀ c : ℝ, ContinuousOn (fun _ : ℝ => c) (Icc 0 (1 - x)) :=
    fun c => continuousOn_const
  have hi : ContinuousOn (fun s : ℝ => s) (Icc 0 (1 - x)) := continuousOn_id
  have e : (fun s : ℝ => psi (x ^ k) (s ^ k) - DxyOverlap x s k) = fun s =>
      (1 - x ^ k - s ^ k + 2 * x ^ k * s ^ k) - (1 - k + k * (x + s) + x ^ k + s ^ k
        - 2 * x ^ k * (1 - s) ^ (1 - k) - 2 * s ^ k * (1 - x) ^ (1 - k)
        + 2 * (1 - k) * (x ^ k * s ^ k) * Hint x s k) := by
    funext s
    rfl
  rw [e]
  exact (((hc _).sub hs).add ((hc _).mul hs)).sub
    (((((((hc _).add ((hc _).mul ((hc _).add hi))).add (hc _)).add hs).sub
      ((hc _).mul h1)).sub (((hc _).mul hs).mul (hc _))).add
        (((hc _).mul ((hc _).mul hs)).mul hH))

/-- The value at `y = 0`, for `0 < k` and every real `x`:
`psi (x ^ k) (0 ^ k) - DxyOverlap x 0 k = k * (1 - x)`.

Proof sketch.  `DxyOverlap_zero_right hk x`, `Real.zero_rpow hk.ne'`, unfold `psi`, `ring`. -/
theorem psi_sub_DxyOverlap_zero (hk : 0 < k) (x : ℝ) :
    psi (x ^ k) ((0 : ℝ) ^ k) - DxyOverlap x 0 k = k * (1 - x) := by
  rw [DxyOverlap_zero_right hk x, Real.zero_rpow hk.ne']
  unfold psi
  ring

/-- The value on the seam `y = 1 - x`, for `x ∈ [0, 1]` and every real `k`:
`psi (x ^ k) ((1 - x) ^ k) - DxyOverlap x (1 - x) k = 2 * (1 - x ^ k) * (1 - (1 - x) ^ k)`.

Proof sketch.  `DxyOverlap_of_add_eq_one hx (by linarith) (by ring) k` gives
`DxyOverlap x (1 - x) k = x ^ k + (1 - x) ^ k - k * (x + (1 - x)) - 1 + k`; unfold `psi`,
`ring`. -/
theorem psi_sub_DxyOverlap_seam (hx : 0 ≤ x) (hx1 : x ≤ 1) (k : ℝ) :
    psi (x ^ k) ((1 - x) ^ k) - DxyOverlap x (1 - x) k =
      2 * (1 - x ^ k) * (1 - (1 - x) ^ k) := by
  rw [DxyOverlap_of_add_eq_one hx (by linarith) (by ring) k]
  unfold psi
  ring

/-- Sanity check: on the seam `y = 1 - x` the integral in `overlapSlope` is over a degenerate
interval, so `overlapSlope x k (1 - x) = 2 * x ^ k - 2 + (1 - x) ^ (1 - k)`. -/
example (x k : ℝ) : overlapSlope x k (1 - x) = 2 * x ^ k - 2 + (1 - x) ^ (1 - k) := by
  have h : Hint x (1 - x) k = 0 := by
    unfold Hint
    rw [sub_sub_cancel]
    exact intervalIntegral.integral_same
  unfold overlapSlope
  rw [h]
  ring

end Extremal

end Auctions
