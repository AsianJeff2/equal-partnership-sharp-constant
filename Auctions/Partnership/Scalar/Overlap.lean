/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Defs

/-!
# The scalar problem: the overlap formula, its seam and its edges

`Dxy x y k` is defined by two formulas: the overlap formula for `x + y < 1` and the ordered
formula `x ^ k + y ^ k - k * (x + y) - 1 + k` for `1 ≤ x + y`.  This file names the overlap
formula `DxyOverlap x y k` as a function of all real arguments, so that it can be differentiated
and evaluated on the closed region `x + y ≤ 1`, and records

* the two branches of `Dxy` (`Dxy_of_lt`, `Dxy_of_le`);
* the agreement of the two formulas on the seam `x + y = 1` (`DxyOverlap_of_add_eq_one`);
* the values on the edges `x = 0` and `y = 0` (`DxyOverlap_zero_left`, `DxyOverlap_zero_right`,
  `Dxy_zero_left`);
* two elementary facts about real powers (`rpow_mul_rpow_one_sub_self`,
  `rpow_le_mul_add_one_sub`);
* the sign, continuity and integrability of the integrand of `Hint` away from `0` and `1`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

variable {x y k : ℝ}

/-- The overlap branch of `Dxy`, as a function of all real arguments. -/
noncomputable def DxyOverlap (x y k : ℝ) : ℝ :=
  1 - k + k * (x + y) + x ^ k + y ^ k - 2 * x ^ k * (1 - y) ^ (1 - k)
    - 2 * y ^ k * (1 - x) ^ (1 - k) + 2 * (1 - k) * (x ^ k * y ^ k) * Hint x y k

/-- For `x + y < 1`, `Dxy` is the overlap formula. -/
theorem Dxy_of_lt (h : x + y < 1) : Dxy x y k = DxyOverlap x y k := by
  unfold Dxy DxyOverlap
  rw [ite_eq_left h]

/-- For `1 ≤ x + y`, `Dxy` is the ordered formula. -/
theorem Dxy_of_le (h : 1 ≤ x + y) : Dxy x y k = x ^ k + y ^ k - k * (x + y) - 1 + k := by
  unfold Dxy
  rw [ite_eq_right (not_lt.2 h)]

/-- `x ^ k * x ^ (1 - k) = x` for `0 ≤ x` and every real `k`. -/
theorem rpow_mul_rpow_one_sub_self (hx : 0 ≤ x) (k : ℝ) : x ^ k * x ^ (1 - k) = x := by
  rw [← Real.rpow_add' hx (by simp), add_sub_cancel, Real.rpow_one]

/-- Bernoulli's inequality for an exponent in `[0, 1]`: `x ^ k ≤ k * x + (1 - k)` for `0 ≤ x`.

Proof sketch.  `rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hk hk1` is
`(1 + (x - 1)) ^ k ≤ 1 + k * (x - 1)`; rewrite `1 + (x - 1) = x` (`add_sub_cancel`) and
`linarith`. -/
theorem rpow_le_mul_add_one_sub (hx : 0 ≤ x) (hk : 0 ≤ k) (hk1 : k ≤ 1) :
    x ^ k ≤ k * x + (1 - k) := by
  have h := _root_.rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) hk hk1
  rw [add_sub_cancel] at h
  linarith

/-- On the seam `x + y = 1` the overlap formula agrees with the ordered formula (for
`0 ≤ x`, `0 ≤ y` and every real `k`): both are `x ^ k + y ^ k - 1`.

Proof sketch.  Substitute `y = 1 - x`, so `1 - y = x` and `1 - x = y`.  `Hint x y k` is an
integral from `x` to `x`, hence `0` (`intervalIntegral.integral_same`).  With
`rpow_mul_rpow_one_sub_self` for `x` and for `y` the two products are `x` and `y`.  Unfold
`DxyOverlap`, rewrite, and close with `linear_combination` or `ring` using `x + y = 1`. -/
theorem DxyOverlap_of_add_eq_one (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 1) (k : ℝ) :
    DxyOverlap x y k = x ^ k + y ^ k - k * (x + y) - 1 + k := by
  have h1 : 1 - y = x := by linarith
  have h2 : 1 - x = y := by linarith
  have hH : Hint x y k = 0 := by
    unfold Hint
    rw [h1, intervalIntegral.integral_same]
  unfold DxyOverlap
  rw [h1, h2, hH]
  have ex : 2 * x ^ k * x ^ (1 - k) = 2 * x := by
    rw [mul_assoc, rpow_mul_rpow_one_sub_self hx]
  have ey : 2 * y ^ k * y ^ (1 - k) = 2 * y := by
    rw [mul_assoc, rpow_mul_rpow_one_sub_self hy]
  rw [ex, ey]
  linear_combination (2 * k - 2) * h

/-- The overlap formula on the edge `x = 0`, for `0 < k` and every real `y`:
`DxyOverlap 0 y k = 1 - k + k * y - y ^ k`.

Proof sketch.  Unfold `DxyOverlap`; `(0 : ℝ) ^ k = 0` (`Real.zero_rpow hk.ne'`), `1 - 0 = 1` and
`(1 : ℝ) ^ (1 - k) = 1` (`Real.one_rpow`); the term with `Hint` has the factor `0`.  `simp` with
these facts, then `ring`. -/
theorem DxyOverlap_zero_left (hk : 0 < k) (y : ℝ) :
    DxyOverlap 0 y k = 1 - k + k * y - y ^ k := by
  unfold DxyOverlap
  simp only [Real.zero_rpow hk.ne', sub_zero, Real.one_rpow]
  ring

/-- The overlap formula on the edge `y = 0`, for `0 < k` and every real `x`:
`DxyOverlap x 0 k = 1 - k + k * x - x ^ k`.

Proof sketch.  As `DxyOverlap_zero_left`: unfold, `Real.zero_rpow hk.ne'`, `sub_zero`,
`Real.one_rpow`, then `ring`. -/
theorem DxyOverlap_zero_right (hk : 0 < k) (x : ℝ) :
    DxyOverlap x 0 k = 1 - k + k * x - x ^ k := by
  unfold DxyOverlap
  simp only [Real.zero_rpow hk.ne', sub_zero, Real.one_rpow]
  ring

/-- `Dxy` on the edge `x = 0`, for `0 < k` and `y ≤ 1`: `Dxy 0 y k = 1 - k + k * y - y ^ k`.

Proof sketch.  If `y < 1` then `0 + y < 1`: `Dxy_of_lt` and `DxyOverlap_zero_left`.  Otherwise
`y = 1` (`le_antisymm`), `Dxy_of_le` gives `0 ^ k + 1 ^ k - k * (0 + 1) - 1 + k`, and both sides
are `0` (`Real.zero_rpow hk.ne'`, `Real.one_rpow`, `ring`). -/
theorem Dxy_zero_left (hk : 0 < k) (hy : y ≤ 1) : Dxy 0 y k = 1 - k + k * y - y ^ k := by
  rcases hy.lt_or_eq with hy | hy
  · rw [Dxy_of_lt (by linarith), DxyOverlap_zero_left hk]
  · subst hy
    rw [Dxy_of_le (by norm_num)]
    simp only [Real.zero_rpow hk.ne', Real.one_rpow]
    ring

/-- `Hint x y k` is nonnegative for `0 ≤ x`, `0 ≤ y`, `x + y ≤ 1` and every real `k`.

Proof sketch.  `intervalIntegral.integral_nonneg (by linarith : x ≤ 1 - y)`; for
`t ∈ Icc x (1 - y)` both `t` and `1 - t` are nonnegative, so both powers are nonnegative
(`Real.rpow_nonneg`) and so is their product (`mul_nonneg`).  No integrability is needed. -/
theorem Hint_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1) (k : ℝ) : 0 ≤ Hint x y k := by
  unfold Hint
  refine intervalIntegral.integral_nonneg (by linarith) fun t ht => ?_
  exact mul_nonneg (Real.rpow_nonneg (by linarith [ht.1]) _)
    (Real.rpow_nonneg (by linarith [ht.2]) _)

/-- The integrand of `Hint` is continuous on the open interval `(0, 1)`, for every real `k`.

Proof sketch.  `(continuousOn_id.rpow_const _).mul ((continuousOn_const.sub continuousOn_id)
.rpow_const _)`; the side conditions are `t ≠ 0` and `1 - t ≠ 0` on `Ioo 0 1` (`Or.inl`), as in
`continuousOn_betaIntegrand`. -/
theorem continuousOn_hintIntegrand (k : ℝ) :
    ContinuousOn (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) (Ioo 0 1) := by
  refine (continuousOn_id.rpow_const
      fun t (ht : t ∈ Ioo (0 : ℝ) 1) => Or.inl (ne_of_gt ht.1)).mul
    ((continuousOn_const.sub continuousOn_id).rpow_const
      fun t (ht : t ∈ Ioo (0 : ℝ) 1) => Or.inl (sub_pos.2 ht.2).ne')

/-- The integrand of `Hint x y k` is interval integrable from `x` to `1 - y` when `0 < x`,
`0 < y` and `x + y ≤ 1`.

Proof sketch.  `ContinuousOn.intervalIntegrable`; `uIcc x (1 - y) = Icc x (1 - y)`
(`uIcc_of_le`) is contained in `Ioo 0 1` because `0 < x` and `1 - y < 1`; restrict
`continuousOn_hintIntegrand k` with `ContinuousOn.mono`. -/
theorem intervalIntegrable_hintIntegrand (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (k : ℝ) :
    IntervalIntegrable (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) volume x (1 - y) := by
  refine ContinuousOn.intervalIntegrable ((continuousOn_hintIntegrand k).mono ?_)
  rw [uIcc_of_le (by linarith)]
  intro t ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- Sanity check: at `x = y = 0` (two point masses at `0`) the overlap formula gives
`1 - k`, that is `(1 - k) * |0 + 0 - 1|`. -/
example (hk : 0 < k) : Dxy 0 0 k = 1 - k := by
  simp [Dxy, Real.zero_rpow hk.ne']

/-- Sanity check: `Dxy` is the overlap formula at `(1 / 4, 1 / 4)` and the ordered formula at
`(3 / 4, 3 / 4)`. -/
example (k : ℝ) :
    Dxy (1 / 4) (1 / 4) k = DxyOverlap (1 / 4) (1 / 4) k ∧
      Dxy (3 / 4) (3 / 4) k =
        (3 / 4 : ℝ) ^ k + (3 / 4 : ℝ) ^ k - k * (3 / 4 + 3 / 4) - 1 + k :=
  ⟨Dxy_of_lt (by norm_num), Dxy_of_le (by norm_num)⟩

end Extremal

end Auctions
