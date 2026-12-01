/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Overlap

/-!
# The scalar problem: the tail function of the power laws and its integrals

For `0 < x ≤ 1` the law of the family with parameter `x` has the tail
`P(V_x > t) = min 1 ((x / t) ^ k)` for `0 < t < 1`.  This file defines the real function

`powerTail x k t = x ^ k * (max x t) ^ (-k)`,

which is `1` for `t ≤ x` and `x ^ k * t ^ (-k)` for `x ≤ t`, and computes on `[0, 1]`

* its integral, `(x ^ k - k * x) / (1 - k)` (the mean of the law): `integral_powerTail`;
* the integral of `powerTail x k t * powerTail y k (1 - t)` for `x + y ≤ 1`, in three pieces
  and in total: `integral_powerTail_mul`.  For independent `V_x`, `V_y` this is
  `E (V_x + V_y - 1)⁺`.

Nothing here uses the probabilistic meaning.  The function is continuous and nonincreasing in
`t` (`continuous_powerTail`, `antitone_powerTail`); the reflected function
`t ↦ powerTail x k (1 - t)` is nondecreasing and has the same integral over `[0, 1]`
(`monotone_powerTail_one_sub`, `integral_powerTail_one_sub`).
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

variable {x y k : ℝ}

/-- The tail function `t ↦ x ^ k * (max x t) ^ (-k)`: for `0 < x` it is `1` on `t ≤ x` and
`x ^ k * t ^ (-k)` on `x ≤ t`. -/
noncomputable def powerTail (x k t : ℝ) : ℝ :=
  x ^ k * (max x t) ^ (-k)

/-- `powerTail x k t = x ^ k * t ^ (-k)` for `x ≤ t`. -/
theorem powerTail_of_ge (k : ℝ) {t : ℝ} (h : x ≤ t) : powerTail x k t = x ^ k * t ^ (-k) := by
  unfold powerTail
  rw [max_eq_right h]

/-- `powerTail x k t = 1` for `t ≤ x`, when `0 < x`.

Proof sketch.  Unfold; `max_eq_left h`; `Real.rpow_neg hx.le` and
`mul_inv_cancel₀ (Real.rpow_pos_of_pos hx k).ne'`. -/
theorem powerTail_of_le (hx : 0 < x) (k : ℝ) {t : ℝ} (h : t ≤ x) : powerTail x k t = 1 := by
  unfold powerTail
  rw [max_eq_left h, Real.rpow_neg hx.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx k).ne']

/-- `powerTail x k` is continuous on `ℝ` for `0 < x`.

Proof sketch.  `continuous_const.mul ((continuous_const.max continuous_id).rpow_const _)`; the
side condition of `Continuous.rpow_const` is `max x t ≠ 0 ∨ 0 ≤ -k`, and `0 < x ≤ max x t`
(`le_max_left`). -/
theorem continuous_powerTail (hx : 0 < x) (k : ℝ) : Continuous (powerTail x k) := by
  show Continuous fun t => x ^ k * (max x t) ^ (-k)
  exact continuous_const.mul ((continuous_const.max continuous_id).rpow_const
    fun t => Or.inl (lt_of_lt_of_le hx (le_max_left x t)).ne')

/-- `powerTail x k` is nonincreasing on `ℝ` for `0 < x` and `0 ≤ k`.

Proof sketch.  For `s ≤ t`: `max x s ≤ max x t` (`max_le_max_left`) and both lie in `Ioi 0`;
`Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -k ≤ 0)` gives
`(max x t) ^ (-k) ≤ (max x s) ^ (-k)`; multiply by `0 ≤ x ^ k` (`mul_le_mul_of_nonneg_left`,
`Real.rpow_nonneg`). -/
theorem antitone_powerTail (hx : 0 < x) (hk : 0 ≤ k) : Antitone (powerTail x k) := by
  intro s t hst
  unfold powerTail
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hx (le_max_left x s)) (max_le_max_left x hst)
      (by linarith)) (Real.rpow_nonneg hx.le k)

/-- `0 ≤ powerTail x k t` for `0 ≤ x`. -/
theorem powerTail_nonneg (hx : 0 ≤ x) (k t : ℝ) : 0 ≤ powerTail x k t :=
  mul_nonneg (Real.rpow_nonneg hx k) (Real.rpow_nonneg (hx.trans (le_max_left x t)) _)

/-- The integral of the tail function over `[0, 1]`, for `0 < x ≤ 1` and `k < 1`:
`∫ t in 0..1, powerTail x k t = (x ^ k - k * x) / (1 - k)`.

Proof sketch.  Split at `x` (`intervalIntegral.integral_add_adjacent_intervals`, integrability
from `(continuous_powerTail hx k).intervalIntegrable _ _`).  On `[0, x]` the function is `1`
(`intervalIntegral.integral_congr` with `powerTail_of_le`, `uIcc_of_le`), with integral `x`.  On
`[x, 1]` it is `x ^ k * t ^ (-k)` (`powerTail_of_ge`), with integral
`x ^ k * ((1 - x ^ (1 - k)) / (1 - k))` by `intervalIntegral.integral_const_mul`,
`integral_rpow (Or.inl _)` and `Real.one_rpow`.  Clear `1 - k ≠ 0` and use
`rpow_mul_rpow_one_sub_self hx.le k`. -/
theorem integral_powerTail (hx : 0 < x) (hx1 : x ≤ 1) (hk1 : k < 1) :
    ∫ t in (0 : ℝ)..1, powerTail x k t = (x ^ k - k * x) / (1 - k) := by
  have hc := continuous_powerTail hx k
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)]
  have h1 : ∫ t in (0 : ℝ)..x, powerTail x k t = ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.le] at ht
    exact powerTail_of_le hx k ht.2
  have h2 : ∫ t in x..1, powerTail x k t = ∫ t in x..1, x ^ k * t ^ (-k) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx1] at ht
    exact powerTail_of_ge k ht.1
  have hk' : (1 : ℝ) - k ≠ 0 := by linarith
  have he : -k + 1 = 1 - k := by ring
  rw [h1, h2, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
    intervalIntegral.integral_const, he, Real.one_rpow]
  have hx' := rpow_mul_rpow_one_sub_self hx.le k
  field_simp
  simp only [smul_eq_mul, sub_zero, mul_one]
  linear_combination (-1 : ℝ) * hx'

/-- The reflected tail function `t ↦ powerTail x k (1 - t)` is nondecreasing on `ℝ` for `0 < x`
and `0 ≤ k`. -/
theorem monotone_powerTail_one_sub (hx : 0 < x) (hk : 0 ≤ k) :
    Monotone (fun t : ℝ => powerTail x k (1 - t)) :=
  fun _ _ hst => antitone_powerTail hx hk (sub_le_sub_left hst 1)

/-- The integral of the reflected tail function over `[0, 1]`, for `0 < x ≤ 1` and `k < 1`:
`∫ t in 0..1, powerTail x k (1 - t) = (x ^ k - k * x) / (1 - k)`.

Proof sketch.  `intervalIntegral.integral_comp_sub_left (fun t => powerTail x k t) 1` rewrites
the left side as `∫ t in (1 - 1)..(1 - 0), powerTail x k t`; `sub_self`, `sub_zero`, and
`integral_powerTail`. -/
theorem integral_powerTail_one_sub (hx : 0 < x) (hx1 : x ≤ 1) (hk1 : k < 1) :
    ∫ t in (0 : ℝ)..1, powerTail x k (1 - t) = (x ^ k - k * x) / (1 - k) := by
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun t : ℝ => powerTail x k t) 1
  rw [h, sub_self, sub_zero]
  exact integral_powerTail hx hx1 hk1

/-- The left piece: for `0 < x`, `0 < y`, `x + y ≤ 1`, `k < 1`,
`∫ t in 0..x, powerTail x k t * powerTail y k (1 - t) = y ^ k * (1 - (1 - x) ^ (1 - k)) / (1 - k)`.

Proof sketch.  On `[0, x]`, `powerTail x k t = 1` (`powerTail_of_le`) and `y ≤ 1 - x ≤ 1 - t`,
so `powerTail y k (1 - t) = y ^ k * (1 - t) ^ (-k)` (`powerTail_of_ge`);
`intervalIntegral.integral_congr`.  Then `intervalIntegral.integral_const_mul` and
`intervalIntegral.integral_comp_sub_left (fun s => s ^ (-k)) 1`, which gives
`∫ s in (1 - x)..(1 - 0), s ^ (-k) = (1 - (1 - x) ^ (1 - k)) / (1 - k)` by
`integral_rpow (Or.inl _)`, `sub_zero`, `Real.one_rpow`. -/
theorem integral_powerTail_mul_left (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk1 : k < 1) :
    ∫ t in (0 : ℝ)..x, powerTail x k t * powerTail y k (1 - t) =
      y ^ k * (1 - (1 - x) ^ (1 - k)) / (1 - k) := by
  have h1 : ∫ t in (0 : ℝ)..x, powerTail x k t * powerTail y k (1 - t)
      = ∫ t in (0 : ℝ)..x, y ^ k * (1 - t) ^ (-k) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.le] at ht
    simp only
    rw [powerTail_of_le hx k ht.2, powerTail_of_ge k (by linarith [ht.2]), one_mul]
  have hk' : (1 : ℝ) - k ≠ 0 := by linarith
  have he : -k + 1 = 1 - k := by ring
  rw [h1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ => s ^ (-k)) 1, sub_zero,
    integral_rpow (Or.inl (by linarith)), he, Real.one_rpow]
  ring

/-- The middle piece: for `x + y ≤ 1` and every real `k`,
`∫ t in x..(1 - y), powerTail x k t * powerTail y k (1 - t) = x ^ k * y ^ k * Hint x y k`.

Proof sketch.  On `uIcc x (1 - y) = Icc x (1 - y)` (`uIcc_of_le`), `x ≤ t` and `y ≤ 1 - t`, so
by `powerTail_of_ge` the integrand is `x ^ k * y ^ k * (t ^ (-k) * (1 - t) ^ (-k))`
(`intervalIntegral.integral_congr`, `ring`); then `intervalIntegral.integral_const_mul` and the
definition of `Hint`.  No integrability and no sign condition is needed. -/
theorem integral_powerTail_mul_mid (hxy : x + y ≤ 1) (k : ℝ) :
    ∫ t in x..(1 - y), powerTail x k t * powerTail y k (1 - t) = x ^ k * y ^ k * Hint x y k := by
  unfold Hint
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by linarith)] at ht
  simp only
  rw [powerTail_of_ge k ht.1, powerTail_of_ge k (by linarith [ht.2])]
  ring

/-- The right piece: for `0 < x`, `0 < y`, `x + y ≤ 1`, `k < 1`,
`∫ t in (1 - y)..1, powerTail x k t * powerTail y k (1 - t)
  = x ^ k * (1 - (1 - y) ^ (1 - k)) / (1 - k)`.

Proof sketch.  On `[1 - y, 1]`, `x ≤ 1 - y ≤ t`, so `powerTail x k t = x ^ k * t ^ (-k)`
(`powerTail_of_ge`), and `1 - t ≤ y`, so `powerTail y k (1 - t) = 1` (`powerTail_of_le hy`);
`intervalIntegral.integral_congr`.  Then `intervalIntegral.integral_const_mul`,
`integral_rpow (Or.inl _)` and `Real.one_rpow`. -/
theorem integral_powerTail_mul_right (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1)
    (hk1 : k < 1) :
    ∫ t in (1 - y)..1, powerTail x k t * powerTail y k (1 - t) =
      x ^ k * (1 - (1 - y) ^ (1 - k)) / (1 - k) := by
  have h1 : ∫ t in (1 - y)..1, powerTail x k t * powerTail y k (1 - t)
      = ∫ t in (1 - y)..1, x ^ k * t ^ (-k) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith)] at ht
    simp only
    rw [powerTail_of_ge k (by linarith [ht.1]), powerTail_of_le hy k (by linarith [ht.1]),
      mul_one]
  have hk' : (1 : ℝ) - k ≠ 0 := by linarith
  have he : -k + 1 = 1 - k := by ring
  rw [h1, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), he,
    Real.one_rpow]
  ring

/-- The integral of the product of the two tail functions over `[0, 1]`: for `0 < x`, `0 < y`,
`x + y ≤ 1`, `k < 1`,

`∫ t in 0..1, powerTail x k t * powerTail y k (1 - t)
  = (y ^ k * (1 - (1 - x) ^ (1 - k)) + x ^ k * (1 - (1 - y) ^ (1 - k))) / (1 - k)
    + x ^ k * y ^ k * Hint x y k`.

Proof sketch.  The integrand is continuous (`continuous_powerTail hx k`, and
`(continuous_powerTail hy k).comp (continuous_const.sub continuous_id)`), hence interval
integrable on every interval (`Continuous.intervalIntegrable`).  Split `0..1` at `x` and at
`1 - y` with `intervalIntegral.integral_add_adjacent_intervals` (twice), rewrite the three
pieces with `integral_powerTail_mul_left`, `integral_powerTail_mul_mid`,
`integral_powerTail_mul_right`, and `ring`. -/
theorem integral_powerTail_mul (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk1 : k < 1) :
    ∫ t in (0 : ℝ)..1, powerTail x k t * powerTail y k (1 - t) =
      (y ^ k * (1 - (1 - x) ^ (1 - k)) + x ^ k * (1 - (1 - y) ^ (1 - k))) / (1 - k)
        + x ^ k * y ^ k * Hint x y k := by
  have hc : Continuous fun t => powerTail x k t * powerTail y k (1 - t) :=
    (continuous_powerTail hx k).mul
      ((continuous_powerTail hy k).comp (continuous_const.sub continuous_id))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (a := x) (b := 1 - y)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    integral_powerTail_mul_left hx hy hxy hk1, integral_powerTail_mul_mid hxy k,
    integral_powerTail_mul_right hx hy hxy hk1]
  ring

/-- Sanity check: for `x = 1` (the point mass at `1`) the tail function is `1` on `t ≤ 1`. -/
example (k : ℝ) {t : ℝ} (ht : t ≤ 1) : powerTail 1 k t = 1 := by
  unfold powerTail
  rw [max_eq_left ht]
  simp

/-- Sanity check: the tail function at `t = 1` is the mass `x ^ k` of the atom, for `x ≤ 1`. -/
example (k : ℝ) (hx1 : x ≤ 1) : powerTail x k 1 = x ^ k := by
  rw [powerTail_of_ge k hx1]
  simp

end Extremal

end Auctions
