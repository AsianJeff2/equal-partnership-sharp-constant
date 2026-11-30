/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Auctions.HalfEfficiency.TightFamily

/-!
# Estimates for the tight family

Elementary estimates of `tightPhi a η s = (η / (η + 1 - s)) ^ a` that give the two benchmarks of
the tight family: a lower bound for `∫ t in d..1 - d, Φ t * Φ (1 - t)` (which bounds the first
best from below) and an upper bound for `Φ d ^ 2` (which bounds the second best from above).  Both
are expressed with `κ = η * d / (d + η)`, so that `κ ^ (2 * a)` cancels in the ratio.  No Beta or
Gamma function is used: on `[d, 1 / 2]`, `Φ t * Φ (1 - t) ≥ κ ^ (2 * a) * t ^ (-a)`, and the
integrand is symmetric about `1 / 2`.

## Main statements

* `BilateralTrade.rpow_mul_rpow_le_tightPhi_mul`: the pointwise bound.
* `BilateralTrade.integral_tightPhi_mul_eq_two_mul`: symmetry about `1 / 2`.
* `BilateralTrade.le_integral_tightPhi_mul`:
  `2 * κ ^ (2 * a) * (((1 / 2) ^ (1 - a) - d ^ (1 - a)) / (1 - a))` is at most
  `∫ t in d..1 - d, Φ t * Φ (1 - t)`.
* `BilateralTrade.tightPhi_sq_le`: for `η = d ^ 2`,
  `Φ d ^ 2 ≤ ((1 + d) / (1 - d)) ^ 2 * κ ^ (2 * a)`.
-/

open MeasureTheory Set

namespace Auctions

namespace BilateralTrade

variable {a η d s t : ℝ}

/-- The algebraic comparison behind `rpow_mul_rpow_le_tightPhi_mul`: with
`κ = η * d / (d + η)`, `κ ^ 2 / t ≤ η ^ 2 / ((η + 1 - t) * (η + t))` on `[d, 1 / 2]`.  It is the
product of `κ * (η + t) ≤ η * t` and `κ * (η + 1 - t) ≤ η`. -/
theorem sq_div_le_sq_div_mul (hη : 0 < η) (hd : 0 < d) (ht : t ∈ Icc d (1 / 2)) :
    (η * d / (d + η)) ^ 2 / t ≤ η ^ 2 / ((η + 1 - t) * (η + t)) := by
  have ht0 : 0 < t := hd.trans_le ht.1
  have h1t : 0 < η + 1 - t := by linarith [ht.2]
  have hκ : 0 < η * d / (d + η) := by positivity
  have h1 : η * d / (d + η) * (η + t) ≤ η * t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left ht.1 (sq_nonneg η)]
  have h2 : η * d / (d + η) * (η + 1 - t) ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_pos hη hd, mul_pos hη ht0, mul_pos hη hη, ht.1, ht.2]
  rw [div_le_div_iff₀ ht0 (by positivity)]
  have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith [h3]

/-- A pointwise lower bound for `Φ t * Φ (1 - t)` on `[d, 1 / 2]`, with `κ = η * d / (d + η)`:
both sides are `a`-th powers, and the bases compare by `sq_div_le_sq_div_mul`. -/
theorem rpow_mul_rpow_le_tightPhi_mul (ha : 0 ≤ a) (hη : 0 < η) (hd : 0 < d)
    (ht : t ∈ Icc d (1 / 2)) :
    (η * d / (d + η)) ^ (2 * a) * t ^ (-a) ≤ tightPhi a η t * tightPhi a η (1 - t) := by
  have ht0 : 0 < t := hd.trans_le ht.1
  have h1t : 0 < η + 1 - t := by linarith [ht.2]
  have hκ : 0 < η * d / (d + η) := by positivity
  have hL : (η * d / (d + η)) ^ (2 * a) * t ^ (-a) = ((η * d / (d + η)) ^ 2 / t) ^ a := by
    rw [Real.div_rpow (by positivity) ht0.le, ← Real.rpow_natCast, ← Real.rpow_mul hκ.le,
      Real.rpow_neg ht0.le]
    norm_num [div_eq_mul_inv]
  have hR : tightPhi a η t * tightPhi a η (1 - t) = (η ^ 2 / ((η + 1 - t) * (η + t))) ^ a := by
    rw [tightPhi_one_sub, tightPhi, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hL, hR]
  exact Real.rpow_le_rpow (by positivity) (sq_div_le_sq_div_mul hη hd ht) ha

/-- `t ↦ Φ t * Φ (1 - t)` is continuous on `[0, 1]`: both arguments stay below `η + 1`. -/
theorem continuousOn_tightPhi_mul (hη : 0 < η) :
    ContinuousOn (fun t => tightPhi a η t * tightPhi a η (1 - t)) (Icc 0 1) := by
  refine ContinuousOn.mul ((continuousOn_tightPhi hη).mono fun t ht => ?_)
    ((continuousOn_tightPhi hη).comp (continuous_const.sub continuous_id).continuousOn
      fun t ht => ?_)
  · simp only [mem_Iio]; linarith [ht.2]
  · simp only [mem_Iio]; linarith [ht.1]

/-- Interval integrability of `t ↦ Φ t * Φ (1 - t)` between two points of `[0, 1]`. -/
theorem intervalIntegrable_tightPhi_mul (hη : 0 < η) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t => tightPhi a η t * tightPhi a η (1 - t)) volume x y :=
  ((continuousOn_tightPhi_mul hη).mono (uIcc_subset_Icc hx hy)).intervalIntegrable

/-- The integral of `Φ t * Φ (1 - t)` over `[d, 1 - d]` is twice its integral over `[d, 1 / 2]`.

Proof sketch.  Let `g t = tightPhi a η t * tightPhi a η (1 - t)`.  It is continuous on
`Icc d (1 - d)`: `t < η + 1` and `1 - t < η + 1` there (`continuousOn_tightPhi hη`,
`ContinuousOn.comp` with `continuous_const.sub continuous_id`), hence interval integrable on
`d..1 / 2` and on `1 / 2..1 - d` (`ContinuousOn.intervalIntegrable`, `Set.uIcc_of_le`).  Split
with `intervalIntegral.integral_add_adjacent_intervals`.  Since `g (1 - x) = g x`
(`sub_sub_cancel`, `mul_comm`), `intervalIntegral.integral_comp_sub_left g 1` rewrites
`∫ x in 1 / 2..1 - d, g x = ∫ x in 1 / 2..1 - d, g (1 - x)` as `∫ x in 1 - (1 - d)..1 - 1 / 2, g x`,
which is `∫ x in d..1 / 2, g x` (`sub_sub_cancel`, `norm_num`); `two_mul`. -/
theorem integral_tightPhi_mul_eq_two_mul (hη : 0 < η) (hd : 0 ≤ d) (hd2 : d ≤ 1 / 2) :
    ∫ t in d..1 - d, tightPhi a η t * tightPhi a η (1 - t) =
      2 * ∫ t in d..1 / 2, tightPhi a η t * tightPhi a η (1 - t) := by
  set g : ℝ → ℝ := fun t => tightPhi a η t * tightPhi a η (1 - t) with hg
  have hd1 : d ∈ Icc (0 : ℝ) 1 := ⟨hd, by linarith⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hd1' : 1 - d ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hsymm : ∀ x, g (1 - x) = g x := fun x => by simp only [hg, sub_sub_cancel, mul_comm]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tightPhi_mul hη hd1 hh) (intervalIntegrable_tightPhi_mul hη hh hd1')]
  have h2 : ∫ x in (1 / 2 : ℝ)..1 - d, g x = ∫ x in d..1 / 2, g x := by
    calc ∫ x in (1 / 2 : ℝ)..1 - d, g x = ∫ x in (1 / 2 : ℝ)..1 - d, g (1 - x) := by
          simp only [hsymm]
      _ = ∫ x in d..1 / 2, g x := by
          rw [intervalIntegral.integral_comp_sub_left g 1, sub_sub_cancel]; norm_num
  rw [h2, two_mul]

/-- **Lower bound for the first-best integral of the tight family.**

Proof sketch.  By `integral_tightPhi_mul_eq_two_mul hη hd.le hd2` it suffices to bound the
integral over `[d, 1 / 2]` from below.  `intervalIntegral.integral_mono_on hd2` with the pointwise
bound `rpow_mul_rpow_le_tightPhi_mul ha hη hd` (left side interval integrable by
`intervalIntegral.intervalIntegrable_rpow'` with `-1 < -a` and `IntervalIntegrable.const_mul`;
right side by continuity as in `integral_tightPhi_mul_eq_two_mul`) gives
`∫ t in d..1 / 2, κ ^ (2 * a) * t ^ (-a) ≤ ∫ t in d..1 / 2, Φ t * Φ (1 - t)`.  Then
`intervalIntegral.integral_const_mul` and `integral_rpow (Or.inl _)` (with `-1 < -a`) evaluate the
left side as `κ ^ (2 * a) * (((1 / 2) ^ (-a + 1) - d ^ (-a + 1)) / (-a + 1))`; rewrite
`-a + 1 = 1 - a` (`neg_add_eq_sub`) and rearrange with `ring`/`linarith`. -/
theorem le_integral_tightPhi_mul (ha : 0 ≤ a) (ha1 : a < 1) (hη : 0 < η) (hd : 0 < d)
    (hd2 : d ≤ 1 / 2) :
    2 * (η * d / (d + η)) ^ (2 * a) * (((1 / 2 : ℝ) ^ (1 - a) - d ^ (1 - a)) / (1 - a)) ≤
      ∫ t in d..1 - d, tightPhi a η t * tightPhi a η (1 - t) := by
  rw [integral_tightPhi_mul_eq_two_mul hη hd.le hd2]
  have hd1 : d ∈ Icc (0 : ℝ) 1 := ⟨hd.le, by linarith⟩
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hlt : -1 < -a := by linarith
  have hint : IntervalIntegrable (fun t => (η * d / (d + η)) ^ (2 * a) * t ^ (-a)) volume d
      (1 / 2) :=
    (intervalIntegral.intervalIntegrable_rpow' hlt).const_mul _
  have hmono := intervalIntegral.integral_mono_on hd2 hint
    (intervalIntegrable_tightPhi_mul hη hd1 hh)
    fun t ht => rpow_mul_rpow_le_tightPhi_mul ha hη hd ht
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hlt), neg_add_eq_sub] at hmono
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hmono (by norm_num)

/-- For `η = d ^ 2`, the square of `Φ d` in terms of `κ = η * d / (d + η) = d ^ 2 / (1 + d)`:
the base `d ^ 2 / (d ^ 2 + 1 - d)` is at most `κ * ((1 + d) / (1 - d))`, and
`((1 + d) / (1 - d)) ^ (2 * a) ≤ ((1 + d) / (1 - d)) ^ 2` because `2 * a ≤ 2`. -/
theorem tightPhi_sq_le (ha : 0 ≤ a) (ha1 : a ≤ 1) (hd : 0 < d) (hd1 : d < 1) :
    tightPhi a (d ^ 2) d ^ 2 ≤
      ((1 + d) / (1 - d)) ^ 2 * (d ^ 2 * d / (d + d ^ 2)) ^ (2 * a) := by
  have h1d : 0 < 1 - d := sub_pos.mpr hd1
  have hden : 0 < d ^ 2 + 1 - d := by nlinarith [sq_nonneg d]
  have hbase : d ^ 2 / (d ^ 2 + 1 - d) ≤ d ^ 2 * d / (d + d ^ 2) * ((1 + d) / (1 - d)) := by
    have : d ^ 2 * d / (d + d ^ 2) * ((1 + d) / (1 - d)) = d ^ 2 / (1 - d) := by
      field_simp
    rw [this]
    exact div_le_div_of_nonneg_left (by positivity) h1d (by nlinarith [sq_nonneg d])
  have hge : 1 ≤ (1 + d) / (1 - d) := by
    rw [le_div_iff₀ h1d]; linarith
  calc tightPhi a (d ^ 2) d ^ 2 = (d ^ 2 / (d ^ 2 + 1 - d)) ^ (2 * a) := by
        rw [tightPhi, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
        norm_num
    _ ≤ (d ^ 2 * d / (d + d ^ 2) * ((1 + d) / (1 - d))) ^ (2 * a) :=
        Real.rpow_le_rpow (by positivity) hbase (by positivity)
    _ = (d ^ 2 * d / (d + d ^ 2)) ^ (2 * a) * ((1 + d) / (1 - d)) ^ (2 * a) :=
        Real.mul_rpow (by positivity) (by positivity)
    _ ≤ (d ^ 2 * d / (d + d ^ 2)) ^ (2 * a) * ((1 + d) / (1 - d)) ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hge (by linarith)) (by positivity)
    _ = _ := by rw [Real.rpow_two, mul_comm]

end BilateralTrade

end Auctions
