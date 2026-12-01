/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.ChebyshevIntegral
import Auctions.Partnership.Scalar.Reverse
import Auctions.Partnership.Scalar.Survival

/-!
# The scalar problem: bounds on the two formulas

Notation `A = x ^ k`, `B = y ^ k`, `0 < k < 1`.  This file proves, separately for the ordered
formula `A + B - k * (x + y) - 1 + k` (on `1 ≤ x + y`), for the overlap formula `DxyOverlap`
(on `0 < x`, `0 < y`, `x + y ≤ 1`) and for the edge `x = 0`:

* nonnegativity: `ordered_formula_nonneg`, `DxyOverlap_nonneg`;
* the upper bound `1 - k`: `ordered_formula_le_one_sub`, `DxyOverlap_le_one_sub`;
* `(1 - k) * DxyOverlap x y k ≤ psi A B`: `one_sub_mul_DxyOverlap_le_psi`;
* the three bounds on the edge: `Dxy_zero_left_bounds`.

The overlap bounds use the decomposition
`DxyOverlap = (1 - k) * revPair + A * (1 - (1 - y) ^ (1 - k)) + B * (1 - (1 - x) ^ (1 - k))
+ (1 - k) * A * B * Hint`, which follows from `revPair_eq`; the last three terms are
`(1 - k) * ∫ t in 0..1, powerTail x k t * powerTail y k (1 - t)`.  The bound
`upperGain_le` on these terms is Chebyshev's integral inequality for the two tail functions
(`integral_powerTail_mul_le`), multiplied by `(1 - k) ^ 2`.
The assembled statements for `Dxy` are in `Auctions.Partnership.Scalar.Boundary`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

variable {x y k : ℝ}

/-- The ordered formula is nonnegative: for `x, y ∈ [0, 1]`, `0 < k < 1` and `1 ≤ x + y`,
`0 ≤ x ^ k + y ^ k - k * (x + y) - 1 + k`.

Proof sketch.  `x ≤ x ^ k` and `y ≤ y ^ k` (`Real.self_le_rpow_of_le_one`), so the expression is
at least `(1 - k) * (x + y) - (1 - k) = (1 - k) * (x + y - 1) ≥ 0` (`nlinarith`). -/
theorem ordered_formula_nonneg (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) (h : 1 ≤ x + y) : 0 ≤ x ^ k + y ^ k - k * (x + y) - 1 + k := by
  have h1 := Real.self_le_rpow_of_le_one hx.1 hx.2 hk.2.le
  have h2 := Real.self_le_rpow_of_le_one hy.1 hy.2 hk.2.le
  nlinarith [mul_nonneg (by linarith [hk.2] : (0 : ℝ) ≤ 1 - k) (by linarith : (0 : ℝ) ≤ x + y - 1)]

/-- The ordered formula is at most `1 - k`: for `0 ≤ x`, `0 ≤ y` and `0 < k < 1`,
`x ^ k + y ^ k - k * (x + y) - 1 + k ≤ 1 - k`.

Proof sketch.  `rpow_le_mul_add_one_sub` for `x` and for `y`; `linarith`. -/
theorem ordered_formula_le_one_sub (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : k ∈ Ioo (0 : ℝ) 1) :
    x ^ k + y ^ k - k * (x + y) - 1 + k ≤ 1 - k := by
  have h1 := rpow_le_mul_add_one_sub hx hk.1.le hk.2.le
  have h2 := rpow_le_mul_add_one_sub hy hk.1.le hk.2.le
  linarith

/-- The overlap formula is nonnegative for `0 < x`, `0 < y`, `x + y ≤ 1`, `0 < k < 1`.

Proof sketch.  By `revPair_eq` (as a `linear_combination` after unfolding `DxyOverlap`),
`DxyOverlap x y k = (1 - k) * revPair x y k + x ^ k * (1 - (1 - y) ^ (1 - k))
+ y ^ k * (1 - (1 - x) ^ (1 - k)) + (1 - k) * (x ^ k * y ^ k) * Hint x y k`.  Each term is
nonnegative: `revPair_nonneg`, `Hint_nonneg`, `Real.rpow_nonneg`, and
`(1 - y) ^ (1 - k) ≤ 1`, `(1 - x) ^ (1 - k) ≤ 1` by `Real.rpow_le_one`.  `positivity`-style
assembly with `mul_nonneg`, `add_nonneg`. -/
theorem DxyOverlap_nonneg (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk : 0 < k)
    (hk1 : k < 1) : 0 ≤ DxyOverlap x y k := by
  have h0 := revPair_eq hx hy hxy hk1
  have hR := revPair_nonneg hx hy hxy hk.le
  have hH := Hint_nonneg hx.le hy.le hxy k
  have hA : 0 ≤ x ^ k := Real.rpow_nonneg hx.le k
  have hB : 0 ≤ y ^ k := Real.rpow_nonneg hy.le k
  have hy1 : (1 - y) ^ (1 - k) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  have hx1 : (1 - x) ^ (1 - k) ≤ 1 :=
    Real.rpow_le_one (by linarith) (by linarith) (by linarith)
  have e : DxyOverlap x y k = (1 - k) * revPair x y k + x ^ k * (1 - (1 - y) ^ (1 - k))
      + y ^ k * (1 - (1 - x) ^ (1 - k)) + (1 - k) * (x ^ k * y ^ k) * Hint x y k := by
    unfold DxyOverlap
    linear_combination -h0
  rw [e]
  have hk' : (0 : ℝ) ≤ 1 - k := by linarith
  have t1 := mul_nonneg hk' hR
  have t2 := mul_nonneg hA (by linarith : (0 : ℝ) ≤ 1 - (1 - y) ^ (1 - k))
  have t3 := mul_nonneg hB (by linarith : (0 : ℝ) ≤ 1 - (1 - x) ^ (1 - k))
  have t4 := mul_nonneg (mul_nonneg hk' (mul_nonneg hA hB)) hH
  linarith

/-- For `0 ≤ x`, `0 ≤ y`, `x + y ≤ 1` and `0 < k < 1`:
`x ^ k * (1 - (1 - y) ^ (1 - k)) ≤ (1 - k) * y`.

Proof sketch.  `x ^ k ≤ (1 - y) ^ k` (`Real.rpow_le_rpow hx (by linarith) hk.1.le`), and
`0 ≤ 1 - (1 - y) ^ (1 - k)` (`Real.rpow_le_one`, base `1 - y ∈ [0, 1]`, exponent `1 - k ≥ 0`),
so the left side is at most `(1 - y) ^ k * (1 - (1 - y) ^ (1 - k))`
(`mul_le_mul_of_nonneg_right`).  By `rpow_mul_rpow_one_sub_self` this is
`(1 - y) ^ k - (1 - y)`, and `(1 - y) ^ k ≤ k * (1 - y) + (1 - k)` by
`rpow_le_mul_add_one_sub`; `linarith` (or `nlinarith`). -/
theorem rpow_mul_one_sub_rpow_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) : x ^ k * (1 - (1 - y) ^ (1 - k)) ≤ (1 - k) * y := by
  have hy' : 0 ≤ 1 - y := by linarith
  have h1 : x ^ k ≤ (1 - y) ^ k := Real.rpow_le_rpow hx (by linarith) hk.1.le
  have h2 : 0 ≤ 1 - (1 - y) ^ (1 - k) := by
    have := Real.rpow_le_one hy' (by linarith) (by linarith [hk.2] : (0 : ℝ) ≤ 1 - k)
    linarith
  have h3 := mul_le_mul_of_nonneg_right h1 h2
  have h4 := rpow_mul_rpow_one_sub_self hy' k
  have h5 := rpow_le_mul_add_one_sub hy' hk.1.le hk.2.le
  nlinarith

/-- The overlap formula is at most `1 - k` for `0 < x`, `0 < y`, `x + y ≤ 1`, `0 < k < 1`.

Proof sketch.  By `revPair_eq`, `DxyOverlap x y k = (1 - k) * (revPair x y k
+ x ^ k * y ^ k * Hint x y k) + x ^ k * (1 - (1 - y) ^ (1 - k))
+ y ^ k * (1 - (1 - x) ^ (1 - k))` (unfold `DxyOverlap`; `linear_combination`).  The first term
is at most `(1 - k) * (1 - x - y)` by `revPair_add_le` (`mul_le_mul_of_nonneg_left`).  The second
is at most `(1 - k) * y` by `rpow_mul_one_sub_rpow_le hx.le hy.le hxy ⟨hk, hk1⟩`, and the third
is at most `(1 - k) * x` by the same lemma with `x` and `y` exchanged (`x + y ≤ 1` rewritten as
`y + x ≤ 1`).  Add up with `linarith`. -/
theorem DxyOverlap_le_one_sub (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk : 0 < k)
    (hk1 : k < 1) : DxyOverlap x y k ≤ 1 - k := by
  have h0 := revPair_eq hx hy hxy hk1
  have h1 := revPair_add_le hx hy hxy hk.le
  have h2 := rpow_mul_one_sub_rpow_le hx.le hy.le hxy ⟨hk, hk1⟩
  have h3 := rpow_mul_one_sub_rpow_le hy.le hx.le (by linarith : y + x ≤ 1) ⟨hk, hk1⟩
  have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 - k)
  unfold DxyOverlap
  nlinarith [h0, h2, h3, h4]

/-- Chebyshev's integral inequality for the two tail functions: for `0 < x ≤ 1`, `0 < y ≤ 1` and
`0 ≤ k < 1`,

`∫ t in 0..1, powerTail x k t * powerTail y k (1 - t)
  ≤ (x ^ k - k * x) / (1 - k) * ((y ^ k - k * y) / (1 - k))`.

In probabilistic terms this is `E (V_x + V_y - 1)⁺ ≤ E V_x * E V_y`.

Proof sketch.  Apply `intervalIntegral_mul_le_of_antitoneOn_of_monotoneOn zero_le_one` to
`f = powerTail x k` (`(antitone_powerTail hx hk).antitoneOn _`) and
`g = fun t => powerTail y k (1 - t)` (`(monotone_powerTail_one_sub hy hk).monotoneOn _`).  Both
functions and their product are continuous (`continuous_powerTail`, composed with
`continuous_const.sub continuous_id`, and `Continuous.mul`), hence interval integrable
(`Continuous.intervalIntegrable`).  The result is `(1 - 0) * ∫ f g ≤ (∫ f) * ∫ g`; rewrite
`sub_zero`, `one_mul`, `integral_powerTail hx hx1 hk1` and
`integral_powerTail_one_sub hy hy1 hk1`. -/
theorem integral_powerTail_mul_le (hx : 0 < x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y ≤ 1)
    (hk : 0 ≤ k) (hk1 : k < 1) :
    ∫ t in (0 : ℝ)..1, powerTail x k t * powerTail y k (1 - t) ≤
      (x ^ k - k * x) / (1 - k) * ((y ^ k - k * y) / (1 - k)) := by
  have hc1 : Continuous (powerTail x k) := continuous_powerTail hx k
  have hc2 : Continuous (fun t : ℝ => powerTail y k (1 - t)) :=
    (continuous_powerTail hy k).comp (continuous_const.sub continuous_id)
  have h := intervalIntegral_mul_le_of_antitoneOn_of_monotoneOn zero_le_one
    ((antitone_powerTail hx hk).antitoneOn _) ((monotone_powerTail_one_sub hy hk).monotoneOn _)
    (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1)
    ((hc1.mul hc2).intervalIntegrable 0 1)
  rw [sub_zero, one_mul, integral_powerTail hx hx1 hk1,
    integral_powerTail_one_sub hy hy1 hk1] at h
  exact h

/-- The bound on the upper gain: for `0 < x`, `0 < y`, `x + y ≤ 1`, `0 < k < 1`,

`(1 - k) * (y ^ k * (1 - (1 - x) ^ (1 - k)) + x ^ k * (1 - (1 - y) ^ (1 - k)))
  + (1 - k) ^ 2 * (x ^ k * y ^ k * Hint x y k) ≤ (x ^ k - k * x) * (y ^ k - k * y)`.

In probabilistic terms this is `E (V_x + V_y - 1)⁺ ≤ E V_x * E V_y`, multiplied by
`(1 - k) ^ 2`.

Proof sketch.  `integral_powerTail_mul_le` (with `x ≤ 1`, `y ≤ 1` from `x + y ≤ 1`), with its
left side rewritten by `integral_powerTail_mul`, is
`(y ^ k * (1 - (1 - x) ^ (1 - k)) + x ^ k * (1 - (1 - y) ^ (1 - k))) / (1 - k)
+ x ^ k * y ^ k * Hint x y k ≤ (x ^ k - k * x) / (1 - k) * ((y ^ k - k * y) / (1 - k))`.
Multiply by `(1 - k) ^ 2 > 0` (`mul_le_mul_of_nonneg_left`) and clear the denominators
(`field_simp`, `ring`). -/
theorem upperGain_le (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk : 0 < k) (hk1 : k < 1) :
    (1 - k) * (y ^ k * (1 - (1 - x) ^ (1 - k)) + x ^ k * (1 - (1 - y) ^ (1 - k)))
        + (1 - k) ^ 2 * (x ^ k * y ^ k * Hint x y k) ≤
      (x ^ k - k * x) * (y ^ k - k * y) := by
  have hk' : (1 - k) ≠ 0 := by linarith
  have h := integral_powerTail_mul_le hx (by linarith) hy (by linarith) hk.le hk1
  rw [integral_powerTail_mul hx hy hxy hk1] at h
  have h2 := mul_le_mul_of_nonneg_left h (sq_nonneg (1 - k))
  have e1 : (1 - k) ^ 2 * ((y ^ k * (1 - (1 - x) ^ (1 - k)) + x ^ k * (1 - (1 - y) ^ (1 - k)))
      / (1 - k) + x ^ k * y ^ k * Hint x y k) =
      (1 - k) * (y ^ k * (1 - (1 - x) ^ (1 - k)) + x ^ k * (1 - (1 - y) ^ (1 - k)))
        + (1 - k) ^ 2 * (x ^ k * y ^ k * Hint x y k) := by
    field_simp
  have e2 : (1 - k) ^ 2 * ((x ^ k - k * x) / (1 - k) * ((y ^ k - k * y) / (1 - k))) =
      (x ^ k - k * x) * (y ^ k - k * y) := by
    field_simp
  rw [e1, e2] at h2
  exact h2

/-- The bound with the factor `1 - k` for the overlap formula: for `0 < x`, `0 < y`,
`x + y ≤ 1`, `0 < k < 1`,
`(1 - k) * DxyOverlap x y k ≤ psi (x ^ k) (y ^ k)`.

Proof sketch.  Write `A = x ^ k`, `B = y ^ k`.  By `revPair_eq`,
`(1 - k) * DxyOverlap x y k = (1 - k) ^ 2 * revPair x y k + U`, where `U` is the left side of
`upperGain_le`.  First, `(1 - k) ^ 2 * revPair x y k ≤ (1 - A) * (1 - B)`: `revPair_le`,
`0 ≤ (1 - A) * (1 - B)`, `0 ≤ 1 - x - y ≤ 1` and `(1 - k) ^ 2 ≤ 1`.  Second,
`U ≤ (A - k * x) * (B - k * y) ≤ A * B`: `upperGain_le`, and `0 ≤ A - k * x ≤ A`,
`0 ≤ B - k * y ≤ B` because `k * x ≤ x ≤ A` (`Real.self_le_rpow_of_le_one`).  Finally
`psi A B = A * B + (1 - A) * (1 - B)`. -/
theorem one_sub_mul_DxyOverlap_le_psi (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk : 0 < k)
    (hk1 : k < 1) : (1 - k) * DxyOverlap x y k ≤ psi (x ^ k) (y ^ k) := by
  have h0 := revPair_eq hx hy hxy hk1
  have hR := revPair_nonneg hx hy hxy hk.le
  have hRle := revPair_le hx hy hxy hk.le
  have hU := upperGain_le hx hy hxy hk hk1
  have hx1 : x ≤ 1 := by linarith
  have hy1 : y ≤ 1 := by linarith
  have hA1 : x ^ k ≤ 1 := Real.rpow_le_one hx.le hx1 hk.le
  have hB1 : y ^ k ≤ 1 := Real.rpow_le_one hy.le hy1 hk.le
  have hxA := Real.self_le_rpow_of_le_one hx.le hx1 hk1.le
  have hyB := Real.self_le_rpow_of_le_one hy.le hy1 hk1.le
  have e : (1 - k) * DxyOverlap x y k = (1 - k) ^ 2 * revPair x y k
      + ((1 - k) * (y ^ k * (1 - (1 - x) ^ (1 - k)) + x ^ k * (1 - (1 - y) ^ (1 - k)))
        + (1 - k) ^ 2 * (x ^ k * y ^ k * Hint x y k)) := by
    unfold DxyOverlap
    linear_combination -(1 - k) * h0
  rw [e]
  have hAB : 0 ≤ (1 - x ^ k) * (1 - y ^ k) := mul_nonneg (by linarith) (by linarith)
  have hk2 : (1 - k) ^ 2 ≤ 1 := by nlinarith
  have t1 : (1 - k) ^ 2 * revPair x y k ≤ revPair x y k := by nlinarith
  have t2 : (1 - x ^ k) * (1 - y ^ k) * (1 - x - y) ≤ (1 - x ^ k) * (1 - y ^ k) := by
    nlinarith [mul_nonneg hAB (by linarith : (0 : ℝ) ≤ x + y)]
  have hkx : 0 ≤ k * x := mul_nonneg hk.le hx.le
  have hky : 0 ≤ k * y := mul_nonneg hk.le hy.le
  have hkx' : k * x ≤ x := by nlinarith
  have hky' : k * y ≤ y := by nlinarith
  have t3 : (x ^ k - k * x) * (y ^ k - k * y) ≤ x ^ k * y ^ k := by
    have a1 : 0 ≤ x ^ k - k * x := by linarith
    have b1 : 0 ≤ y ^ k - k * y := by linarith
    calc (x ^ k - k * x) * (y ^ k - k * y) ≤ x ^ k * (y ^ k - k * y) :=
          mul_le_mul_of_nonneg_right (by linarith) b1
      _ ≤ x ^ k * y ^ k := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  unfold psi
  nlinarith

/-- The edge `x = 0` (the first law is the point mass at `0`): for `y ∈ [0, 1]` and
`0 < k < 1`, `0 ≤ Dxy 0 y k ≤ 1 - k` and `Dxy 0 y k ≤ psi (0 ^ k) (y ^ k)`.

Proof sketch.  `Dxy 0 y k = 1 - k + k * y - y ^ k` (`Dxy_zero_left`) and
`psi (0 ^ k) (y ^ k) = 1 - y ^ k` (`Real.zero_rpow hk.1.ne'`, unfold `psi`).  Nonnegativity is
`rpow_le_mul_add_one_sub`.  The bound `1 - k` is `k * y ≤ y ≤ y ^ k`
(`Real.self_le_rpow_of_le_one`).  The last inequality is `k * y ≤ k`. -/
theorem Dxy_zero_left_bounds (hy : y ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    0 ≤ Dxy 0 y k ∧ Dxy 0 y k ≤ 1 - k ∧ Dxy 0 y k ≤ psi ((0 : ℝ) ^ k) (y ^ k) := by
  rw [Dxy_zero_left hk.1 hy.2, Real.zero_rpow hk.1.ne']
  have h1 := rpow_le_mul_add_one_sub hy.1 hk.1.le hk.2.le
  have h2 := Real.self_le_rpow_of_le_one hy.1 hy.2 hk.2.le
  have h3 : k * y ≤ y := by nlinarith [hy.1, hk.2]
  have h4 : k * y ≤ k := by nlinarith [hy.2, hk.1]
  unfold psi
  refine ⟨by linarith, by linarith, by linarith⟩

end Extremal

end Auctions
