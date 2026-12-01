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
`upperGain_le` on these terms is Chebyshev's integral inequality for the two tail functions.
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
  sorry

/-- The ordered formula is at most `1 - k`: for `0 ≤ x`, `0 ≤ y` and `0 < k < 1`,
`x ^ k + y ^ k - k * (x + y) - 1 + k ≤ 1 - k`.

Proof sketch.  `rpow_le_mul_add_one_sub` for `x` and for `y`; `linarith`. -/
theorem ordered_formula_le_one_sub (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : k ∈ Ioo (0 : ℝ) 1) :
    x ^ k + y ^ k - k * (x + y) - 1 + k ≤ 1 - k := by
  sorry

/-- The overlap formula is nonnegative for `0 < x`, `0 < y`, `x + y ≤ 1`, `0 < k < 1`.

Proof sketch.  By `revPair_eq` (as a `linear_combination` after unfolding `DxyOverlap`),
`DxyOverlap x y k = (1 - k) * revPair x y k + x ^ k * (1 - (1 - y) ^ (1 - k))
+ y ^ k * (1 - (1 - x) ^ (1 - k)) + (1 - k) * (x ^ k * y ^ k) * Hint x y k`.  Each term is
nonnegative: `revPair_nonneg`, `Hint_nonneg`, `Real.rpow_nonneg`, and
`(1 - y) ^ (1 - k) ≤ 1`, `(1 - x) ^ (1 - k) ≤ 1` by `Real.rpow_le_one`.  `positivity`-style
assembly with `mul_nonneg`, `add_nonneg`. -/
theorem DxyOverlap_nonneg (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk : 0 < k)
    (hk1 : k < 1) : 0 ≤ DxyOverlap x y k := by
  sorry

/-- The overlap formula is at most `1 - k` for `0 < x`, `0 < y`, `x + y ≤ 1`, `0 < k < 1`.

Proof sketch.  By `revPair_eq`, `DxyOverlap x y k = (1 - k) * (revPair x y k
+ x ^ k * y ^ k * Hint x y k) + x ^ k * (1 - (1 - y) ^ (1 - k))
+ y ^ k * (1 - (1 - x) ^ (1 - k))`.  The first term is at most `(1 - k) * (1 - x - y)` by
`revPair_add_le`.  For the second: `x ^ k ≤ (1 - y) ^ k` (`Real.rpow_le_rpow`, `x ≤ 1 - y`),
`0 ≤ 1 - (1 - y) ^ (1 - k)`, and
`(1 - y) ^ k * (1 - y) ^ (1 - k) = 1 - y` (`rpow_mul_rpow_one_sub_self`), so it is at most
`(1 - y) ^ k - (1 - y) ≤ (1 - k) * y` by `rpow_le_mul_add_one_sub` applied to `1 - y`.  The
third term is at most `(1 - k) * x` in the same way.  Add up (`nlinarith` or `linarith`). -/
theorem DxyOverlap_le_one_sub (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk : 0 < k)
    (hk1 : k < 1) : DxyOverlap x y k ≤ 1 - k := by
  sorry

/-- The bound on the upper gain: for `0 < x`, `0 < y`, `x + y ≤ 1`, `0 < k < 1`,

`(1 - k) * (y ^ k * (1 - (1 - x) ^ (1 - k)) + x ^ k * (1 - (1 - y) ^ (1 - k)))
  + (1 - k) ^ 2 * (x ^ k * y ^ k * Hint x y k) ≤ (x ^ k - k * x) * (y ^ k - k * y)`.

In probabilistic terms this is `E (V_x + V_y - 1)⁺ ≤ E V_x * E V_y`, multiplied by
`(1 - k) ^ 2`.

Proof sketch.  Apply `intervalIntegral_mul_le_of_antitoneOn_of_monotoneOn` on `[0, 1]` to
`f = powerTail x k` (nonincreasing by `antitone_powerTail`) and
`g = fun t => powerTail y k (1 - t)` (nondecreasing: `antitone_powerTail` composed with
`t ↦ 1 - t`); integrability from `continuous_powerTail`.  The left side is
`integral_powerTail_mul`; `∫ f = (x ^ k - k * x) / (1 - k)` by `integral_powerTail`, and
`∫ g = ∫ t in 0..1, powerTail y k t` by `intervalIntegral.integral_comp_sub_left` (`sub_self`,
`sub_zero`), again `integral_powerTail`.  Multiply by `(1 - k) ^ 2 > 0` and clear denominators
(`field_simp`, `div_le_div_iff_of_pos_right`, or `mul_le_mul_of_nonneg_left` then `ring_nf`). -/
theorem upperGain_le (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk : 0 < k) (hk1 : k < 1) :
    (1 - k) * (y ^ k * (1 - (1 - x) ^ (1 - k)) + x ^ k * (1 - (1 - y) ^ (1 - k)))
        + (1 - k) ^ 2 * (x ^ k * y ^ k * Hint x y k) ≤
      (x ^ k - k * x) * (y ^ k - k * y) := by
  sorry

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
  sorry

/-- The edge `x = 0` (the first law is the point mass at `0`): for `y ∈ [0, 1]` and
`0 < k < 1`, `0 ≤ Dxy 0 y k ≤ 1 - k` and `Dxy 0 y k ≤ psi (0 ^ k) (y ^ k)`.

Proof sketch.  `Dxy 0 y k = 1 - k + k * y - y ^ k` (`Dxy_zero_left`) and
`psi (0 ^ k) (y ^ k) = 1 - y ^ k` (`Real.zero_rpow hk.1.ne'`, unfold `psi`).  Nonnegativity is
`rpow_le_mul_add_one_sub`.  The bound `1 - k` is `k * y ≤ y ≤ y ^ k`
(`Real.self_le_rpow_of_le_one`).  The last inequality is `k * y ≤ k`. -/
theorem Dxy_zero_left_bounds (hy : y ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    0 ≤ Dxy 0 y k ∧ Dxy 0 y k ≤ 1 - k ∧ Dxy 0 y k ≤ psi ((0 : ℝ) ^ k) (y ^ k) := by
  sorry

end Extremal

end Auctions
