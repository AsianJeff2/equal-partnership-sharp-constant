/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Bounds
import Auctions.Partnership.Scalar.Diagonal
import Auctions.Partnership.Scalar.MassHalf

/-!
# The scalar problem: the boundary regimes

Notation `A = x ^ k`, `B = y ^ k` for `x, y ∈ [0, 1]` and `0 < k < 1`.  The scalar problem asks
for the constants `c` with `c * Dxy x y k ≤ psi A B` everywhere.  This file proves the
inequalities that settle the problem outside the bounded box `1 / 2 ≤ A`, `1 / 2 ≤ B`,
`1 / 32 ≤ k ≤ 1 / 2`, `x + y < 1`:

* `Dxy_nonneg`, `Dxy_le_one_sub`: `0 ≤ Dxy x y k ≤ 1 - k`;
* `Dxy_le_psi_of_ordered`: `Dxy ≤ psi` when `1 ≤ x + y`;
* `Dxy_le_psi_of_mass_le_half`: `Dxy ≤ psi` when `A ≤ 1 / 2` or `B ≤ 1 / 2`;
* `one_sub_mul_Dxy_le_psi`: `(1 - k) * Dxy ≤ psi` everywhere;
* `Dxy_le_psi_of_half_le`: `Dxy ≤ psi` when `1 / 2 ≤ A`, `1 / 2 ≤ B` and `1 / 2 ≤ k`;
* `mul_Dxy_le_psi_of_not_box`: for every `c ≤ 31 / 32`, `c * Dxy ≤ psi` at every point that is
  not in the box `1 / 2 ≤ A`, `1 / 2 ≤ B`, `1 / 32 ≤ k ≤ 1 / 2`, `x + y < 1`.

Each statement is assembled from the bounds for the ordered formula, for the overlap formula
and for the edges in `Auctions.Partnership.Scalar.Bounds` and
`Auctions.Partnership.Scalar.MassHalf`, by the case distinction: `1 ≤ x + y`; or `x = 0`; or
`y = 0`; or `0 < x`, `0 < y`, `x + y < 1`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

variable {x y k : ℝ}

/-- A power of a number in `[0, 1]` with a nonnegative exponent is in `[0, 1]`. -/
theorem rpow_mem_Icc_zero_one (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 ≤ k) : x ^ k ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.rpow_nonneg hx.1 k, Real.rpow_le_one hx.1 hx.2 hk⟩

/-- `psi A B = A * B + (1 - A) * (1 - B)` is nonnegative on the unit square. -/
theorem psi_nonneg {A B : ℝ} (hA : A ∈ Icc (0 : ℝ) 1) (hB : B ∈ Icc (0 : ℝ) 1) :
    0 ≤ psi A B := by
  unfold psi
  nlinarith [mul_nonneg hA.1 hB.1, mul_nonneg (sub_nonneg.2 hA.2) (sub_nonneg.2 hB.2)]

/-- **Headline.**  The denominator of the scalar problem is nonnegative: for `x, y ∈ [0, 1]`
and `0 < k < 1`, `0 ≤ Dxy x y k`.

Proof sketch.  If `1 ≤ x + y`: `Dxy_of_le` and `ordered_formula_nonneg`.  Otherwise
`x + y < 1`.  If `x = 0`: `(Dxy_zero_left_bounds hy hk).1`.  If `y = 0`: `Dxy_comm` and the same.
Otherwise `0 < x`, `0 < y` (`lt_of_le_of_ne`): `Dxy_of_lt` and `DxyOverlap_nonneg`. -/
theorem Dxy_nonneg (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    0 ≤ Dxy x y k := by
  sorry

/-- The denominator of the scalar problem is at most `1 - k`: for `x, y ∈ [0, 1]` and
`0 < k < 1`, `Dxy x y k ≤ 1 - k`.

Proof sketch.  The same case distinction as in `Dxy_nonneg`, with
`ordered_formula_le_one_sub`, `(Dxy_zero_left_bounds _ hk).2.1` (after `Dxy_comm` when `y = 0`)
and `DxyOverlap_le_one_sub`. -/
theorem Dxy_le_one_sub (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) : Dxy x y k ≤ 1 - k := by
  sorry

/-- **Headline.**  The ordered region: for `x, y ∈ [0, 1]`, `0 < k < 1` and `1 ≤ x + y`,
`Dxy x y k ≤ psi (x ^ k) (y ^ k)`.

Proof sketch.  `Dxy_of_le h`; with `A = x ^ k`, `B = y ^ k` in `[0, 1]`
(`rpow_mem_Icc_zero_one`), `psi A B - Dxy x y k = 2 * (1 - A) * (1 - B) + k * (x + y - 1)`
(unfold `psi`, `ring`), and both terms are nonnegative (`nlinarith`). -/
theorem Dxy_le_psi_of_ordered (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) (h : 1 ≤ x + y) : Dxy x y k ≤ psi (x ^ k) (y ^ k) := by
  sorry

/-- The first atom mass at most one half: for `x, y ∈ [0, 1]`, `0 < k < 1` and
`x ^ k ≤ 1 / 2`, `Dxy x y k ≤ psi (x ^ k) (y ^ k)`.

Proof sketch.  If `1 ≤ x + y`: `Dxy_le_psi_of_ordered`.  Otherwise `x + y < 1`.  If `x = 0`:
`(Dxy_zero_left_bounds hy hk).2.2`.  If `0 < x`: `x < 1` (from `x + y < 1`, `0 ≤ y`),
`Dxy_of_lt`, and `psi_sub_DxyOverlap_nonneg` with `0 ≤ y ≤ 1 - x` (`sub_nonneg`). -/
theorem Dxy_le_psi_of_left_mass_le_half (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) (h : x ^ k ≤ 1 / 2) : Dxy x y k ≤ psi (x ^ k) (y ^ k) := by
  sorry

/-- **Headline.**  An atom mass at most one half: for `x, y ∈ [0, 1]`, `0 < k < 1` and
`x ^ k ≤ 1 / 2` or `y ^ k ≤ 1 / 2`, `Dxy x y k ≤ psi (x ^ k) (y ^ k)`.

Proof sketch.  In the first case `Dxy_le_psi_of_left_mass_le_half`.  In the second, rewrite
with `Dxy_comm x y k` and `psi_comm` and apply the same lemma with the roles of `x` and `y`
exchanged. -/
theorem Dxy_le_psi_of_mass_le_half (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) (h : x ^ k ≤ 1 / 2 ∨ y ^ k ≤ 1 / 2) :
    Dxy x y k ≤ psi (x ^ k) (y ^ k) := by
  sorry

/-- **Headline.**  The bound with the factor `1 - k`: for `x, y ∈ [0, 1]` and `0 < k < 1`,
`(1 - k) * Dxy x y k ≤ psi (x ^ k) (y ^ k)`.

Proof sketch.  If `1 ≤ x + y`: `Dxy ≤ psi` (`Dxy_le_psi_of_ordered`), `0 ≤ Dxy`
(`Dxy_nonneg`) and `1 - k ≤ 1`, so `(1 - k) * Dxy ≤ Dxy ≤ psi`.  If `x = 0`: the same with
`(Dxy_zero_left_bounds hy hk).2.2`; if `y = 0`: by `Dxy_comm`, `psi_comm`.  Otherwise `0 < x`,
`0 < y`, `x + y < 1`: `Dxy_of_lt` and `one_sub_mul_DxyOverlap_le_psi`. -/
theorem one_sub_mul_Dxy_le_psi (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) : (1 - k) * Dxy x y k ≤ psi (x ^ k) (y ^ k) := by
  sorry

/-- **Headline.**  Both atom masses at least one half and `1 / 2 ≤ k`: for `x, y ∈ [0, 1]`,
`0 < k < 1`, `1 / 2 ≤ x ^ k`, `1 / 2 ≤ y ^ k` and `1 / 2 ≤ k`,
`Dxy x y k ≤ psi (x ^ k) (y ^ k)`.

Proof sketch.  `Dxy x y k ≤ 1 - k ≤ 1 / 2` by `Dxy_le_one_sub`, and
`psi A B = 1 / 2 + 2 * (A - 1 / 2) * (B - 1 / 2) ≥ 1 / 2` (unfold `psi`; `nlinarith
[mul_nonneg (sub_nonneg.2 hA) (sub_nonneg.2 hB)]`). -/
theorem Dxy_le_psi_of_half_le (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) (hA : 1 / 2 ≤ x ^ k) (hB : 1 / 2 ≤ y ^ k) (hk2 : 1 / 2 ≤ k) :
    Dxy x y k ≤ psi (x ^ k) (y ^ k) := by
  sorry

/-- **Headline.**  Outside the box the constant `31 / 32` is admissible: for `c ≤ 31 / 32`,
`x, y ∈ [0, 1]` and `0 < k < 1`, if the point is not in the box
`1 / 2 ≤ x ^ k`, `1 / 2 ≤ y ^ k`, `1 / 32 ≤ k ≤ 1 / 2`, `x + y < 1`, then
`c * Dxy x y k ≤ psi (x ^ k) (y ^ k)`.

Proof sketch.  `0 ≤ Dxy x y k` (`Dxy_nonneg`), so `c * Dxy ≤ 31 / 32 * Dxy`
(`mul_le_mul_of_nonneg_right`).  Negate the box (`not_and_or`, `not_le`, `not_lt`, or a chain of
`by_cases`).  If `x ^ k < 1 / 2` or `y ^ k < 1 / 2`: `Dxy ≤ psi` by
`Dxy_le_psi_of_mass_le_half`.  If `k < 1 / 32`: `31 / 32 * Dxy ≤ (1 - k) * Dxy ≤ psi` by
`one_sub_mul_Dxy_le_psi`.  If `1 / 2 < k` (and both masses at least `1 / 2`):
`Dxy_le_psi_of_half_le`.  If `1 ≤ x + y`: `Dxy_le_psi_of_ordered`.  In the cases with
`Dxy ≤ psi`, `31 / 32 * Dxy ≤ Dxy` since `0 ≤ Dxy`. -/
theorem mul_Dxy_le_psi_of_not_box {c : ℝ} (hc : c ≤ 31 / 32) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1)
    (h : ¬(1 / 2 ≤ x ^ k ∧ 1 / 2 ≤ y ^ k ∧ 1 / 32 ≤ k ∧ k ≤ 1 / 2 ∧ x + y < 1)) :
    c * Dxy x y k ≤ psi (x ^ k) (y ^ k) := by
  sorry

/-- Sanity check: at `(x, y) = (1, 0)` (point masses at `1` and at `0`) both sides of the
inequalities vanish: `Dxy 1 0 k = 0` and `psi (1 ^ k) (0 ^ k) = 0` for `0 < k`. -/
example (hk : 0 < k) : Dxy 1 0 k = 0 ∧ psi ((1 : ℝ) ^ k) ((0 : ℝ) ^ k) = 0 := by
  refine ⟨?_, ?_⟩
  · have h : (1 : ℝ) ≤ 1 + 0 := by norm_num
    rw [Dxy_of_le h, Real.one_rpow, Real.zero_rpow hk.ne']
    ring
  · rw [Real.one_rpow, Real.zero_rpow hk.ne']
    norm_num [psi]

/-- Sanity check: the hypothesis of `mul_Dxy_le_psi_of_not_box` holds at every point with
`k < 1 / 32`. -/
example (hk : k < 1 / 32) :
    ¬(1 / 2 ≤ x ^ k ∧ 1 / 2 ≤ y ^ k ∧ 1 / 32 ≤ k ∧ k ≤ 1 / 2 ∧ x + y < 1) :=
  fun h => absurd h.2.2.1 (not_le.2 hk)

end Extremal

end Auctions
