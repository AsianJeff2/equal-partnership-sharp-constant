/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two cubic inequalities

The last step of the lower bound `7/8` at equal shares: the cubic
`16 + 12 * c - 190 * c ^ 2 + 211 * c ^ 3` is positive on `[0, 1]`, and
`2 - 20 * c ^ 2 + 24 * c ^ 3` is nonnegative for `c ≥ 2/3`; together with their homogeneous
forms in two variables and the two comparisons in which they are used.

## Main statements

* `Auctions.cubic_pos` (from `Auctions.cubic_pos_of_le_half`,
  `Auctions.cubic_pos_of_half_le_of_le`, `Auctions.cubic_pos_of_seven_twelfths_le_of_le`,
  `Auctions.cubic_pos_of_two_thirds_le`), `Auctions.cubic_nonneg_of_two_thirds_le`.
* `Auctions.hom_cubic_nonneg`, `Auctions.hom_cubic_nonneg_of_le`.
* `Auctions.seven_mul_sub_le_of_refined`, `Auctions.seven_mul_sub_le_of_plain`.
-/

namespace Auctions

/-- The cubic is positive on `[0, 1/2]`: its Bernstein coefficients there are
`16, 18, 25/6, 7/8`, that is, the cubic is `8` times the combination of these coefficients with
the weights `(1/2 - c) ^ 3`, `3 * (1/2 - c) ^ 2 * c`, `3 * (1/2 - c) * c ^ 2`, `c ^ 3`. -/
theorem cubic_pos_of_le_half {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1 / 2) :
    0 < 16 + 12 * c - 190 * c ^ 2 + 211 * c ^ 3 := by
  have hq : 0 ≤ 1 / 2 - c := by linarith
  linarith [pow_nonneg hq 3, mul_nonneg (pow_nonneg hq 2) h0, mul_nonneg hq (pow_nonneg h0 2),
    pow_nonneg h0 3]

/-- The cubic is positive on `[1/2, 7/12]`: its Bernstein coefficients there are
`7/8, 47/144, 61/864, 397/1728`. -/
theorem cubic_pos_of_half_le_of_le {c : ℝ} (h0 : 1 / 2 ≤ c) (h1 : c ≤ 7 / 12) :
    0 < 16 + 12 * c - 190 * c ^ 2 + 211 * c ^ 3 := by
  have hp : 0 ≤ c - 1 / 2 := by linarith
  have hq : 0 ≤ 7 / 12 - c := by linarith
  linarith [pow_nonneg hq 3, mul_nonneg (pow_nonneg hq 2) hp, mul_nonneg hq (pow_nonneg hp 2),
    pow_nonneg hp 3]

/-- The cubic is positive on `[7/12, 2/3]`: its Bernstein coefficients there are
`397/1728, 7/18, 26/27, 56/27`. -/
theorem cubic_pos_of_seven_twelfths_le_of_le {c : ℝ} (h0 : 7 / 12 ≤ c) (h1 : c ≤ 2 / 3) :
    0 < 16 + 12 * c - 190 * c ^ 2 + 211 * c ^ 3 := by
  have hp : 0 ≤ c - 7 / 12 := by linarith
  have hq : 0 ≤ 2 / 3 - c := by linarith
  linarith [pow_nonneg hq 3, mul_nonneg (pow_nonneg hq 2) hp, mul_nonneg hq (pow_nonneg hp 2),
    pow_nonneg hp 3]

/-- The cubic is positive for `c ≥ 2/3`: with `d = c - 2/3 ≥ 0` it is
`56/27 + 40 * d + 232 * d ^ 2 + 211 * d ^ 3`. -/
theorem cubic_pos_of_two_thirds_le {c : ℝ} (h0 : 2 / 3 ≤ c) :
    0 < 16 + 12 * c - 190 * c ^ 2 + 211 * c ^ 3 := by
  have hp : 0 ≤ c - 2 / 3 := by linarith
  linarith [pow_nonneg hp 2, pow_nonneg hp 3]

/-- The cubic `16 + 12 * c - 190 * c ^ 2 + 211 * c ^ 3` is positive on `[0, 1]` (in fact for
every `c ≥ 0`).

Proof.  The four pieces `cubic_pos_of_le_half`, `cubic_pos_of_half_le_of_le`,
`cubic_pos_of_seven_twelfths_le_of_le` and `cubic_pos_of_two_thirds_le`: on each of `[0, 1/2]`,
`[1/2, 7/12]`, `[7/12, 2/3]` the Bernstein coefficients of the cubic are positive
(`16, 18, 25/6, 7/8`; `7/8, 47/144, 61/864, 397/1728`; `397/1728, 7/18, 26/27, 56/27`), and for
`c ≥ 2/3` the expansion at `2/3` has positive coefficients. -/
theorem cubic_pos {c : ℝ} (h0 : 0 ≤ c) (_h1 : c ≤ 1) :
    0 < 16 + 12 * c - 190 * c ^ 2 + 211 * c ^ 3 := by
  rcases le_total c (1 / 2) with h | h
  · exact cubic_pos_of_le_half h0 h
  rcases le_total c (7 / 12) with h' | h'
  · exact cubic_pos_of_half_le_of_le h h'
  rcases le_total c (2 / 3) with h'' | h''
  · exact cubic_pos_of_seven_twelfths_le_of_le h' h''
  · exact cubic_pos_of_two_thirds_le h''

/-- For `c ≥ 2/3`, `2 - 20 * c ^ 2 + 24 * c ^ 3 ≥ 0`.

With `d = c - 2/3 ≥ 0` the cubic is `2/9 + (16/3) * d + 28 * d ^ 2 + 24 * d ^ 3`, a sum of
nonnegative terms. -/
theorem cubic_nonneg_of_two_thirds_le {c : ℝ} (hc : 2 / 3 ≤ c) :
    0 ≤ 2 - 20 * c ^ 2 + 24 * c ^ 3 := by
  have hp : 0 ≤ c - 2 / 3 := by linarith
  linarith [pow_nonneg hp 2, pow_nonneg hp 3]

/-- The homogeneous form of `cubic_pos`: for `0 ≤ M ≤ J`,
`16 * J ^ 3 + 12 * J ^ 2 * M - 190 * J * M ^ 2 + 211 * M ^ 3 ≥ 0`.

If `J = 0` then `M = 0`.  Otherwise the left side is `J ^ 3` times the cubic of `cubic_pos` at
`c = M / J ∈ [0, 1]`. -/
theorem hom_cubic_nonneg {J M : ℝ} (hM : 0 ≤ M) (hMJ : M ≤ J) :
    0 ≤ 16 * J ^ 3 + 12 * J ^ 2 * M - 190 * J * M ^ 2 + 211 * M ^ 3 := by
  have hJ : 0 ≤ J := hM.trans hMJ
  rcases hJ.eq_or_lt with hJ0 | hJ0
  · have hM0 : M = 0 := le_antisymm (hJ0 ▸ hMJ) hM
    simp [← hJ0, hM0]
  have hc := cubic_pos (c := M / J) (div_nonneg hM hJ) ((div_le_one hJ0).2 hMJ)
  have h : 16 * J ^ 3 + 12 * J ^ 2 * M - 190 * J * M ^ 2 + 211 * M ^ 3 =
      J ^ 3 * (16 + 12 * (M / J) - 190 * (M / J) ^ 2 + 211 * (M / J) ^ 3) := by
    field_simp
  rw [h]
  exact (mul_pos (pow_pos hJ0 3) hc).le

/-- The homogeneous form of `cubic_nonneg_of_two_thirds_le`: for `0 ≤ J` and `2 * J ≤ 3 * M`,
`2 * J ^ 3 - 20 * J * M ^ 2 + 24 * M ^ 3 ≥ 0`.

If `J = 0` the left side is `24 * M ^ 3` with `M ≥ 0`.  Otherwise `c = M / J` satisfies
`2/3 ≤ c`, and the left side is `J ^ 3` times the cubic of `cubic_nonneg_of_two_thirds_le` at
`c`. -/
theorem hom_cubic_nonneg_of_le {J M : ℝ} (hJ : 0 ≤ J) (h : 2 * J ≤ 3 * M) :
    0 ≤ 2 * J ^ 3 - 20 * J * M ^ 2 + 24 * M ^ 3 := by
  rcases hJ.eq_or_lt with hJ0 | hJ0
  · have hM0 : 0 ≤ M := by linarith
    have := pow_nonneg hM0 3
    simp only [← hJ0]
    nlinarith
  have hc := cubic_nonneg_of_two_thirds_le (c := M / J) (by rw [le_div_iff₀ hJ0]; linarith)
  have h' : 2 * J ^ 3 - 20 * J * M ^ 2 + 24 * M ^ 3 =
      J ^ 3 * (2 - 20 * (M / J) ^ 2 + 24 * (M / J) ^ 3) := by
    field_simp
  rw [h']
  exact mul_nonneg (pow_pos hJ0 3).le hc

/-- The comparison used when `3 * M ≤ 2 * J`: for `0 < M ≤ J`, if
`2 * J ^ 3 + J * M ^ 2 + ((J - M) ^ 3 - (J - 3/2 * M) ^ 3) ≤ 3 * M ^ 2 * T` then
`7 * J - 8 * M ≤ T`.

Eight times the difference between the left side and `3 * M ^ 2 * (7 * J - 8 * M)` is the
homogeneous cubic of `hom_cubic_nonneg`. -/
theorem seven_mul_sub_le_of_refined {J M T : ℝ} (hM : 0 < M) (hMJ : M ≤ J)
    (h : 2 * J ^ 3 + J * M ^ 2 + ((J - M) ^ 3 - (J - 3 / 2 * M) ^ 3) ≤ 3 * M ^ 2 * T) :
    7 * J - 8 * M ≤ T := by
  have hc := hom_cubic_nonneg hM.le hMJ
  have h3 : (0 : ℝ) < 3 * M ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ h3
  linarith

/-- The comparison used when `2 * J ≤ 3 * M`: for `0 < M` and `0 ≤ J`, if
`2 * J ^ 3 + J * M ^ 2 ≤ 3 * M ^ 2 * T` then `7 * J - 8 * M ≤ T`.

The difference between the left side and `3 * M ^ 2 * (7 * J - 8 * M)` is the homogeneous cubic
of `hom_cubic_nonneg_of_le`. -/
theorem seven_mul_sub_le_of_plain {J M T : ℝ} (hM : 0 < M) (hJ : 0 ≤ J) (h23 : 2 * J ≤ 3 * M)
    (h : 2 * J ^ 3 + J * M ^ 2 ≤ 3 * M ^ 2 * T) : 7 * J - 8 * M ≤ T := by
  have hc := hom_cubic_nonneg_of_le hJ h23
  have h3 : (0 : ℝ) < 3 * M ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ h3
  linarith

/-- Sanity check: the first cubic at `c = 1/2` is `7/8`. -/
example : (16 : ℝ) + 12 * (1 / 2) - 190 * (1 / 2) ^ 2 + 211 * (1 / 2) ^ 3 = 7 / 8 := by
  norm_num

end Auctions
