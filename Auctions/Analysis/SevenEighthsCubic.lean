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
forms in two variables.

## Main statements

* `Auctions.cubic_pos`, `Auctions.cubic_nonneg_of_two_thirds_le`.
* `Auctions.hom_cubic_nonneg`, `Auctions.hom_cubic_nonneg_of_le`.
-/

namespace Auctions

/-- The cubic `16 + 12 * c - 190 * c ^ 2 + 211 * c ^ 3` is positive on `[0, 1]`.

Proof sketch.  Its Bernstein coefficients are positive on each of `[0, 1/2]`
(`16, 18, 25/6, 7/8`), `[1/2, 7/12]` (`7/8, 47/144, 61/864, 397/1728`) and `[7/12, 2/3]`
(`397/1728, 7/18, 26/27, 56/27`); on an interval `[p, q]` the cubic is the combination of the
four coefficients with the nonnegative weights `(q - c) ^ 3`, `3 * (q - c) ^ 2 * (c - p)`,
`3 * (q - c) * (c - p) ^ 2`, `(c - p) ^ 3` divided by `(q - p) ^ 3` (`ring` and `positivity`, or
`nlinarith` with these products as hints).  On `[2/3, 1]` it equals
`8 * (2 - 20 * c ^ 2 + 24 * c ^ 3) + c * (12 - 30 * c + 19 * c ^ 2)` and both terms are
positive. -/
theorem cubic_pos {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    0 < 16 + 12 * c - 190 * c ^ 2 + 211 * c ^ 3 := by
  sorry

/-- For `c ≥ 2/3`, `2 - 20 * c ^ 2 + 24 * c ^ 3 ≥ 0`.

Proof sketch.  With `d = c - 2/3 ≥ 0` the cubic is `2/9 + (16/3) * d + 28 * d ^ 2 + 24 * d ^ 3`
(`ring`), a sum of nonnegative terms (`positivity`, or `nlinarith`). -/
theorem cubic_nonneg_of_two_thirds_le {c : ℝ} (hc : 2 / 3 ≤ c) :
    0 ≤ 2 - 20 * c ^ 2 + 24 * c ^ 3 := by
  sorry

/-- The homogeneous form of `cubic_pos`: for `0 ≤ M ≤ J`,
`16 * J ^ 3 + 12 * J ^ 2 * M - 190 * J * M ^ 2 + 211 * M ^ 3 ≥ 0`.

Proof sketch.  If `J = 0` then `M = 0`.  Otherwise put `c = M / J ∈ [0, 1]`
(`div_nonneg`, `div_le_one`); the left side is `J ^ 3` times the cubic at `c` (`field_simp`,
`ring`), and `cubic_pos` with `pow_pos`. -/
theorem hom_cubic_nonneg {J M : ℝ} (hM : 0 ≤ M) (hMJ : M ≤ J) :
    0 ≤ 16 * J ^ 3 + 12 * J ^ 2 * M - 190 * J * M ^ 2 + 211 * M ^ 3 := by
  sorry

/-- The homogeneous form of `cubic_nonneg_of_two_thirds_le`: for `0 ≤ J` and `2 * J ≤ 3 * M`,
`2 * J ^ 3 - 20 * J * M ^ 2 + 24 * M ^ 3 ≥ 0`.

Proof sketch.  If `J = 0` the left side is `24 * M ^ 3` with `M ≥ 0`.  Otherwise `c = M / J`
satisfies `2/3 ≤ c` (`le_div_iff₀`), and the left side is `J ^ 3` times the cubic of
`cubic_nonneg_of_two_thirds_le` at `c`. -/
theorem hom_cubic_nonneg_of_le {J M : ℝ} (hJ : 0 ≤ J) (h : 2 * J ≤ 3 * M) :
    0 ≤ 2 * J ^ 3 - 20 * J * M ^ 2 + 24 * M ^ 3 := by
  sorry

/-- Sanity check: the first cubic at `c = 1/2` is `7/8`. -/
example : (16 : ℝ) + 12 * (1 / 2) - 190 * (1 / 2) ^ 2 + 211 * (1 / 2) ^ 3 = 7 / 8 := by
  norm_num

end Auctions
