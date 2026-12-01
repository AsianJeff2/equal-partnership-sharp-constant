/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Defs
import Auctions.Partnership.Extremal.Main

/-!
# The scalar problem: symmetry, and the link with the family on the diagonal

`Dxy x y k` and `psi (x ^ k) (y ^ k)` are symmetric in `(x, y)`.  On the diagonal `x = y`, with
`0 < x < 1 / 2` and `0 < k < 1`, they are `2 * (1 - k)` times the closed forms `FB (1 / 2) x k`
and `UB (1 / 2) x k` of `Auctions.Partnership.Extremal.Closed`, so the ratio `psi / Dxy` on the
diagonal is the bound `UB (1 / 2) x k / FB (1 / 2) x k` of `Extremal.rho_le_UB_div_FB`.

## Main statements

* `Extremal.Hint_comm`, `Extremal.Dxy_comm`, `Extremal.psi_comm`: symmetry.
* `Extremal.Dxy_diag`, `Extremal.psi_diag`: the two diagonal identities.
* `Extremal.UB_div_FB_half_eq`, `Extremal.UB_div_FB_half_eq_of_mem_params`: the ratio.
* `Extremal.B_half_eq_sInf`: `B (1 / 2)` is the infimum of `psi / Dxy` over the diagonal.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

/-- `psi` is symmetric. -/
theorem psi_comm (A B : ℝ) : psi A B = psi B A := by
  unfold psi
  ring

/-- `Hint` is symmetric: the substitution `t ↦ 1 - t` maps `[y, 1 - x]` onto `[x, 1 - y]` and
leaves the integrand `t ^ (-k) * (1 - t) ^ (-k)` unchanged.  No hypothesis is needed.

Proof sketch.  Unfold `Hint`.  `intervalIntegral.integral_comp_sub_left (a := y) (b := 1 - x)
(fun t => t ^ (-k) * (1 - t) ^ (-k)) 1` gives
`∫ t in y..(1 - x), (1 - t) ^ (-k) * (1 - (1 - t)) ^ (-k) = ∫ t in (1 - (1 - x))..(1 - y), _`.
Rewrite `1 - (1 - x) = x` and `1 - (1 - t) = t` (`sub_sub_cancel`) and commute the product
(`mul_comm`, under `intervalIntegral.integral_congr` or `simp only`). -/
theorem Hint_comm (x y k : ℝ) : Hint x y k = Hint y x k := by
  unfold Hint
  have h := intervalIntegral.integral_comp_sub_left (a := y) (b := 1 - x)
    (fun t : ℝ => t ^ (-k) * (1 - t) ^ (-k)) 1
  simp only [sub_sub_cancel] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun t _ => mul_comm _ _

/-- `Dxy` is symmetric.  No hypothesis is needed.

Proof sketch.  Unfold `Dxy`; `x + y < 1 ↔ y + x < 1` (`add_comm`).  In the overlap branch rewrite
`Hint y x k` with `Hint_comm` and close with `ring`; the ordered branch is `ring`
(`split_ifs` after `rw [add_comm y x]` in the condition, or `by_cases h : x + y < 1` with
`ite_eq_left`, `ite_eq_right`). -/
theorem Dxy_comm (x y k : ℝ) : Dxy x y k = Dxy y x k := by
  unfold Dxy
  rw [add_comm y x, Hint_comm y x k]
  split_ifs <;> ring

/-- On the diagonal, `Dxy x x k = 2 * (1 - k) * FB (1 / 2) x k` for `0 < x < 1 / 2` and
`0 < k < 1`.

Proof sketch.  `x + x < 1`, so `Dxy x x k` is the overlap branch (`ite_eq_left`).  Unfold `FB`,
`meanGap`, `buyerMean`, `revGains`; `Hint x x k = betaInt x k` is `Hint_self` (`rfl`).  Clear the
denominators `1 - k ≠ 0` (`field_simp`).  The only non-polynomial fact is
`x ^ k * x ^ (1 - k) = x` (`Real.rpow_add hx`, `add_sub_cancel`, `Real.rpow_one`), which turns
the term `4 * x ^ k * x ^ (1 - k)` of `2 * (1 - k) * revGains x k` into `4 * x`; finish with
`linear_combination` (a multiple of that fact) or `ring` after rewriting it. -/
theorem Dxy_diag {x k : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) :
    Dxy x x k = 2 * (1 - k) * FB (1 / 2) x k := by
  have hxx : x + x < 1 := by linarith
  have hk1' : (1 - k) ≠ 0 := sub_ne_zero.2 hk1.ne'
  have hpow : x ^ k * x ^ (1 - k) = x := by
    rw [← Real.rpow_add hx, add_sub_cancel, Real.rpow_one]
  simp only [Dxy, hxx, ↓reduceIte, Hint_self]
  unfold FB meanGap buyerMean revGains
  field_simp
  linear_combination (-4 : ℝ) * hpow

/-- On the diagonal, `psi (x ^ k) (x ^ k) = 2 * (1 - k) * UB (1 / 2) x k` for `k ≠ 1`.

Proof sketch.  Unfold `psi`, `UB`; `1 - k ≠ 0` (`sub_ne_zero.2 hk1.symm`); `field_simp`; `ring`.
Both sides are `1 - 2 * A + 2 * A ^ 2` with `A = x ^ k`. -/
theorem psi_diag (x k : ℝ) (hk1 : k ≠ 1) :
    psi (x ^ k) (x ^ k) = 2 * (1 - k) * UB (1 / 2) x k := by
  have h : (1 - k) ≠ 0 := sub_ne_zero.2 hk1.symm
  unfold psi UB
  field_simp
  ring

/-- **Headline.**  The link between the scalar problem and the family of
`Auctions.Partnership.Extremal`: for `0 < x < 1 / 2` and `0 < k < 1`,
`UB (1 / 2) x k / FB (1 / 2) x k = psi (x ^ k) (x ^ k) / Dxy x x k`.

Proof sketch.  Rewrite the right side with `psi_diag` and `Dxy_diag`; then
`mul_div_mul_left _ _ (h : 2 * (1 - k) ≠ 0)`.  No positivity of `FB` is needed: if the
denominator vanishes both sides are `0`. -/
theorem UB_div_FB_half_eq {x k : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) :
    UB (1 / 2) x k / FB (1 / 2) x k = psi (x ^ k) (x ^ k) / Dxy x x k := by
  rw [psi_diag x k hk1.ne, Dxy_diag hx hx2 hk hk1,
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero (sub_ne_zero.2 hk1.ne'))]

/-- The same identity at a point of the parameter set `params` of the family.

Proof sketch.  `obtain ⟨h1, h2, h3, h4⟩ := hp`; `UB_div_FB_half_eq h1 h2 h3 h4`. -/
theorem UB_div_FB_half_eq_of_mem_params {p : ℝ × ℝ} (hp : p ∈ params) :
    UB (1 / 2) p.1 p.2 / FB (1 / 2) p.1 p.2 =
      psi (p.1 ^ p.2) (p.1 ^ p.2) / Dxy p.1 p.1 p.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact UB_div_FB_half_eq h1 h2 h3 h4

/-- `B (1 / 2)`, the infimum of the bounds of the family at equal shares, is the infimum of
`psi (x ^ k) (x ^ k) / Dxy x x k` over the parameters `0 < x < 1 / 2`, `0 < k < 1`.

Proof sketch.  Unfold `B`; the two image sets are equal by `Set.image_congr` with
`UB_div_FB_half_eq_of_mem_params`. -/
theorem B_half_eq_sInf :
    B (1 / 2) =
      sInf ((fun p : ℝ × ℝ => psi (p.1 ^ p.2) (p.1 ^ p.2) / Dxy p.1 p.1 p.2) '' params) := by
  unfold B
  congr 1
  exact Set.image_congr fun p hp => UB_div_FB_half_eq_of_mem_params hp

/-- Sanity check: the values of `psi` at the corners and at the centre of the unit square. -/
example : psi 0 0 = 1 ∧ psi 1 1 = 1 ∧ psi 1 0 = 0 ∧ psi 0 1 = 0 ∧ psi (1 / 2) (1 / 2) = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [psi]

/-- Sanity check: `psi A B = A * B + (1 - A) * (1 - B)`. -/
example (A B : ℝ) : psi A B = A * B + (1 - A) * (1 - B) := by
  unfold psi
  ring

/-- Sanity check: at `x = y = 1` (two point masses at `1`) the ordered branch gives
`Dxy 1 1 k = 1 - k`, that is `(1 - k) * |1 + 1 - 1|`. -/
example (k : ℝ) : Dxy 1 1 k = 1 - k := by
  have h : ¬ ((1 : ℝ) + 1 < 1) := by norm_num
  simp only [Dxy, h, ↓reduceIte, Real.one_rpow]
  ring

end Extremal

end Auctions
