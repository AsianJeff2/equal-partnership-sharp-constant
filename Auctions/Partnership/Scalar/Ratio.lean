/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Boundary
import Auctions.Partnership.Extremal.Numeric
import Auctions.Partnership.Law.SevenEighths

/-!
# The ratio of the family at equal shares and its infimum `B (1 / 2)`

For `0 < x < 1 / 2` and `0 < k < 1` the bound `UB (1 / 2) x k / FB (1 / 2) x k` of the family is
the ratio `psi (x ^ k) (x ^ k) / Dxy x x k` of the scalar problem on its diagonal
(`Extremal.UB_div_FB_half_eq`), and `B (1 / 2)` is the infimum of these ratios.  This file
collects the facts about this infimum that need no computation.

## Main statements

* `Extremal.DAB_rpow`: `DAB (x ^ k) (y ^ k) k = Dxy x y k`, the passage between the
  coordinates `(x, y, k)` and the atom masses.
* `Extremal.Dxy_diag_pos`, `Extremal.le_UB_div_FB_half_iff`, `Extremal.UB_div_FB_half_le_iff`:
  the denominator is positive on the diagonal, so a bound on the ratio is an inequality between
  `psi` and a multiple of `Dxy`.
* `Extremal.bddBelow_ratio_half`: the set of ratios is bounded below.
* `Extremal.B_half_le_UB_div_FB`, `Extremal.B_half_mul_Dxy_diag_le_psi`: `B (1 / 2)` is at most
  each ratio.
* `Extremal.seven_eighths_le_B_half`, `Extremal.B_half_le`:
  `7 / 8 ≤ B (1 / 2) ≤ 968582 / 10 ^ 6`.
-/

open Set

namespace Auctions

namespace Extremal

open LawTwoPartner

variable {x y k : ℝ}

/-- For `0 ≤ x` and `k ≠ 0`, `(x ^ k) ^ (1 / k) = x`. -/
theorem rpow_rpow_one_div (hx : 0 ≤ x) (hk : k ≠ 0) : (x ^ k) ^ (1 / k) = x := by
  rw [one_div, Real.rpow_rpow_inv hx hk]

/-- The denominator in the atom masses, at the masses `x ^ k`, `y ^ k` of a point `(x, y, k)`
with `0 ≤ x`, `0 ≤ y` and `k ≠ 0`, is `Dxy x y k`.

Proof sketch.  `DAB A B k` is `Dxy (A ^ (1 / k)) (B ^ (1 / k)) k` by definition (`unfold DAB`);
rewrite both arguments with `rpow_rpow_one_div`. -/
theorem DAB_rpow (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : k ≠ 0) : DAB (x ^ k) (y ^ k) k = Dxy x y k := by
  unfold DAB
  rw [rpow_rpow_one_div hx hk, rpow_rpow_one_div hy hk]

/-- On the diagonal the denominator is positive at the parameters of the family: for
`0 < x < 1 / 2` and `0 < k < 1`, `0 < Dxy x x k`.

Proof sketch.  `Dxy_diag hx hx2 hk hk1` rewrites it as `2 * (1 - k) * FB (1 / 2) x k`;
`FB_pos hx hx2 hk hk1 ⟨by norm_num, by norm_num⟩` and `0 < 1 - k`; `positivity` or `mul_pos`. -/
theorem Dxy_diag_pos (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) :
    0 < Dxy x x k := by
  rw [Dxy_diag hx hx2 hk hk1]
  have hF := FB_pos hx hx2 hk hk1 (q := 1 / 2) ⟨by norm_num, by norm_num⟩
  have h1 : 0 < 1 - k := by linarith
  positivity

/-- A lower bound on the ratio of the family at equal shares is the scalar inequality on the
diagonal: for `0 < x < 1 / 2`, `0 < k < 1` and every `c`,
`c ≤ UB (1 / 2) x k / FB (1 / 2) x k` if and only if `c * Dxy x x k ≤ psi (x ^ k) (x ^ k)`.

Proof sketch.  Rewrite the ratio with `UB_div_FB_half_eq hx hx2 hk hk1`; then
`le_div_iff₀ (Dxy_diag_pos hx hx2 hk hk1)`. -/
theorem le_UB_div_FB_half_iff {c : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) :
    c ≤ UB (1 / 2) x k / FB (1 / 2) x k ↔ c * Dxy x x k ≤ psi (x ^ k) (x ^ k) := by
  rw [UB_div_FB_half_eq hx hx2 hk hk1, le_div_iff₀ (Dxy_diag_pos hx hx2 hk hk1)]

/-- An upper bound on the ratio of the family at equal shares: for `0 < x < 1 / 2`,
`0 < k < 1` and every `c`, `UB (1 / 2) x k / FB (1 / 2) x k ≤ c` if and only if
`psi (x ^ k) (x ^ k) ≤ c * Dxy x x k`.

Proof sketch.  Rewrite the ratio with `UB_div_FB_half_eq hx hx2 hk hk1`; then
`div_le_iff₀ (Dxy_diag_pos hx hx2 hk hk1)`. -/
theorem UB_div_FB_half_le_iff {c : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) :
    UB (1 / 2) x k / FB (1 / 2) x k ≤ c ↔ psi (x ^ k) (x ^ k) ≤ c * Dxy x x k := by
  rw [UB_div_FB_half_eq hx hx2 hk hk1, div_le_iff₀ (Dxy_diag_pos hx hx2 hk hk1)]

/-- The bounds `UB (1 / 2) x k / FB (1 / 2) x k` of the family over the parameters
`0 < x < 1 / 2`, `0 < k < 1` are bounded below (by `rho (1 / 2)`).

Proof sketch.  The lower bound is `rho (1 / 2)`: `rintro _ ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩` and
`rho_le_UB_div_FB ⟨by norm_num, by norm_num⟩ h1 h2 h3 h4`. -/
theorem bddBelow_ratio_half :
    BddBelow ((fun p : ℝ × ℝ => UB (1 / 2) p.1 p.2 / FB (1 / 2) p.1 p.2) '' params) := by
  refine ⟨rho (1 / 2), ?_⟩
  rintro _ ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
  exact rho_le_UB_div_FB ⟨by norm_num, by norm_num⟩ h1 h2 h3 h4

/-- `B (1 / 2)` is at most the bound of the family at each parameter point: for
`0 < x < 1 / 2` and `0 < k < 1`, `B (1 / 2) ≤ UB (1 / 2) x k / FB (1 / 2) x k`.

Proof sketch.  `csInf_le bddBelow_ratio_half ⟨(x, k), ⟨hx, hx2, hk, hk1⟩, rfl⟩`; `B` is the
infimum of this image by definition (`unfold B`, or the term is accepted up to unfolding). -/
theorem B_half_le_UB_div_FB (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) :
    B (1 / 2) ≤ UB (1 / 2) x k / FB (1 / 2) x k := by
  exact csInf_le bddBelow_ratio_half ⟨(x, k), ⟨hx, hx2, hk, hk1⟩, rfl⟩

/-- `B (1 / 2) ≤ 968582 / 10 ^ 6`, by the parameter point `x₀ = (11 / 13) ^ 13`, `k₀ = 1 / 13`
of `Auctions.Partnership.Extremal.Numeric`.

Proof sketch.  As in `rho_half_le`: `B_half_le_UB_div_FB x₀_pos x₀_lt_half (by norm_num [k₀])
(by norm_num [k₀])`, then `rw [UB_half]`, `FB_half_ge` with `0 < FB (1 / 2) x₀ k₀`,
`div_le_iff₀` and `nlinarith` (or `linarith` after multiplying out). -/
theorem B_half_le : B (1 / 2) ≤ 968582 / 1000000 := by
  have h := B_half_le_UB_div_FB x₀_pos x₀_lt_half (by norm_num [k₀] : (0 : ℝ) < k₀)
    (by norm_num [k₀] : k₀ < 1)
  rw [UB_half] at h
  have hF := FB_half_ge
  have hpos : (0 : ℝ) < FB (1 / 2) x₀ k₀ := lt_of_lt_of_le (by norm_num) hF
  refine h.trans ?_
  rw [div_le_iff₀ hpos]
  nlinarith

/-- `7 / 8 ≤ B (1 / 2)`: the lower bound `7 / 8 ≤ rho (1 / 2)` and `rho (1 / 2) ≤ B (1 / 2)`.

Proof sketch.  `seven_eighths_le_rho_half.trans (rho_le_B ⟨by norm_num, by norm_num⟩)`. -/
theorem seven_eighths_le_B_half : 7 / 8 ≤ B (1 / 2) := by
  exact seven_eighths_le_rho_half.trans (rho_le_B ⟨by norm_num, by norm_num⟩)

/-- The scalar inequality on the diagonal at the constant `B (1 / 2)`, at the parameters of the
family: for `0 < x < 1 / 2` and `0 < k < 1`, `B (1 / 2) * Dxy x x k ≤ psi (x ^ k) (x ^ k)`.

Proof sketch.  `(le_UB_div_FB_half_iff hx hx2 hk hk1).1 (B_half_le_UB_div_FB hx hx2 hk hk1)`. -/
theorem B_half_mul_Dxy_diag_le_psi (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) :
    B (1 / 2) * Dxy x x k ≤ psi (x ^ k) (x ^ k) := by
  exact (le_UB_div_FB_half_iff hx hx2 hk hk1).1 (B_half_le_UB_div_FB hx hx2 hk hk1)

/-- Sanity check: `B (1 / 2)` is by definition the infimum of the set of
`bddBelow_ratio_half`. -/
example :
    B (1 / 2) = sInf ((fun p : ℝ × ℝ => UB (1 / 2) p.1 p.2 / FB (1 / 2) p.1 p.2) '' params) :=
  rfl

/-- Sanity check: `DAB` at the atom masses is `Dxy` at their powers `1 / k`, by definition. -/
example (A B k : ℝ) : DAB A B k = Dxy (A ^ (1 / k)) (B ^ (1 / k)) k := rfl

/-- Sanity check: the hypothesis `k ≠ 0` of `rpow_rpow_one_div` is needed: for `k = 0` the left
side is `1` for every `x`. -/
example (x : ℝ) : (x ^ (0 : ℝ)) ^ (1 / (0 : ℝ)) = 1 := by
  simp

/-- Sanity check: the constants of the boundary statement and of the family point are ordered,
`7 / 8 ≤ 968582 / 10 ^ 6 ≤ 31 / 32`. -/
example : (7 / 8 : ℝ) ≤ 968582 / 1000000 ∧ (968582 / 1000000 : ℝ) ≤ 31 / 32 := by
  constructor <;> norm_num

end Extremal

end Auctions
