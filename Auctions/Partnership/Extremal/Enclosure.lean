/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Main

/-!
# Twelve digits of `B (1 / 2)`

`968579669716 / 10 ^ 12 ≤ B (1 / 2) ≤ 968579669717 / 10 ^ 12` (`Extremal.B_half_enclosure`),
where `B (1 / 2)` is the infimum of the bounds `UB (1 / 2) x k / FB (1 / 2) x k` of the family
over `0 < x < 1 / 2`, `0 < k < 1`.

* Lower bound (`B_half_lower`).  Every bound of the family is at least
  `968579669716 / 10 ^ 12`: on the diagonal of the scalar problem the inequality
  `968579669716 / 10 ^ 12 * Dxy x x k ≤ psi (x ^ k) (x ^ k)` holds for all `x ∈ [0, 1]`,
  `0 < k < 1` (`mul_Dxy_diag_le_psi_of_le`), by `Scalar.diag_cover` where
  `1 / 2 ≤ x ^ k`, `1 / 32 ≤ k ≤ 1 / 2` and `x < 1 / 2`, and by `mul_Dxy_le_psi_of_not_box`
  elsewhere (in particular where `x ≥ 1 / 2`).
* Upper bound (`B_half_upper`).  At the atom mass `a₁` and the exponent `k₁` of
  `Scalar.upper_point`, the pair `(x₁, k₁)` with `x₁ = a₁ ^ (1 / k₁)` is a parameter point of
  the family (`x₁_k₁_mem_params`), and its bound is at most `968579669717 / 10 ^ 12`
  (`UB_div_FB_half_x₁_k₁_le`).
-/

open Set

namespace Auctions

namespace Extremal

/-- The scalar inequality on the diagonal at every constant at most `968579669716 / 10 ^ 12`:
for `x ∈ [0, 1]` and `0 < k < 1`, `c * Dxy x x k ≤ psi (x ^ k) (x ^ k)`.

Proof sketch.  `0 ≤ Dxy x x k` (`Dxy_nonneg`), so it suffices to take
`c = 968579669716 / 10 ^ 12` (`mul_le_mul_of_nonneg_right hc`).  `by_cases` on the box
`1 / 2 ≤ x ^ k ∧ 1 / 2 ≤ x ^ k ∧ 1 / 32 ≤ k ∧ k ≤ 1 / 2 ∧ x + x < 1`.  Inside it:
`Scalar.diag_cover` at `(x ^ k, k)` (with `x ^ k ≤ 1` from `rpow_mem_Icc_zero_one`), and
`DAB (x ^ k) (x ^ k) k = Dxy x x k` by `DAB_rpow`.  Outside it:
`mul_Dxy_le_psi_of_not_box (by norm_num)`. -/
theorem mul_Dxy_diag_le_psi_of_le {c x k : ℝ} (hc : c ≤ 968579669716 / 10 ^ 12)
    (hx : x ∈ Icc (0:ℝ) 1) (hk : k ∈ Ioo (0:ℝ) 1) :
    c * Dxy x x k ≤ psi (x ^ k) (x ^ k) := by
  have hD := Dxy_nonneg hx hx hk
  have hc' : c * Dxy x x k ≤ 968579669716 / 10 ^ 12 * Dxy x x k :=
    mul_le_mul_of_nonneg_right hc hD
  refine hc'.trans ?_
  by_cases hbox : 1 / 2 ≤ x ^ k ∧ 1 / 2 ≤ x ^ k ∧ 1 / 32 ≤ k ∧ k ≤ 1 / 2 ∧ x + x < 1
  · obtain ⟨hA, -, hk1, hk2, -⟩ := hbox
    have h1 := Scalar.diag_cover ⟨hA, (rpow_mem_Icc_zero_one hx hk.1.le).2⟩ ⟨hk1, hk2⟩
    rwa [DAB_rpow hx.1 hx.1 hk.1.ne'] at h1
  · exact mul_Dxy_le_psi_of_not_box (by norm_num) hx hx hk hbox

/-- `968579669716 / 10 ^ 12 ≤ B (1 / 2)`: every bound `UB (1 / 2) x k / FB (1 / 2) x k` of the
family with `0 < x < 1 / 2`, `0 < k < 1` is at least `968579669716 / 10 ^ 12`.

Proof sketch.  `le_csInf (params_nonempty.image _)`; for a point `⟨h1, h2, h3, h4⟩` of
`params`, `(le_UB_div_FB_half_iff h1 h2 h3 h4).2` reduces the claim to
`mul_Dxy_diag_le_psi_of_le le_rfl`. -/
theorem B_half_lower : (968579669716 / 10 ^ 12 : ℝ) ≤ B (1 / 2) := by
  refine le_csInf (params_nonempty.image _) ?_
  rintro _ ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
  exact (le_UB_div_FB_half_iff h1 h2 h3 h4).2
    (mul_Dxy_diag_le_psi_of_le le_rfl ⟨h1.le, by linarith⟩ ⟨h3, h4⟩)

/-- The atom mass of the point of `Scalar.upper_point`. -/
noncomputable def a₁ : ℝ := 1903315921165105 / 2 ^ 51

/-- The exponent of the point of `Scalar.upper_point`. -/
noncomputable def k₁ : ℝ := 5588413287807867 / 2 ^ 56

/-- The parameter `x` of the family at the point of `Scalar.upper_point`: `x₁ ^ k₁ = a₁`. -/
noncomputable def x₁ : ℝ := a₁ ^ (1 / k₁)

/-- `a₁ ∈ [163/200, 7/8]`. -/
theorem a₁_mem : a₁ ∈ Icc (163 / 200 : ℝ) (7 / 8) :=
  Scalar.upper_point_mem.1

/-- `k₁ ∈ [3/50, 1/10]`. -/
theorem k₁_mem : k₁ ∈ Icc (3 / 50 : ℝ) (1 / 10) :=
  Scalar.upper_point_mem.2

/-- The pair `(x₁, k₁)` is a parameter point of the family: `0 < x₁ < 1 / 2`, `0 < k₁ < 1`. -/
theorem x₁_k₁_mem_params : (x₁, k₁) ∈ params :=
  rpow_one_div_mem_params_of_core a₁_mem k₁_mem

/-- The bound of the family at `(x₁, k₁)` is at most `968579669717 / 10 ^ 12`.

Proof sketch.  `UB_div_FB_half_eq_of_core a₁_mem k₁_mem` rewrites the bound as
`psi a₁ a₁ / DAB a₁ a₁ k₁` (`x₁` is `a₁ ^ (1 / k₁)` by definition);
`div_le_iff₀ (DAB_diag_pos_of_core a₁_mem k₁_mem)`; the remaining inequality is
`Scalar.upper_point` (`a₁`, `k₁` unfold to its numbers). -/
theorem UB_div_FB_half_x₁_k₁_le :
    UB (1 / 2) x₁ k₁ / FB (1 / 2) x₁ k₁ ≤ 968579669717 / 10 ^ 12 := by
  have h : UB (1 / 2) x₁ k₁ / FB (1 / 2) x₁ k₁ = psi a₁ a₁ / DAB a₁ a₁ k₁ :=
    UB_div_FB_half_eq_of_core a₁_mem k₁_mem
  rw [h, div_le_iff₀ (DAB_diag_pos_of_core a₁_mem k₁_mem)]
  exact Scalar.upper_point

/-- `B (1 / 2) ≤ 968579669717 / 10 ^ 12`.

Proof sketch.  `B_half_le_UB_div_FB` at the four inequalities of `x₁_k₁_mem_params`, then
`UB_div_FB_half_x₁_k₁_le`. -/
theorem B_half_upper : B (1 / 2) ≤ 968579669717 / 10 ^ 12 := by
  have hp := x₁_k₁_mem_params
  have h : B (1 / 2) ≤ UB (1 / 2) x₁ k₁ / FB (1 / 2) x₁ k₁ :=
    B_half_le_UB_div_FB hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  exact h.trans UB_div_FB_half_x₁_k₁_le

/-- **Headline** Twelve digits of the infimum `B (1 / 2)` of the bounds
`UB (1 / 2) x k / FB (1 / 2) x k` of the family over `0 < x < 1 / 2`, `0 < k < 1`:
`968579669716 / 10 ^ 12 ≤ B (1 / 2) ≤ 968579669717 / 10 ^ 12`.

Proof sketch.  `⟨B_half_lower, B_half_upper⟩`. -/
theorem B_half_enclosure :
    (968579669716 / 10 ^ 12 : ℝ) ≤ B (1 / 2) ∧ B (1 / 2) ≤ 968579669717 / 10 ^ 12 := by
  exact ⟨B_half_lower, B_half_upper⟩

/-- Sanity check: the two bounds differ by `10 ^ (-12)`, and both are below the constant
`968582 / 10 ^ 6` of the outer cover and below `31 / 32`. -/
example : (968579669717 / 10 ^ 12 : ℝ) - 968579669716 / 10 ^ 12 = 1 / 10 ^ 12 ∧
    (968579669717 / 10 ^ 12 : ℝ) < 968582 / 1000000 ∧ (968582 / 1000000 : ℝ) ≤ 31 / 32 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Sanity check: `x₁ ^ k₁ = a₁`, so `a₁` is the atom mass of the law with parameters
`(x₁, k₁)`. -/
example : x₁ ^ k₁ = a₁ :=
  rpow_one_div_rpow (by norm_num [k₁]) (by norm_num [a₁])

/-- Sanity check: `B (1 / 2)` lies strictly between `7 / 8` and `31 / 32`. -/
example : (7 / 8 : ℝ) < B (1 / 2) ∧ B (1 / 2) < 31 / 32 :=
  ⟨lt_of_lt_of_le (by norm_num) B_half_enclosure.1,
    lt_of_le_of_lt B_half_enclosure.2 (by norm_num)⟩

end Extremal

end Auctions
