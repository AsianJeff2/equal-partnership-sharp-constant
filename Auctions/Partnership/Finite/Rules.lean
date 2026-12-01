/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Finite.SideRent
import Auctions.Partnership.Finite.SecondBest

/-!
# The rules with nondecreasing interim net shares form a convex set

For a finite instance `I` (`Auctions.FinPartnership.Instance`), the interim net shares, the
gains, the rents at fixed anchor weights and the Lagrangian are affine in the rule
(`Instance.slope₀_combo`, `Instance.slope₁_combo`, `Instance.gains_combo`,
`Instance.rent₀_combo`, `Instance.rent₁_combo`, `Instance.lagrangian_combo`), and the set
`I.monotoneRules` is convex (`Instance.convex_monotoneRules`) and contains the rule that leaves
the shares unchanged (`Instance.half_mem_monotoneRules`).
-/

open Finset

namespace Auctions

namespace FinPartnership

namespace Instance

variable {n m : ℕ} (I : Instance n m)

/-- The rule that leaves the shares unchanged has nondecreasing interim net shares.

Proof sketch. `refine ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, fun i i' _ => ?_,
fun j j' _ => ?_⟩`; both net shares vanish identically (`slope₀_half`, `slope₁_half`), so the
two inequalities are `le_rfl` after rewriting. -/
theorem half_mem_monotoneRules : (fun _ _ => (1 / 2 : ℝ)) ∈ I.monotoneRules := by
  refine ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, fun i i' _ => ?_, fun j j' _ => ?_⟩
  · rw [I.slope₀_half, I.slope₀_half]
  · rw [I.slope₁_half, I.slope₁_half]

/-- Partner `0`'s interim net shares are affine in the rule.

Proof sketch. `funext i`; unfold `slope₀`; `Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`,
`mul_add`, `Finset.sum_add_distrib`, and `← Finset.mul_sum` after `mul_left_comm`; the
constants match because `s + t = 1` (`linear_combination (1 / 2 : ℝ) * hst`, up to sign). -/
theorem slope₀_combo (y y' : Fin n → Fin m → ℝ) {s t : ℝ} (hst : s + t = 1) :
    I.slope₀ (s • y + t • y') = s • I.slope₀ y + t • I.slope₀ y' := by
  funext i
  simp only [slope₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have h1 : ∑ j, I.q j * (s * y i j) = s * ∑ j, I.q j * y i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ j, I.q j * (t * y' i j) = t * ∑ j, I.q j * y' i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]
  linear_combination ((1 / 2 : ℝ)) * hst

/-- Partner `1`'s interim net shares are affine in the rule.

Proof sketch. As `slope₀_combo`, with `slope₁`. -/
theorem slope₁_combo (y y' : Fin n → Fin m → ℝ) {s t : ℝ} (hst : s + t = 1) :
    I.slope₁ (s • y + t • y') = s • I.slope₁ y + t • I.slope₁ y' := by
  funext j
  simp only [slope₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have h1 : ∑ i, I.p i * (s * y i j) = s * ∑ i, I.p i * y i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have h2 : ∑ i, I.p i * (t * y' i j) = t * ∑ i, I.p i * y' i j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2]
  linear_combination (-(1 / 2 : ℝ)) * hst

/-- The gains are affine in the rule.

Proof sketch. Unfold `gains`; `Finset.mul_sum`, `← Finset.sum_add_distrib` (twice each) and
`Finset.sum_congr rfl`.  For each pair,
`s * y i j + t * y' i j - 1 / 2 = s * (y i j - 1 / 2) + t * (y' i j - 1 / 2)` because
`s + t = 1`; close with `linear_combination` (a multiple of `hst`). -/
theorem gains_combo (y y' : Fin n → Fin m → ℝ) {s t : ℝ} (hst : s + t = 1) :
    I.gains (s • y + t • y') = s * I.gains y + t * I.gains y' := by
  unfold gains
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ((1 / 2 : ℝ) * I.p i * I.q j * (I.a i - I.b j)) * hst

/-- Partner `0`'s rent at fixed anchor weights is affine in the rule. -/
theorem rent₀_combo (y y' : Fin n → Fin m → ℝ) (M₀ : Fin n → ℝ) {s t : ℝ} (hst : s + t = 1) :
    I.rent₀ (s • y + t • y') M₀ = s * I.rent₀ y M₀ + t * I.rent₀ y' M₀ := by
  unfold rent₀
  rw [I.slope₀_combo y y' hst, sideRent_combo]

/-- Partner `1`'s rent at fixed anchor weights is affine in the rule. -/
theorem rent₁_combo (y y' : Fin n → Fin m → ℝ) (M₁ : Fin m → ℝ) {s t : ℝ} (hst : s + t = 1) :
    I.rent₁ (s • y + t • y') M₁ = s * I.rent₁ y M₁ + t * I.rent₁ y' M₁ := by
  unfold rent₁
  rw [I.slope₁_combo y y' hst, sideRent_combo]

/-- The Lagrangian at a fixed multiplier and fixed anchor weights is affine in the rule. -/
theorem lagrangian_combo (κ : ℝ) (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ) (y y' : Fin n → Fin m → ℝ)
    {s t : ℝ} (hst : s + t = 1) :
    I.lagrangian κ M₀ M₁ (s • y + t • y') =
      s * I.lagrangian κ M₀ M₁ y + t * I.lagrangian κ M₀ M₁ y' := by
  unfold lagrangian
  rw [I.gains_combo y y' hst, I.rent₀_combo y y' M₀ hst, I.rent₁_combo y y' M₁ hst]
  ring

/-- The rules with values in `[0, 1]` and nondecreasing interim net shares form a convex set.

Proof sketch. `intro y hy y' hy' s t hs ht hst`.  Values: `0 ≤ s * y i j + t * y' i j`
(`add_nonneg`, `mul_nonneg`) and `s * y i j + t * y' i j ≤ s * 1 + t * 1 = 1`
(`add_le_add`, `mul_le_mul_of_nonneg_left`).  Net shares: rewrite with `slope₀_combo`,
`slope₁_combo`; for `i ≤ i'` the inequality is
`s * X i + t * X' i ≤ s * X i' + t * X' i'` (`Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`),
from `hy.2.1`, `hy'.2.1` (respectively `hy.2.2`, `hy'.2.2`) and `mul_le_mul_of_nonneg_left`. -/
theorem convex_monotoneRules : Convex ℝ I.monotoneRules := by
  intro y hy y' hy' s t hs ht hst
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    obtain ⟨h0, h1⟩ := hy.1 i j
    obtain ⟨h0', h1'⟩ := hy'.1 i j
    constructor
    · positivity
    · nlinarith [mul_le_mul_of_nonneg_left h1 hs, mul_le_mul_of_nonneg_left h1' ht]
  · rw [I.slope₀_combo y y' hst]
    intro i i' hii'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy.2.1 hii') hs)
      (mul_le_mul_of_nonneg_left (hy'.2.1 hii') ht)
  · rw [I.slope₁_combo y y' hst]
    intro j j' hjj'
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hy.2.2 hjj') hs)
      (mul_le_mul_of_nonneg_left (hy'.2.2 hjj') ht)

end Instance

end FinPartnership

end Auctions
