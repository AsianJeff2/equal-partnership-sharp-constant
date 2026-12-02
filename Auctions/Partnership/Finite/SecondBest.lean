/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Finite.Model

/-!
# The second best of a finite instance is a supremum of a nonempty bounded set

For a finite instance `I` (`Auctions.FinPartnership.Instance`):

* `Instance.pos_left`, `Instance.pos_right`: both partners have at least one type;
* `Instance.gains_le_fb`: the gains of a rule with values in `[0, 1]` are at most the first best;
* `Instance.isFeasible_half`: the rule that leaves the shares unchanged is feasible with zero
  utilities, and its gains vanish (`Instance.gains_half`);
* `Instance.bddAbove_feasibleGains`, `Instance.zero_mem_feasibleGains`: the set of feasible
  gains is bounded above and contains `0`;
* `Instance.gains_le_secondBest`, `Instance.secondBest_nonneg`, `Instance.secondBest_le_fb`.
-/

open Finset

namespace Auctions

namespace FinPartnership

namespace Instance

variable {n m : ℕ} (I : Instance n m)

/-- Partner `0` has at least one type, because the probabilities sum to one. -/
theorem pos_left (I : Instance n m) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    have h1 := I.sum_p
    simp at h1
  · exact h

/-- Partner `1` has at least one type, because the probabilities sum to one. -/
theorem pos_right (I : Instance n m) : 0 < m := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h
    have h1 := I.sum_q
    simp at h1
  · exact h

/-- The probabilities of partner `0` are anchor weights. -/
theorem p_mem_anchors : I.p ∈ anchors n :=
  ⟨fun i => (I.p_pos i).le, I.sum_p⟩

/-- The probabilities of partner `1` are anchor weights. -/
theorem q_mem_anchors : I.q ∈ anchors m :=
  ⟨fun j => (I.q_pos j).le, I.sum_q⟩

/-- The gains of a rule with values in `[0, 1]` are at most the first best.

Proof sketch. Unfold `gains`, `fb`; `Finset.sum_le_sum` twice.  For each pair,
`(y i j - 1 / 2) * (I.a i - I.b j) ≤ |I.a i - I.b j| / 2` because `|y i j - 1 / 2| ≤ 1 / 2`
(`abs_le`, `hy i j`): `le_abs_self`, `abs_mul`, `mul_le_mul_of_nonneg_right`; then multiply by
`I.p i * I.q j ≥ 0` (`mul_nonneg`, `I.p_pos`, `I.q_pos`) and rearrange with `mul_assoc`,
`mul_div_assoc` (or `nlinarith` after `rcases abs_cases (I.a i - I.b j)`). -/
theorem gains_le_fb {y : Fin n → Fin m → ℝ} (hy : ∀ i j, 0 ≤ y i j ∧ y i j ≤ 1) :
    I.gains y ≤ I.fb := by
  unfold gains fb
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hpq : 0 ≤ I.p i * I.q j := mul_nonneg (I.p_pos i).le (I.q_pos j).le
  obtain ⟨h0, h1⟩ := hy i j
  have key : (y i j - 1 / 2) * (I.a i - I.b j) ≤ |I.a i - I.b j| / 2 := by
    rcases abs_cases (I.a i - I.b j) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> nlinarith
  calc I.p i * I.q j * (y i j - 1 / 2) * (I.a i - I.b j)
      = I.p i * I.q j * ((y i j - 1 / 2) * (I.a i - I.b j)) := by ring
    _ ≤ I.p i * I.q j * (|I.a i - I.b j| / 2) := mul_le_mul_of_nonneg_left key hpq
    _ = I.p i * I.q j * |I.a i - I.b j| / 2 := by ring

/-- The net shares of partner `0` vanish for the rule that leaves the shares unchanged.

Proof sketch. Unfold `slope₀`; `← Finset.sum_mul`, `I.sum_q`, `norm_num`. -/
theorem slope₀_half (i : Fin n) : I.slope₀ (fun _ _ => (1 / 2 : ℝ)) i = 0 := by
  unfold slope₀
  rw [← Finset.sum_mul, I.sum_q]
  norm_num

/-- The net shares of partner `1` vanish for the rule that leaves the shares unchanged.

Proof sketch. Unfold `slope₁`; `← Finset.sum_mul`, `I.sum_p`, `norm_num`. -/
theorem slope₁_half (j : Fin m) : I.slope₁ (fun _ _ => (1 / 2 : ℝ)) j = 0 := by
  unfold slope₁
  rw [← Finset.sum_mul, I.sum_p]
  norm_num

/-- The gains of the rule that leaves the shares unchanged vanish.

Proof sketch. Unfold `gains`; every term has the factor `1 / 2 - 1 / 2`
(`sub_self`, `mul_zero`, `zero_mul`, `Finset.sum_const_zero`; `simp` does it). -/
theorem gains_half : I.gains (fun _ _ => (1 / 2 : ℝ)) = 0 := by
  unfold gains
  simp

/-- The rule that leaves the shares unchanged is feasible with zero utilities.

Proof sketch. `refine ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, fun _ => le_rfl, fun _ => le_rfl,
?_, ?_, ?_⟩`.  The incentive constraints read `0 + 0 * _ ≤ 0` after `slope₀_half`,
`slope₁_half` (`simp`); the budget reads `0 + 0 ≤ 0` after `gains_half` (`simp`). -/
theorem isFeasible_half :
    I.IsFeasible (fun _ _ => (1 / 2 : ℝ)) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ _ => ⟨by norm_num, by norm_num⟩, fun _ => le_rfl, fun _ => le_rfl,
    ?_, ?_, ?_⟩
  · intro i i'
    rw [I.slope₀_half]
    simp
  · intro j j'
    rw [I.slope₁_half]
    simp
  · rw [I.gains_half]
    simp

/-- Zero is a feasible value of the gains. -/
theorem zero_mem_feasibleGains : (0 : ℝ) ∈ I.feasibleGains :=
  ⟨_, _, _, I.isFeasible_half, I.gains_half⟩

/-- The feasible gains are bounded above by the first best. -/
theorem bddAbove_feasibleGains : BddAbove I.feasibleGains := by
  refine ⟨I.fb, ?_⟩
  rintro g ⟨y, u₀, u₁, h, rfl⟩
  exact I.gains_le_fb h.1

/-- The gains of a feasible rule are at most the second best. -/
theorem gains_le_secondBest {y : Fin n → Fin m → ℝ} {u₀ : Fin n → ℝ} {u₁ : Fin m → ℝ}
    (h : I.IsFeasible y u₀ u₁) : I.gains y ≤ I.secondBest :=
  le_csSup I.bddAbove_feasibleGains ⟨y, u₀, u₁, h, rfl⟩

/-- The second best is nonnegative. -/
theorem secondBest_nonneg : 0 ≤ I.secondBest :=
  le_csSup I.bddAbove_feasibleGains I.zero_mem_feasibleGains

/-- The second best is at most the first best. -/
theorem secondBest_le_fb : I.secondBest ≤ I.fb := by
  refine csSup_le ⟨0, I.zero_mem_feasibleGains⟩ ?_
  rintro g ⟨y, u₀, u₁, h, rfl⟩
  exact I.gains_le_fb h.1

end Instance

end FinPartnership

end Auctions
