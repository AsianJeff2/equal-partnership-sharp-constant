/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Finite.SideRent

/-!
# The rules with nondecreasing interim net shares form a compact set

For a finite instance `I` (`Auctions.FinPartnership.Instance`), the interim net shares, the
gains, the rents at fixed anchor weights and the Lagrangian are continuous functions of the
rule (`Instance.continuous_slope₀`, `Instance.continuous_slope₁`, `Instance.continuous_gains`,
`Instance.continuous_rent₀`, `Instance.continuous_rent₁`,
`Instance.continuous_lagrangian_rule`), and the set `I.monotoneRules` is closed and compact
(`Instance.isClosed_monotoneRules`, `Instance.isCompact_monotoneRules`).
-/

open Finset

namespace Auctions

namespace FinPartnership

namespace Instance

variable {n m : ℕ} (I : Instance n m)

/-- Partner `0`'s interim net shares are continuous in the rule.

Proof sketch. `continuous_pi fun i => ?_`; unfold `slope₀`; `Continuous.sub` of
`continuous_finsetSum` (terms `continuous_const.mul ((continuous_apply j).comp
(continuous_apply i))`) and `continuous_const`.  `fun_prop` may do it after `unfold slope₀`. -/
theorem continuous_slope₀ : Continuous fun y : Fin n → Fin m → ℝ => I.slope₀ y := by
  refine continuous_pi fun i => ?_
  unfold slope₀
  fun_prop

/-- Partner `1`'s interim net shares are continuous in the rule.

Proof sketch. As `continuous_slope₀`, with `slope₁`. -/
theorem continuous_slope₁ : Continuous fun y : Fin n → Fin m → ℝ => I.slope₁ y := by
  refine continuous_pi fun j => ?_
  unfold slope₁
  fun_prop

/-- The gains are continuous in the rule.

Proof sketch. Unfold `gains`; `continuous_finsetSum` twice; each term is
`(continuous_const.mul (((continuous_apply j).comp (continuous_apply i)).sub
continuous_const)).mul continuous_const`.  `fun_prop` may do it after `unfold gains`. -/
theorem continuous_gains : Continuous fun y : Fin n → Fin m → ℝ => I.gains y := by
  unfold gains
  fun_prop

/-- Partner `0`'s rent at fixed anchor weights is continuous in the rule. -/
theorem continuous_rent₀ (M₀ : Fin n → ℝ) :
    Continuous fun y : Fin n → Fin m → ℝ => I.rent₀ y M₀ :=
  (continuous_sideRent_share I.a I.p M₀).comp I.continuous_slope₀

/-- Partner `1`'s rent at fixed anchor weights is continuous in the rule. -/
theorem continuous_rent₁ (M₁ : Fin m → ℝ) :
    Continuous fun y : Fin n → Fin m → ℝ => I.rent₁ y M₁ :=
  (continuous_sideRent_share I.b I.q M₁).comp I.continuous_slope₁

/-- The Lagrangian at a fixed multiplier and fixed anchor weights is continuous in the rule. -/
theorem continuous_lagrangian_rule (κ : ℝ) (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ) :
    Continuous fun y : Fin n → Fin m → ℝ => I.lagrangian κ M₀ M₁ y := by
  unfold lagrangian
  exact I.continuous_gains.add (continuous_const.mul
    ((I.continuous_gains.sub (I.continuous_rent₀ M₀)).sub (I.continuous_rent₁ M₁)))

/-- The set of rules with values in `[0, 1]` and nondecreasing interim net shares is closed.

Proof sketch. Write the set as the intersection of three closed sets
(`Set.ofPred_and`, `IsClosed.inter`).  Values: `isClosed_iInter` over `i` and `j` of
`{y | 0 ≤ y i j} ∩ {y | y i j ≤ 1}` (`isClosed_le` with `continuous_const` and
`(continuous_apply j).comp (continuous_apply i)`), after `Set.ofPred_forall`.  Net shares:
`Monotone (I.slope₀ y)` is `∀ i i', i ≤ i' → I.slope₀ y i ≤ I.slope₀ y i'`; `isClosed_iInter`
three times with `isClosed_le` applied to `(continuous_apply i).comp I.continuous_slope₀` and
`(continuous_apply i').comp I.continuous_slope₀`; the same for `slope₁`. -/
theorem isClosed_monotoneRules : IsClosed I.monotoneRules := by
  have hbox : IsClosed {y : Fin n → Fin m → ℝ | ∀ i j, 0 ≤ y i j ∧ y i j ≤ 1} := by
    simp only [Set.ofPred_forall, Set.ofPred_and]
    refine isClosed_iInter fun i => isClosed_iInter fun j => IsClosed.inter ?_ ?_
    · exact isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
    · exact isClosed_le ((continuous_apply j).comp (continuous_apply i)) continuous_const
  have h₀ : IsClosed {y : Fin n → Fin m → ℝ | Monotone (I.slope₀ y)} := by
    simp only [Monotone, Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun i' => isClosed_iInter fun _ => ?_
    exact isClosed_le ((continuous_apply i).comp I.continuous_slope₀)
      ((continuous_apply i').comp I.continuous_slope₀)
  have h₁ : IsClosed {y : Fin n → Fin m → ℝ | Monotone (I.slope₁ y)} := by
    simp only [Monotone, Set.ofPred_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun j' => isClosed_iInter fun _ => ?_
    exact isClosed_le ((continuous_apply j).comp I.continuous_slope₁)
      ((continuous_apply j').comp I.continuous_slope₁)
  have : I.monotoneRules = {y | ∀ i j, 0 ≤ y i j ∧ y i j ≤ 1} ∩
      ({y | Monotone (I.slope₀ y)} ∩ {y | Monotone (I.slope₁ y)}) := rfl
  rw [this]
  exact hbox.inter (h₀.inter h₁)

/-- The set of rules with values in `[0, 1]` and nondecreasing interim net shares is compact.

Proof sketch. `IsCompact.of_isClosed_subset` with the compact box
`Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1` (`isCompact_univ_pi`
twice, `isCompact_Icc`), `I.isClosed_monotoneRules`, and the inclusion
`fun y hy i _ j _ => hy.1 i j`. -/
theorem isCompact_monotoneRules : IsCompact I.monotoneRules := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1))
    I.isClosed_monotoneRules ?_
  intro y hy i _ j _
  exact hy.1 i j

end Instance

end FinPartnership

end Auctions
