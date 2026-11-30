/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Benchmarks

/-!
# A weak-duality bound on the second best

For every multiplier `α ∈ [0, 1]` and every incentive compatible, individually rational, budget
balanced (or only weakly budget balanced) mechanism,

`(1 - α) * gains ≤ (1 - α) * gains + α * virtualSurplus = E[virtualGain α * p]`, which is at most
`E[max (virtualGain α) 0]`,

because the virtual surplus of such a mechanism is nonnegative (`virtualSurplus_nonneg`) and a
probability of trade lies in `[0, 1]`.  Hence `(1 - α) * secondBest ≤ E[max (virtualGain α) 0]`.
No regularity is needed, and the multiplier need not be the optimal one: this is the tool for
upper bounds on the second best of explicit pairs of distributions.

In the notation of Liu, Qin, Ren and Wang (arXiv:2606.03849) the library's `α` is `λ / (1 + λ)` for
their Lagrange multiplier `λ ≥ 0`, and the bound is weak duality for their Lagrangian
`GFT + λ Λ`.

## Main statements

* `BilateralTrade.integrable_max_virtualGain`: the positive part of the virtual gain is
  integrable.
* `BilateralTrade.one_sub_mul_gains_le_integral_max_of_virtualSurplus_nonneg`: the bound for one
  trade rule with nonnegative virtual surplus.
* `BilateralTrade.one_sub_mul_gains_le_integral_max`,
  `BilateralTrade.one_sub_mul_gains_le_integral_max_of_isWeaklyBudgetBalanced`: the bound for one
  mechanism, under budget balance and under weak budget balance.
* `BilateralTrade.one_sub_mul_secondBest_le`: the bound for the second best.
* `BilateralTrade.integral_max_virtualGain_le_prior_real`: if the virtual gain is at most `1` on
  a measurable set and nonpositive off it (on the type box), its positive part integrates to at
  most the probability of the set.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) {M : Mechanism (env S B)}

/-- The positive part of the virtual gain is integrable for the prior. -/
theorem integrable_max_virtualGain {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    Integrable (fun θ => max (virtualGain S B α θ) 0) (env S B).prior := by
  obtain ⟨C, hC⟩ := exists_abs_virtualGain_le S B
  exact (env S B).integrable_of_abs_le_on_typeBox
    ((measurable_virtualGain S B α).max measurable_const) (B := C) fun θ hθ => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (hC α hα θ hθ)) ((abs_nonneg _).trans (hC α hα θ hθ))

/-- **Weak duality for one trade rule.**  For `α ∈ [0, 1]`, `1 - α` times the gains from trade of
a measurable trade rule with nonnegative virtual surplus is at most the expected positive part of
the virtual gain at `α`. -/
theorem one_sub_mul_gains_le_integral_max_of_virtualSurplus_nonneg {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) {p : (Fin 2 → ℝ) → unitInterval} (hp : Measurable p)
    (h0 : 0 ≤ virtualSurplus S B p) :
    (1 - α) * gains S B p ≤ ∫ θ, max (virtualGain S B α θ) 0 ∂(env S B).prior := by
  obtain ⟨C, hC⟩ := exists_abs_virtualGain_le S B
  have hint : Integrable (fun θ => virtualGain S B α θ * (p θ : ℝ)) (env S B).prior :=
    integrable_mul_coe S B (measurable_virtualGain S B α) (hC α hα) hp
  calc (1 - α) * gains S B p
      ≤ (1 - α) * gains S B p + α * virtualSurplus S B p :=
        le_add_of_nonneg_right (mul_nonneg hα.1 h0)
    _ = ∫ θ, virtualGain S B α θ * (p θ : ℝ) ∂(env S B).prior :=
        (integral_virtualGain_mul S B α hp).symm
    _ ≤ _ := integral_mono hint (integrable_max_virtualGain S B hα) fun θ => by
        rcases le_total 0 (virtualGain S B α θ) with h | h
        · exact (mul_le_of_le_one_right h (p θ).2.2).trans (le_max_left _ _)
        · exact (mul_nonpos_of_nonpos_of_nonneg h (p θ).2.1).trans (le_max_right _ _)

/-- **Weak duality for one mechanism.**  For `α ∈ [0, 1]`, `1 - α` times the gains from trade of
an incentive compatible, individually rational, budget balanced mechanism is at most the expected
positive part of the virtual gain at `α`. -/
theorem one_sub_mul_gains_le_integral_max {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hBIC : M.IsBIC)
    (hIR : M.IsIR) (hBB : M.IsBudgetBalanced) :
    (1 - α) * gains S B M.alloc ≤ ∫ θ, max (virtualGain S B α θ) 0 ∂(env S B).prior :=
  one_sub_mul_gains_le_integral_max_of_virtualSurplus_nonneg S B hα M.measurable_alloc
    (virtualSurplus_nonneg S B hBIC hIR hBB)

/-- Weak duality for one mechanism under weak budget balance. -/
theorem one_sub_mul_gains_le_integral_max_of_isWeaklyBudgetBalanced {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) (hBIC : M.IsBIC) (hIR : M.IsIR) (hW : M.IsWeaklyBudgetBalanced) :
    (1 - α) * gains S B M.alloc ≤ ∫ θ, max (virtualGain S B α θ) 0 ∂(env S B).prior :=
  one_sub_mul_gains_le_integral_max_of_virtualSurplus_nonneg S B hα M.measurable_alloc
    (virtualSurplus_nonneg_of_isWeaklyBudgetBalanced S B hBIC hIR hW)

/-- **Headline.**  **Weak duality for the second best.**  For every `α ∈ [0, 1]`,
`(1 - α) * secondBest S B ≤ E[max (virtualGain S B α) 0]`.  No regularity is assumed.  Since weak
budget balance gives the same second best (`weakFeasibleGains_eq`), the bound covers weakly
budget balanced mechanisms as well. -/
theorem one_sub_mul_secondBest_le {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    (1 - α) * secondBest S B ≤ ∫ θ, max (virtualGain S B α θ) 0 ∂(env S B).prior := by
  rcases eq_or_lt_of_le hα.2 with h1 | h1
  · rw [h1, sub_self, zero_mul]
    exact integral_nonneg fun _ => le_max_right _ _
  · have h : 0 < 1 - α := sub_pos.mpr h1
    rw [← le_div_iff₀' h]
    exact secondBest_le_of_forall S B fun M hBIC hIR hBB =>
      (le_div_iff₀' h).mpr (one_sub_mul_gains_le_integral_max S B hα hBIC hIR hBB)

/-- If, on the type box, the virtual gain at `α` is at most `1` and is nonpositive outside a
measurable set `R`, then its positive part integrates to at most the probability of `R`.

Proof sketch.  `MeasureTheory.integral_indicator_one hR` writes the right side as
`∫ θ, R.indicator 1 θ ∂prior`.  Apply `MeasureTheory.integral_mono_ae` with
`integrable_max_virtualGain S B hα` and the integrability of the indicator
(`(integrable_const 1).indicator hR`); the pointwise bound holds on the type box, hence almost
everywhere by `(env S B).ae_mem_typeBox`: if `θ ∈ R` then `max (virtualGain ..) 0 ≤ 1`
(`max_le (h1 θ hθ) zero_le_one`, `Set.indicator_of_mem`), and if `θ ∉ R` then it is `0`
(`max_eq_right (h0 θ hθ hR')`, `Set.indicator_of_notMem`). -/
theorem integral_max_virtualGain_le_prior_real {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {R : Set (Fin 2 → ℝ)} (hR : MeasurableSet R)
    (h1 : ∀ θ ∈ (env S B).typeBox, virtualGain S B α θ ≤ 1)
    (h0 : ∀ θ ∈ (env S B).typeBox, θ ∉ R → virtualGain S B α θ ≤ 0) :
    ∫ θ, max (virtualGain S B α θ) 0 ∂(env S B).prior ≤ (env S B).prior.real R := by
  rw [← integral_indicator_one hR]
  refine integral_mono_ae (integrable_max_virtualGain S B hα)
    ((integrable_const (1 : ℝ)).indicator hR) ?_
  filter_upwards [(env S B).ae_mem_typeBox] with θ hθ
  by_cases hθR : θ ∈ R
  · rw [Set.indicator_of_mem hθR]
    exact max_le (h1 θ hθ) zero_le_one
  · rw [Set.indicator_of_notMem hθR, max_eq_right (h0 θ hθ hθR)]

end BilateralTrade

end Auctions
