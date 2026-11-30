/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.Continuity
import Auctions.BilateralTrade.Identity

/-!
# Optimality of the trade rule with zero virtual surplus (Myerson and Satterthwaite, Theorem 2)

If `α ∈ [0, 1]` and the virtual surplus of `tradeRule S B α` is zero, then `tradeRule S B α` has
the largest expected gains from trade among the trade rules of all incentive compatible, interim
individually rational, ex post budget balanced mechanisms, randomized ones included
(`BilateralTrade.gains_le_of_virtualSurplus_eq_zero`).  No regularity assumption is needed for
this half of the theorem.

For `α < 1` this is the Lagrangian inequality `lagrangian_le` (Myerson and Satterthwaite's
multiplier is `λ = α / (1 - α)`) together with `virtualSurplus_nonneg`.  For `α = 1` it is a
limit of the cases `β < 1`: the virtual surplus is nondecreasing in `β` and the gains are left
continuous.
-/

open MeasureTheory Function Set Filter Topology

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) {M M' : Mechanism (env S B)}

/-- Optimality for `α < 1`, when the virtual surplus of `tradeRule S B α` is nonpositive.

Proof sketch. `lagrangian_le S B ⟨hα.1, hα.2.le⟩ M.measurable_alloc`,
`virtualSurplus_nonneg S B hBIC hIR hBB`, `h0` and `hα.1` give
`(1 - α) * gains S B M.alloc ≤ (1 - α) * gains S B (tradeRule S B α)`
(`mul_nonneg`, `mul_nonpos_of_nonneg_of_nonpos`, `linarith`); cancel `1 - α > 0` with
`le_of_mul_le_mul_left`. -/
theorem gains_le_gains_tradeRule_of_lt_one {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    (h0 : virtualSurplus S B (tradeRule S B α) ≤ 0) (hBIC : M.IsBIC) (hIR : M.IsIR)
    (hBB : M.IsBudgetBalanced) : gains S B M.alloc ≤ gains S B (tradeRule S B α) := by
  have hL := lagrangian_le S B ⟨hα.1, hα.2.le⟩ M.measurable_alloc
  have hV := virtualSurplus_nonneg S B hBIC hIR hBB
  have h1 : 0 ≤ α * virtualSurplus S B M.alloc := mul_nonneg hα.1 hV
  have h2 : α * virtualSurplus S B (tradeRule S B α) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα.1 h0
  exact le_of_mul_le_mul_left (by linarith) (sub_pos.mpr hα.2)

/-- Optimality for `α = 1`.

Proof sketch. For `β ∈ Ico 0 1`, `virtualSurplus_tradeRule_mono S B hβ.2.le le_rfl` and `h0`
give a nonpositive virtual surplus at `β`, so `gains_le_gains_tradeRule_of_lt_one` gives
`gains S B M.alloc ≤ gains S B (tradeRule S B β)`.  This holds eventually along `𝓝[<] 1`
(`Ico_mem_nhdsLT zero_lt_one`), and `gains S B (tradeRule S B β)` tends to
`gains S B (tradeRule S B 1)` along `𝓝[<] 1`
(`(continuousWithinAt_gains_tradeRule S B 1).tendsto.mono_left (nhdsWithin_mono _
Iio_subset_Iic_self)`); conclude with `ge_of_tendsto`. -/
theorem gains_le_gains_tradeRule_one (h0 : virtualSurplus S B (tradeRule S B 1) = 0)
    (hBIC : M.IsBIC) (hIR : M.IsIR) (hBB : M.IsBudgetBalanced) :
    gains S B M.alloc ≤ gains S B (tradeRule S B 1) := by
  have hlim : Tendsto (fun β => gains S B (tradeRule S B β)) (𝓝[<] 1)
      (𝓝 (gains S B (tradeRule S B 1))) :=
    (continuousWithinAt_gains_tradeRule S B 1).tendsto.mono_left
      (nhdsWithin_mono _ Iio_subset_Iic_self)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ico_mem_nhdsLT (zero_lt_one' ℝ)] with β hβ
  exact gains_le_gains_tradeRule_of_lt_one S B hβ
    (h0 ▸ virtualSurplus_tradeRule_mono S B hβ.2.le le_rfl) hBIC hIR hBB

/-- **Headline** (Myerson and Satterthwaite 1983, Theorem 2, optimality).  If `α ∈ [0, 1]` and
the expected virtual surplus of the trade rule "trade iff `c₁(θ 0, α) ≤ c₂(θ 1, α)`" is zero,
this trade rule maximizes the expected gains from trade among all incentive compatible, interim
individually rational, ex post budget balanced mechanisms.

Proof sketch. `rcases hα.2.lt_or_eq with h | rfl`: `gains_le_gains_tradeRule_of_lt_one` with
`h0.le`, or `gains_le_gains_tradeRule_one`. -/
theorem gains_le_of_virtualSurplus_eq_zero {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (h0 : virtualSurplus S B (tradeRule S B α) = 0) (hBIC : M.IsBIC) (hIR : M.IsIR)
    (hBB : M.IsBudgetBalanced) : gains S B M.alloc ≤ gains S B (tradeRule S B α) := by
  rcases hα.2.lt_or_eq with h | rfl
  · exact gains_le_gains_tradeRule_of_lt_one S B ⟨hα.1, h⟩ h0.le hBIC hIR hBB
  · exact gains_le_gains_tradeRule_one S B h0 hBIC hIR hBB

/-- **Headline** (Myerson and Satterthwaite 1983, Theorem 2, as stated there).  An incentive
compatible, budget balanced mechanism whose trade rule is `tradeRule S B α` on the type box for
some `α ∈ [0, 1]` and in which the highest-cost seller and the lowest-value buyer get zero
maximizes the expected gains from trade among all incentive compatible, interim individually
rational, budget balanced mechanisms.

The trade rule is only required to agree with `tradeRule S B α` on the type box, as in the
paper: off the box `tradeRule` depends on the clamped hazard terms, and the trade rule of, for
instance, a double auction need not agree with it there. -/
theorem gains_le_of_alloc_eq_tradeRule {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hBIC : M.IsBIC)
    (hBB : M.IsBudgetBalanced) (halloc : ∀ θ ∈ (env S B).typeBox, M.alloc θ = tradeRule S B α θ)
    (h0 : M.truthfulUtility 0 S.hi = 0) (h1 : M.truthfulUtility 1 B.lo = 0) (hBIC' : M'.IsBIC)
    (hIR' : M'.IsIR) (hBB' : M'.IsBudgetBalanced) : gains S B M'.alloc ≤ gains S B M.alloc := by
  have hae : ∀ᵐ θ ∂(env S B).prior, M.alloc θ = tradeRule S B α θ :=
    (env S B).ae_mem_typeBox.mono halloc
  have hvs : virtualSurplus S B (tradeRule S B α) = 0 := by
    rw [← virtualSurplus_congr S B hae, virtualSurplus_eq_of_isBudgetBalanced S B hBIC hBB, h0,
      h1, add_zero]
  rw [gains_congr S B hae]
  exact gains_le_of_virtualSurplus_eq_zero S B hα hvs hBIC' hIR' hBB'

end BilateralTrade

end Auctions
