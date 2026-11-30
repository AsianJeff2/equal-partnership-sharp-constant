/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.Overlap

/-!
# Example: bilateral trade with cost and value uniform on `[0, 1]`

For the uniform distribution `U` on `[0, 1]` the hazard terms are `v` and `1 - v`, so the
virtual cost and the virtual value at `α` are `(1 + α) * v` and `(1 + α) * v - α`; both are
monotone (the uniform distribution is regular), and `tradeRule U U α` trades if and only if
`θ 1 - θ 0 ≥ α / (1 + α)`.  At `α = 1 / 3` the threshold is `1 / 4`.

The file shows that the hypotheses of the implementability theorem and of the second-best
theorems are satisfiable.
-/

open MeasureTheory Set

namespace Auctions

namespace BilateralTrade

namespace Uniform

/-- The uniform distribution on `[0, 1]`. -/
noncomputable abbrev U : ValueDistribution :=
  ValueDistribution.uniform 0 1 one_pos

example : U.lo = 0 ∧ U.hi = 1 := ⟨rfl, rfl⟩

/-- The lower hazard term of the uniform distribution is the identity on `[0, 1]`.

Proof sketch. `ValueDistribution.lowerHazard_of_mem hv`, `ValueDistribution.cdf_uniform one_pos
hv`, and the density `(1 - 0)⁻¹`; `simp [ValueDistribution.uniform]`. -/
theorem lowerHazard_eq {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : U.lowerHazard v = v := by
  rw [ValueDistribution.lowerHazard_of_mem hv, ValueDistribution.cdf_uniform one_pos hv]
  simp [ValueDistribution.uniform]

/-- The upper hazard term of the uniform distribution is `1 - v` on `[0, 1]`.

Proof sketch. As `lowerHazard_eq`, with `ValueDistribution.upperHazard_of_mem`. -/
theorem upperHazard_eq {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : U.upperHazard v = 1 - v := by
  rw [ValueDistribution.upperHazard_of_mem hv, ValueDistribution.cdf_uniform one_pos hv]
  simp [ValueDistribution.uniform]

theorem virtualCost_eq (α : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    U.virtualCost α v = (1 + α) * v := by
  rw [ValueDistribution.virtualCost, lowerHazard_eq hv]; ring

theorem virtualValue_eq (α : ℝ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    U.virtualValue α v = (1 + α) * v - α := by
  rw [ValueDistribution.virtualValue, upperHazard_eq hv]; ring

/-- The uniform distribution has a monotone virtual cost.

Proof sketch. For `s ≤ t` in `Icc 0 1` rewrite with `virtualCost_eq 1`; `linarith`. -/
theorem monotoneOn_virtualCost : MonotoneOn (U.virtualCost 1) (Icc U.lo U.hi) := by
  intro s hs t ht hst
  rw [virtualCost_eq 1 hs, virtualCost_eq 1 ht]
  linarith

/-- The uniform distribution has a monotone virtual value. -/
theorem monotoneOn_virtualValue : MonotoneOn (U.virtualValue 1) (Icc U.lo U.hi) := by
  intro s hs t ht hst
  rw [virtualValue_eq 1 hs, virtualValue_eq 1 ht]
  linarith

/-- With uniform types, `tradeRule U U (1 / 3)` trades exactly when the value exceeds the cost
by at least `1 / 4`.

Proof sketch. `tradeRule_eq_one_iff`; by `mem_typeBox_iff` both coordinates lie in `Icc 0 1`,
so `virtualCost_eq`, `virtualValue_eq` turn the condition into
`(1 + 1 / 3) * θ 0 ≤ (1 + 1 / 3) * θ 1 - 1 / 3`; `constructor <;> intro h <;> linarith`. -/
theorem tradeRule_third_eq_one_iff {θ : Fin 2 → ℝ} (hθ : θ ∈ (env U U).typeBox) :
    tradeRule U U (1 / 3) θ = 1 ↔ θ 0 + 1 / 4 ≤ θ 1 := by
  rw [mem_typeBox_iff] at hθ
  rw [tradeRule_eq_one_iff, virtualCost_eq _ hθ.1, virtualValue_eq _ hθ.2]
  constructor <;> intro h <;> linarith

/-- The hypotheses of the implementability theorem are satisfiable: with uniform types,
`tradeRule U U 1` is implementable. -/
example : ∃ M : Mechanism (env U U), M.alloc = tradeRule U U 1 ∧ M.IsBIC ∧ M.IsIR ∧
    M.IsBudgetBalanced :=
  (implementable_iff U U (measurable_tradeRule U U 1)).mpr
    ⟨antitoneOn_sellerTradeProb_tradeRule U U monotoneOn_virtualCost ⟨zero_le_one, le_rfl⟩,
      monotoneOn_buyerTradeProb_tradeRule U U monotoneOn_virtualValue ⟨zero_le_one, le_rfl⟩,
      virtualSurplus_tradeRule_one_nonneg U U⟩

/-- The hypotheses of the second-best theorem are satisfiable: with uniform types a
gains-maximizing mechanism of the form `tradeRule U U α`, `0 < α < 1`, exists. -/
example : ∃ α ∈ Ioo (0 : ℝ) 1, ∃ M : Mechanism (env U U), M.alloc = tradeRule U U α ∧
    M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced ∧ M.truthfulUtility 0 U.hi = 0 ∧
    M.truthfulUtility 1 U.lo = 0 ∧
    ∀ M' : Mechanism (env U U), M'.IsBIC → M'.IsIR → M'.IsBudgetBalanced →
      gains U U M'.alloc ≤ gains U U M.alloc :=
  exists_secondBest_of_overlap U U monotoneOn_virtualCost monotoneOn_virtualValue one_pos one_pos

end Uniform

end BilateralTrade

end Auctions
