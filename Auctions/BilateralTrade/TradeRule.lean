/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.VirtualSurplus

/-!
# The trade rules that maximize virtual gains

For `α : ℝ`, `BilateralTrade.tradeRule S B α` trades (with probability one) exactly when the
seller's virtual cost at `α` is at most the buyer's virtual value at `α`, that is, when the
virtual gain `virtualGain S B α θ` is nonnegative.  This is the trade rule `p^α` of Myerson and
Satterthwaite's Theorem 2; `α = 0` is the ex post efficient rule (trade iff `θ 0 ≤ θ 1`).

## Main statements

* `measurable_tradeRule`: the trade set is closed, so the rule is measurable.
* `virtualGain_mul_le`: `tradeRule S B α` maximizes `virtualGain S B α θ * x` over `x ∈ [0, 1]`
  at every profile.
* `lagrangian_le`: hence it maximizes `(1 - α) * gains p + α * virtualSurplus p` over all
  measurable trade rules `p`.
* `tradeRule_anti`, `virtualSurplus_tradeRule_mono`: as `α` grows there is less trade and the
  virtual surplus grows.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- The set of profiles at which the seller's virtual cost at `α` is at most the buyer's
virtual value at `α`. -/
def tradeSet (α : ℝ) : Set (Fin 2 → ℝ) :=
  {θ | S.virtualCost α (θ 0) ≤ B.virtualValue α (θ 1)}

/-- The trade rule `p^α`: trade if and only if the seller's virtual cost at `α` is at most the
buyer's virtual value at `α`. -/
noncomputable def tradeRule (α : ℝ) (θ : Fin 2 → ℝ) : unitInterval :=
  if S.virtualCost α (θ 0) ≤ B.virtualValue α (θ 1) then 1 else 0

variable {S B}

theorem mem_tradeSet_iff {α : ℝ} {θ : Fin 2 → ℝ} :
    θ ∈ tradeSet S B α ↔ S.virtualCost α (θ 0) ≤ B.virtualValue α (θ 1) :=
  Iff.rfl

theorem mem_tradeSet_iff_virtualGain {α : ℝ} {θ : Fin 2 → ℝ} :
    θ ∈ tradeSet S B α ↔ 0 ≤ virtualGain S B α θ := by
  rw [mem_tradeSet_iff, virtualGain, sub_nonneg]

theorem tradeRule_eq_one_iff {α : ℝ} {θ : Fin 2 → ℝ} :
    tradeRule S B α θ = 1 ↔ S.virtualCost α (θ 0) ≤ B.virtualValue α (θ 1) := by
  unfold tradeRule
  split_ifs with h <;> simp [h]

theorem tradeRule_of_mem {α : ℝ} {θ : Fin 2 → ℝ} (h : θ ∈ tradeSet S B α) :
    tradeRule S B α θ = 1 :=
  tradeRule_eq_one_iff.mpr h

theorem tradeRule_of_notMem {α : ℝ} {θ : Fin 2 → ℝ} (h : θ ∉ tradeSet S B α) :
    tradeRule S B α θ = 0 := by
  unfold tradeRule
  split_ifs with h'
  exacts [absurd h' h, rfl]

/-- At `α = 0` the rule is ex post efficient: trade if and only if the cost is at most the
value. -/
theorem tradeRule_zero_eq_one_iff {θ : Fin 2 → ℝ} : tradeRule S B 0 θ = 1 ↔ θ 0 ≤ θ 1 := by
  simp [tradeRule_eq_one_iff]

/-- The trade rule as a real number, in terms of the sign of the virtual gain. -/
theorem coe_tradeRule (α : ℝ) (θ : Fin 2 → ℝ) :
    (tradeRule S B α θ : ℝ) = if 0 ≤ virtualGain S B α θ then 1 else 0 := by
  simp only [tradeRule, virtualGain, sub_nonneg]
  split_ifs <;> simp

variable (S B)

/-- The trade set is closed.

Proof sketch. `isClosed_le` with the continuous maps `θ ↦ S.virtualCost α (θ 0)` and
`θ ↦ B.virtualValue α (θ 1)` (`continuous_virtualCost`/`continuous_virtualValue` composed with
`Continuous.prodMk_right α` and `continuous_apply`). -/
theorem isClosed_tradeSet (α : ℝ) : IsClosed (tradeSet S B α) :=
  isClosed_le
    ((S.continuous_virtualCost.comp (Continuous.prodMk_right α)).comp (continuous_apply 0))
    ((B.continuous_virtualValue.comp (Continuous.prodMk_right α)).comp (continuous_apply 1))

theorem measurableSet_tradeSet (α : ℝ) : MeasurableSet (tradeSet S B α) :=
  (isClosed_tradeSet S B α).measurableSet

theorem measurable_tradeRule (α : ℝ) : Measurable (tradeRule S B α) :=
  Measurable.ite (measurableSet_tradeSet S B α) measurable_const measurable_const

/-- **Pointwise maximization.**  At every profile, trading according to `tradeRule S B α`
maximizes the virtual gain at `α` among all probabilities of trade.

Proof sketch. `coe_tradeRule`, `split_ifs`: if `0 ≤ virtualGain` then
`mul_le_mul_of_nonneg_left x.2.2`; otherwise the right side is `0` and
`mul_nonpos_of_nonpos_of_nonneg` with `x.2.1`. -/
theorem virtualGain_mul_le (α : ℝ) (θ : Fin 2 → ℝ) (x : unitInterval) :
    virtualGain S B α θ * (x : ℝ) ≤ virtualGain S B α θ * (tradeRule S B α θ : ℝ) := by
  rw [coe_tradeRule]
  split_ifs with h
  · simpa using mul_le_mul_of_nonneg_left x.2.2 h
  · simpa using mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.mp h)) x.2.1

/-- The virtual gain at `α` under `tradeRule S B α` is its positive part, hence nonnegative. -/
theorem virtualGain_mul_tradeRule_nonneg (α : ℝ) (θ : Fin 2 → ℝ) :
    0 ≤ virtualGain S B α θ * (tradeRule S B α θ : ℝ) := by
  rw [coe_tradeRule]
  split_ifs with h <;> simp [h]

/-- The virtual surplus of `tradeRule S B 1` is nonnegative. -/
theorem virtualSurplus_tradeRule_one_nonneg : 0 ≤ virtualSurplus S B (tradeRule S B 1) :=
  integral_nonneg fun θ => virtualGain_mul_tradeRule_nonneg S B 1 θ

/-- For `α ≥ 0`, the gains from trade of `tradeRule S B α` are nonnegative.

Proof sketch. `integral_nonneg`; at each `θ`, `coe_tradeRule` and `split_ifs`: when
`0 ≤ virtualGain S B α θ`, `virtualGain_anti S B hα θ` and `virtualGain_zero` give
`0 ≤ θ 1 - θ 0`. -/
theorem gains_tradeRule_nonneg {α : ℝ} (hα : 0 ≤ α) : 0 ≤ gains S B (tradeRule S B α) := by
  refine integral_nonneg fun θ => ?_
  simp only [Pi.zero_apply]
  rw [coe_tradeRule]
  split_ifs with h
  · have := (virtualGain_zero S B θ) ▸ (h.trans (virtualGain_anti S B hα θ))
    simpa using this
  · simp

/-- There is less trade at a larger `α`.

Proof sketch. `coe_tradeRule` twice and `split_ifs`; the only nontrivial case has
`0 ≤ virtualGain S B β θ` and `¬ 0 ≤ virtualGain S B α θ`, which contradicts
`virtualGain_anti S B h θ`. -/
theorem tradeRule_anti {α β : ℝ} (h : α ≤ β) (θ : Fin 2 → ℝ) :
    (tradeRule S B β θ : ℝ) ≤ tradeRule S B α θ := by
  rw [coe_tradeRule, coe_tradeRule]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (h1.trans (virtualGain_anti S B h θ)) h2
  · exact zero_le_one
  · exact le_rfl

/-- For `α ≤ β ≤ 1`, the virtual gain at `1` is weakly larger under `tradeRule S B β` than
under `tradeRule S B α`, at every profile.

Proof sketch. `coe_tradeRule` twice and `split_ifs`.  If the two rules differ then
`0 ≤ virtualGain S B α θ` and `virtualGain S B β θ < 0`, so
`virtualGain S B 1 θ ≤ virtualGain S B β θ < 0` (`virtualGain_anti S B hβ θ`) and the claim is
`virtualGain S B 1 θ * 1 ≤ virtualGain S B 1 θ * 0`.  The case `β` trades, `α` does not, is
excluded by `virtualGain_anti S B h θ`. -/
theorem virtualGain_one_mul_tradeRule_mono {α β : ℝ} (h : α ≤ β) (hβ : β ≤ 1) (θ : Fin 2 → ℝ) :
    virtualGain S B 1 θ * (tradeRule S B α θ : ℝ) ≤
      virtualGain S B 1 θ * (tradeRule S B β θ : ℝ) := by
  rw [coe_tradeRule, coe_tradeRule]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · have := (virtualGain_anti S B hβ θ).trans_lt (not_le.mp h2)
    simpa using this.le
  · exact absurd (h2.trans (virtualGain_anti S B h θ)) h1
  · exact le_rfl

/-- **The virtual surplus of `tradeRule S B α` is nondecreasing in `α ≤ 1`.**

Proof sketch. `integral_mono` with `integrable_virtualGain_mul S B ⟨zero_le_one, le_rfl⟩
(measurable_tradeRule S B _)` on both sides and `virtualGain_one_mul_tradeRule_mono`. -/
theorem virtualSurplus_tradeRule_mono {α β : ℝ} (h : α ≤ β) (hβ : β ≤ 1) :
    virtualSurplus S B (tradeRule S B α) ≤ virtualSurplus S B (tradeRule S B β) := by
  exact integral_mono
    (integrable_virtualGain_mul S B ⟨zero_le_one, le_rfl⟩ (measurable_tradeRule S B _))
    (integrable_virtualGain_mul S B ⟨zero_le_one, le_rfl⟩ (measurable_tradeRule S B _))
    (virtualGain_one_mul_tradeRule_mono S B h hβ)

/-- **The Lagrangian inequality.**  For `α ∈ [0, 1]`, `tradeRule S B α` maximizes
`(1 - α) * gains p + α * virtualSurplus p` among all measurable trade rules.

Proof sketch. Rewrite both sides with `integral_virtualGain_mul` (for `p` and for
`tradeRule S B α`, measurable by `measurable_tradeRule`); then `integral_mono` with
`integrable_virtualGain_mul S B hα` and the pointwise bound `virtualGain_mul_le`. -/
theorem lagrangian_le {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) {p : (Fin 2 → ℝ) → unitInterval}
    (hp : Measurable p) :
    (1 - α) * gains S B p + α * virtualSurplus S B p ≤
      (1 - α) * gains S B (tradeRule S B α) + α * virtualSurplus S B (tradeRule S B α) := by
  rw [← integral_virtualGain_mul S B α hp,
    ← integral_virtualGain_mul S B α (measurable_tradeRule S B α)]
  exact integral_mono (integrable_virtualGain_mul S B hα hp)
    (integrable_virtualGain_mul S B hα (measurable_tradeRule S B α))
    fun θ => virtualGain_mul_le S B α θ (p θ)

end BilateralTrade

end Auctions
