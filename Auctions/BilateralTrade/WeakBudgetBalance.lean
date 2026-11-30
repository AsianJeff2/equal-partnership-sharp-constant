/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.Implementable
import Auctions.Mechanism.WeakBudgetBalance

/-!
# Weak budget balance in bilateral trade

In bilateral trade, replacing ex post budget balance by weak budget balance (the buyer pays at
least what the seller receives) does not enlarge the set of implementable trade rules.  The
virtual surplus identity `virtualSurplus_eq` shows that the trade rule of an incentive compatible,
individually rational mechanism whose expected payments sum to a nonnegative amount has
nonnegative virtual surplus, and by Myerson and Satterthwaite's Theorem 1 such a rule is also the
trade rule of an ex post budget balanced mechanism.

## Main statements

* `BilateralTrade.virtualSurplus_nonneg_of_sum_expectedPayment_nonneg`,
  `BilateralTrade.virtualSurplus_nonneg_of_isWeaklyBudgetBalanced`: the virtual surplus is
  nonnegative under (ex ante, respectively ex post) weak budget balance.
* `BilateralTrade.exists_isBudgetBalanced_of_isWeaklyBudgetBalanced`: the trade rule of a weakly
  budget balanced mechanism is the trade rule of a budget balanced one.
* `BilateralTrade.implementable_iff_of_weak`: Theorem 1 with weak budget balance.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) {M : Mechanism (env S B)} {p : (Fin 2 → ℝ) → unitInterval}

/-- Weak budget balance: the buyer pays at least what the seller receives. -/
theorem isWeaklyBudgetBalanced_iff :
    M.IsWeaklyBudgetBalanced ↔ ∀ θ ∈ (env S B).typeBox, 0 ≤ M.payment 0 θ + M.payment 1 θ := by
  simp [Mechanism.IsWeaklyBudgetBalanced, Fin.sum_univ_two]

/-- The trade rule of an incentive compatible, individually rational mechanism whose expected
payments sum to a nonnegative amount (ex ante weak budget balance) has nonnegative virtual
surplus. -/
theorem virtualSurplus_nonneg_of_sum_expectedPayment_nonneg (h : M.IsBIC) (hIR : M.IsIR)
    (hpay : 0 ≤ ∑ i, M.expectedPayment i) : 0 ≤ virtualSurplus S B M.alloc := by
  have h0 := virtualSurplus_eq S B h
  have hU := (isIR_iff S B h).mp hIR
  rw [Fin.sum_univ_two] at hpay
  linarith [hU.1, hU.2]

/-- The trade rule of an incentive compatible, individually rational, weakly budget balanced
mechanism has nonnegative virtual surplus. -/
theorem virtualSurplus_nonneg_of_isWeaklyBudgetBalanced (h : M.IsBIC) (hIR : M.IsIR)
    (hW : M.IsWeaklyBudgetBalanced) : 0 ≤ virtualSurplus S B M.alloc :=
  virtualSurplus_nonneg_of_sum_expectedPayment_nonneg S B h hIR hW.sum_expectedPayment_nonneg

/-- **Weak and strong budget balance implement the same trade rules.**  The trade rule of an
incentive compatible, individually rational, weakly budget balanced mechanism is also the trade
rule of an incentive compatible, individually rational, ex post budget balanced mechanism. -/
theorem exists_isBudgetBalanced_of_isWeaklyBudgetBalanced (h : M.IsBIC) (hIR : M.IsIR)
    (hW : M.IsWeaklyBudgetBalanced) :
    ∃ M' : Mechanism (env S B), M'.alloc = M.alloc ∧ M'.IsBIC ∧ M'.IsIR ∧ M'.IsBudgetBalanced :=
  (implementable_iff S B M.measurable_alloc).mpr
    ⟨antitoneOn_sellerTradeProb S B h, monotoneOn_buyerTradeProb S B h,
      virtualSurplus_nonneg_of_isWeaklyBudgetBalanced S B h hIR hW⟩

/-- **Theorem 1 of Myerson and Satterthwaite with weak budget balance.**  A measurable trade rule
is implementable by an incentive compatible, interim individually rational, weakly budget
balanced mechanism if and only if the seller's interim probability of trade is nonincreasing, the
buyer's is nondecreasing, and the expected virtual surplus is nonnegative. -/
theorem implementable_iff_of_weak (hp : Measurable p) :
    (∃ M : Mechanism (env S B), M.alloc = p ∧ M.IsBIC ∧ M.IsIR ∧ M.IsWeaklyBudgetBalanced) ↔
      AntitoneOn (sellerTradeProb S B p) (Icc S.lo S.hi) ∧
        MonotoneOn (buyerTradeProb S B p) (Icc B.lo B.hi) ∧ 0 ≤ virtualSurplus S B p := by
  constructor
  · rintro ⟨M, rfl, hIC, hIR, hW⟩
    exact ⟨antitoneOn_sellerTradeProb S B hIC, monotoneOn_buyerTradeProb S B hIC,
      virtualSurplus_nonneg_of_isWeaklyBudgetBalanced S B hIC hIR hW⟩
  · intro h
    obtain ⟨M, hM, hIC, hIR, hBB⟩ := (implementable_iff S B hp).mpr h
    exact ⟨M, hM, hIC, hIR, hBB.isWeaklyBudgetBalanced⟩

end BilateralTrade

end Auctions
