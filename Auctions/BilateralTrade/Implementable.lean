/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.EnvelopeMechanism

/-!
# Implementable trade rules (Myerson and Satterthwaite, Theorem 1)

A measurable trade rule `p` is the trade rule of some incentive compatible, interim individually
rational, ex post budget balanced mechanism if and only if

* the seller's interim probability of trade is nonincreasing on `[S.lo, S.hi]`,
* the buyer's interim probability of trade is nondecreasing on `[B.lo, B.hi]`, and
* the virtual surplus `E[(c₂(θ 1) - c₁(θ 0)) * p θ]` is nonnegative

(`BilateralTrade.implementable_iff`).  Necessity is the virtual surplus identity; sufficiency is
the envelope mechanism, in which the highest-cost seller gets zero and the lowest-value buyer
gets exactly the virtual surplus.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) {p : (Fin 2 → ℝ) → unitInterval}

/-- In the envelope mechanism the highest-cost seller gets zero. -/
theorem truthfulUtility_envelopeMechanism_zero_hi (hp : Measurable p) :
    (envelopeMechanism S B p hp).truthfulUtility 0 S.hi = 0 := by
  rw [truthfulUtility_envelopeMechanism_zero S B hp S.hi_mem_Icc, intervalIntegral.integral_same]

/-- In an incentive compatible envelope mechanism the lowest-value buyer gets the virtual
surplus of the trade rule.

Proof sketch. `virtualSurplus_eq_of_isBudgetBalanced S B (isBIC_envelopeMechanism S B hp hS hB)
(isBudgetBalanced_envelopeMechanism S B hp)` with `alloc_envelopeMechanism` and
`truthfulUtility_envelopeMechanism_zero_hi`; `zero_add`. -/
theorem truthfulUtility_envelopeMechanism_one_lo (hp : Measurable p)
    (hS : AntitoneOn (sellerTradeProb S B p) (Icc S.lo S.hi))
    (hB : MonotoneOn (buyerTradeProb S B p) (Icc B.lo B.hi)) :
    (envelopeMechanism S B p hp).truthfulUtility 1 B.lo = virtualSurplus S B p := by
  have h := virtualSurplus_eq_of_isBudgetBalanced S B (isBIC_envelopeMechanism S B hp hS hB)
    (isBudgetBalanced_envelopeMechanism S B hp)
  rw [alloc_envelopeMechanism, truthfulUtility_envelopeMechanism_zero_hi, zero_add] at h
  exact h.symm

/-- The envelope mechanism is interim individually rational when the virtual surplus is
nonnegative.

Proof sketch. `(isIR_iff S B (isBIC_envelopeMechanism S B hp hS hB)).mpr` with
`truthfulUtility_envelopeMechanism_zero_hi` and `truthfulUtility_envelopeMechanism_one_lo`. -/
theorem isIR_envelopeMechanism (hp : Measurable p)
    (hS : AntitoneOn (sellerTradeProb S B p) (Icc S.lo S.hi))
    (hB : MonotoneOn (buyerTradeProb S B p) (Icc B.lo B.hi)) (h0 : 0 ≤ virtualSurplus S B p) :
    (envelopeMechanism S B p hp).IsIR :=
  (isIR_iff S B (isBIC_envelopeMechanism S B hp hS hB)).mpr
    ⟨(truthfulUtility_envelopeMechanism_zero_hi S B hp).ge,
      (truthfulUtility_envelopeMechanism_one_lo S B hp hS hB).symm ▸ h0⟩

/-- **Sufficiency in Theorem 1.**  A measurable trade rule with monotone interim probabilities
of trade and nonnegative virtual surplus is the trade rule of an incentive compatible,
individually rational, budget balanced mechanism in which the highest-cost seller gets zero and
the lowest-value buyer gets the virtual surplus.

Proof sketch. The envelope mechanism: `alloc_envelopeMechanism`, `isBIC_envelopeMechanism`,
`isIR_envelopeMechanism`, `isBudgetBalanced_envelopeMechanism`,
`truthfulUtility_envelopeMechanism_zero_hi`, `truthfulUtility_envelopeMechanism_one_lo`. -/
theorem exists_mechanism_of_virtualSurplus_nonneg (hp : Measurable p)
    (hS : AntitoneOn (sellerTradeProb S B p) (Icc S.lo S.hi))
    (hB : MonotoneOn (buyerTradeProb S B p) (Icc B.lo B.hi)) (h0 : 0 ≤ virtualSurplus S B p) :
    ∃ M : Mechanism (env S B), M.alloc = p ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced ∧
      M.truthfulUtility 0 S.hi = 0 ∧ M.truthfulUtility 1 B.lo = virtualSurplus S B p :=
  ⟨envelopeMechanism S B p hp, rfl, isBIC_envelopeMechanism S B hp hS hB,
    isIR_envelopeMechanism S B hp hS hB h0, isBudgetBalanced_envelopeMechanism S B hp,
    truthfulUtility_envelopeMechanism_zero_hi S B hp,
    truthfulUtility_envelopeMechanism_one_lo S B hp hS hB⟩

/-- **Headline** (Myerson and Satterthwaite 1983, Theorem 1).  A measurable trade rule is
implementable by an incentive compatible, interim individually rational, ex post budget balanced
mechanism if and only if the seller's interim probability of trade is nonincreasing, the
buyer's is nondecreasing, and the expected virtual surplus is nonnegative.

Proof sketch. `→`: given `M` with `M.alloc = p` (`subst`), `antitoneOn_sellerTradeProb`,
`monotoneOn_buyerTradeProb` and `virtualSurplus_nonneg`.  `←`:
`exists_mechanism_of_virtualSurplus_nonneg`, dropping the last two components. -/
theorem implementable_iff (hp : Measurable p) :
    (∃ M : Mechanism (env S B), M.alloc = p ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced) ↔
      AntitoneOn (sellerTradeProb S B p) (Icc S.lo S.hi) ∧
        MonotoneOn (buyerTradeProb S B p) (Icc B.lo B.hi) ∧ 0 ≤ virtualSurplus S B p := by
  constructor
  · rintro ⟨M, rfl, hIC, hIR, hBB⟩
    exact ⟨antitoneOn_sellerTradeProb S B hIC, monotoneOn_buyerTradeProb S B hIC,
      virtualSurplus_nonneg S B hIC hIR hBB⟩
  · rintro ⟨hS, hB, h0⟩
    obtain ⟨M, hM, hIC, hIR, hBB, -, -⟩ :=
      exists_mechanism_of_virtualSurplus_nonneg S B hp hS hB h0
    exact ⟨M, hM, hIC, hIR, hBB⟩

end BilateralTrade

end Auctions
