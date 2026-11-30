/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.VirtualSurplus

/-!
# Monotone trade probabilities and the worst-off types

Consequences of incentive compatibility for a bilateral trade mechanism that need no integral:
the seller's interim probability of trade is nonincreasing in the cost and the buyer's is
nondecreasing in the value; the highest-cost seller and the lowest-value buyer are the worst-off
types, so interim individual rationality reduces to these two types.

## Main statements

* `antitoneOn_sellerTradeProb`, `monotoneOn_buyerTradeProb`.
* `truthfulUtility_zero_hi_le`, `truthfulUtility_one_lo_le`: the worst-off types.
* `isIR_iff`: for an incentive compatible mechanism, individual rationality only needs to be
  checked for the highest-cost seller and the lowest-value buyer.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) {M : Mechanism (env S B)}

/-- Incentive compatibility makes the seller's interim probability of trade nonincreasing.

Proof sketch. `h.monotoneOn_interimSlope 0` is monotonicity of
`(env S B).interimSlope M.alloc 0 = fun s => -sellerTradeProb S B M.alloc s`
(`interimSlope_zero`) on `(env S B).typeSet 0 = Icc S.lo S.hi`; negate (`neg_le_neg_iff`). -/
theorem antitoneOn_sellerTradeProb (h : M.IsBIC) :
    AntitoneOn (sellerTradeProb S B M.alloc) (Icc S.lo S.hi) := by
  intro a ha b hb hab
  have := (h.monotoneOn_interimSlope 0) ha hb hab
  rw [interimSlope_zero, interimSlope_zero] at this
  exact neg_le_neg_iff.mp this

/-- Incentive compatibility makes the buyer's interim probability of trade nondecreasing.

Proof sketch. `h.monotoneOn_interimSlope 1` with `interimSlope_one`. -/
theorem monotoneOn_buyerTradeProb (h : M.IsBIC) :
    MonotoneOn (buyerTradeProb S B M.alloc) (Icc B.lo B.hi) := by
  intro a ha b hb hab
  have := (h.monotoneOn_interimSlope 1) ha hb hab
  rwa [interimSlope_one, interimSlope_one] at this

/-- Under incentive compatibility the highest-cost seller is the worst-off seller.

Proof sketch. `h.truthfulUtility_add_le` at `s = S.hi` (`(env S B).hi_mem_typeSet 0`) reads
`U₀ S.hi + (-sellerTradeProb S B M.alloc S.hi) * (t - S.hi) ≤ U₀ t` (`interimSlope_zero`); the
middle term is nonnegative since `t ≤ S.hi` and `sellerTradeProb_nonneg` (`nlinarith`). -/
theorem truthfulUtility_zero_hi_le (h : M.IsBIC) {t : ℝ} (ht : t ∈ Icc S.lo S.hi) :
    M.truthfulUtility 0 S.hi ≤ M.truthfulUtility 0 t := by
  have key := h.truthfulUtility_add_le ((env S B).hi_mem_typeSet 0) ht
  rw [interimSlope_zero] at key
  have h0 := sellerTradeProb_nonneg S B (p := M.alloc) ((env S B).hi 0)
  have h1 : t ≤ (env S B).hi 0 := ht.2
  have : 0 ≤ -sellerTradeProb S B M.alloc ((env S B).hi 0) * (t - (env S B).hi 0) := by
    nlinarith
  exact le_trans (le_add_of_nonneg_right this) key

/-- Under incentive compatibility the lowest-value buyer is the worst-off buyer.

Proof sketch. `h.truthfulUtility_add_le` at `s = B.lo` with `interimSlope_one` and
`buyerTradeProb_nonneg`. -/
theorem truthfulUtility_one_lo_le (h : M.IsBIC) {t : ℝ} (ht : t ∈ Icc B.lo B.hi) :
    M.truthfulUtility 1 B.lo ≤ M.truthfulUtility 1 t := by
  have key := h.truthfulUtility_add_le ((env S B).lo_mem_typeSet 1) ht
  rw [interimSlope_one] at key
  have h0 := buyerTradeProb_nonneg S B (p := M.alloc) ((env S B).lo 1)
  have h1 : (env S B).lo 1 ≤ t := ht.1
  have : 0 ≤ buyerTradeProb S B M.alloc ((env S B).lo 1) * (t - (env S B).lo 1) := by
    nlinarith
  exact le_trans (le_add_of_nonneg_right this) key

/-- For an incentive compatible mechanism, interim individual rationality holds as soon as the
highest-cost seller and the lowest-value buyer do not lose.

Proof sketch. `→`: apply `IsIR` at `(0, S.hi)` and `(1, B.lo)`.  `←`: `Fin.forall_fin_two`, then
`truthfulUtility_zero_hi_le` and `truthfulUtility_one_lo_le` (`le_trans`). -/
theorem isIR_iff (h : M.IsBIC) :
    M.IsIR ↔ 0 ≤ M.truthfulUtility 0 S.hi ∧ 0 ≤ M.truthfulUtility 1 B.lo := by
  constructor
  · intro hIR
    exact ⟨hIR 0 _ ((env S B).hi_mem_typeSet 0), hIR 1 _ ((env S B).lo_mem_typeSet 1)⟩
  · rintro ⟨h0, h1⟩ i t ht
    fin_cases i
    · exact h0.trans (truthfulUtility_zero_hi_le S B h ht)
    · exact h1.trans (truthfulUtility_one_lo_le S B h ht)

end BilateralTrade

end Auctions
