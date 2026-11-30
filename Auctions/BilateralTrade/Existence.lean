/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.Implementable
import Auctions.BilateralTrade.Pivot
import Auctions.BilateralTrade.SecondBest

/-!
# Existence of the second-best mechanism (Myerson and Satterthwaite, Theorem 2)

Assume the seller's virtual cost `c₁(·, 1)` is monotone on `[S.lo, S.hi]` and `B.lo ≤ S.hi`.
Then some `α ∈ [0, 1]` makes the virtual surplus of `tradeRule S B α` zero
(`exists_virtualSurplus_tradeRule_eq_zero`): the virtual surplus is continuous in `α`,
nonpositive at `α = 0` (pivot mechanism) and nonnegative at `α = 1`.

If the buyer's virtual value `c₂(·, 1)` is monotone as well, `tradeRule S B α` has monotone
interim probabilities of trade, so it is implementable, and the envelope mechanism for it is a
mechanism that maximizes the expected gains from trade among all incentive compatible, interim
individually rational, ex post budget balanced mechanisms (`exists_secondBest`).

The hypothesis `B.lo ≤ S.hi` is weaker than Myerson and Satterthwaite's overlap of the open
intervals; under overlap `α` lies in the open interval `(0, 1)`, see
`Auctions.BilateralTrade.Overlap`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- If the seller's virtual cost at `α` is monotone on the interval, a lower cost trades
weakly more often under `tradeRule S B α`, whatever the buyer's value.

Proof sketch. `tradeRule` at `![s', v]` and `![s, v]` (`Matrix.cons_val_zero`,
`Matrix.cons_val_one`); `split_ifs`.  The only nontrivial case has
`S.virtualCost α s' ≤ B.virtualValue α v` and not `S.virtualCost α s ≤ B.virtualValue α v`,
contradicting `h hs hs' hss'`. -/
theorem tradeRule_anti_seller {α : ℝ} (h : MonotoneOn (S.virtualCost α) (Icc S.lo S.hi))
    {s s' : ℝ} (hs : s ∈ Icc S.lo S.hi) (hs' : s' ∈ Icc S.lo S.hi) (hss' : s ≤ s') (v : ℝ) :
    (tradeRule S B α ![s', v] : ℝ) ≤ tradeRule S B α ![s, v] := by
  by_cases h₁ : S.virtualCost α s' ≤ B.virtualValue α v
  · rw [tradeRule_of_mem (θ := ![s, v]) <|
      by simpa [mem_tradeSet_iff] using (h hs hs' hss').trans h₁]
    exact (tradeRule S B α _).2.2
  · rw [tradeRule_of_notMem (θ := ![s', v]) (by simpa [mem_tradeSet_iff] using h₁)]
    exact (tradeRule S B α _).2.1

/-- If the buyer's virtual value at `α` is monotone on the interval, a higher value trades
weakly more often under `tradeRule S B α`, whatever the seller's cost.

Proof sketch. As `tradeRule_anti_seller`. -/
theorem tradeRule_mono_buyer {α : ℝ} (h : MonotoneOn (B.virtualValue α) (Icc B.lo B.hi))
    {s s' : ℝ} (hs : s ∈ Icc B.lo B.hi) (hs' : s' ∈ Icc B.lo B.hi) (hss' : s ≤ s') (v : ℝ) :
    (tradeRule S B α ![v, s] : ℝ) ≤ tradeRule S B α ![v, s'] := by
  by_cases h₁ : S.virtualCost α v ≤ B.virtualValue α s
  · rw [tradeRule_of_mem (θ := ![v, s']) <|
      by simpa [mem_tradeSet_iff] using h₁.trans (h hs hs' hss')]
    exact (tradeRule S B α _).2.2
  · rw [tradeRule_of_notMem (θ := ![v, s]) (by simpa [mem_tradeSet_iff] using h₁)]
    exact (tradeRule S B α _).2.1

/-- The trade rule at a fixed seller cost, as a function of the buyer's value, is integrable
for any probability law. -/
private theorem integrable_tradeRule_cons_left (α s : ℝ) :
    Integrable (fun v => (tradeRule S B α ![s, v] : ℝ)) B.law := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun v => ?_)
  · exact ((measurable_coe_comp (measurable_tradeRule S B α)).comp
      (measurable_pi_iff.mpr fun i => by fin_cases i <;> simp; fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (tradeRule S B α _).2.1]
    exact (tradeRule S B α _).2.2

/-- The trade rule at a fixed buyer value, as a function of the seller's cost, is integrable
for any probability law. -/
private theorem integrable_tradeRule_cons_right (α s : ℝ) :
    Integrable (fun v => (tradeRule S B α ![v, s] : ℝ)) S.law := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun v => ?_)
  · exact ((measurable_coe_comp (measurable_tradeRule S B α)).comp
      (measurable_pi_iff.mpr fun i => by fin_cases i <;> simp; fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (tradeRule S B α _).2.1]
    exact (tradeRule S B α _).2.2

/-- Under seller regularity the seller's interim probability of trade in `tradeRule S B α` is
nonincreasing.

Proof sketch. For `s ≤ s'` in the interval rewrite both sides with
`sellerTradeProb_eq_integral S B (measurable_tradeRule S B α)` and apply `integral_mono` with
`tradeRule_anti_seller S B (ValueDistribution.monotoneOn_virtualCost hS hα)`.  Each integrand
is measurable (`measurable_coe_comp (measurable_tradeRule S B α)` composed with the measurable
map `v ↦ ![s, v]`) and bounded by `1`, hence integrable for the probability measure `B.law`
(`Integrable.of_bound`). -/
theorem antitoneOn_sellerTradeProb_tradeRule
    (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    AntitoneOn (sellerTradeProb S B (tradeRule S B α)) (Icc S.lo S.hi) := by
  intro s hs s' hs' hss'
  rw [sellerTradeProb_eq_integral S B (measurable_tradeRule S B α),
    sellerTradeProb_eq_integral S B (measurable_tradeRule S B α)]
  exact integral_mono (integrable_tradeRule_cons_left S B α s')
    (integrable_tradeRule_cons_left S B α s)
    (tradeRule_anti_seller S B (ValueDistribution.monotoneOn_virtualCost hS hα) hs hs' hss')

/-- Under buyer regularity the buyer's interim probability of trade in `tradeRule S B α` is
nondecreasing.

Proof sketch. As `antitoneOn_sellerTradeProb_tradeRule`, with `buyerTradeProb_eq_integral`,
`tradeRule_mono_buyer` and `ValueDistribution.monotoneOn_virtualValue hB hα`. -/
theorem monotoneOn_buyerTradeProb_tradeRule
    (hB : MonotoneOn (B.virtualValue 1) (Icc B.lo B.hi)) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    MonotoneOn (buyerTradeProb S B (tradeRule S B α)) (Icc B.lo B.hi) := by
  intro s hs s' hs' hss'
  rw [buyerTradeProb_eq_integral S B (measurable_tradeRule S B α),
    buyerTradeProb_eq_integral S B (measurable_tradeRule S B α)]
  exact integral_mono (integrable_tradeRule_cons_right S B α s)
    (integrable_tradeRule_cons_right S B α s')
    (tradeRule_mono_buyer S B (ValueDistribution.monotoneOn_virtualValue hB hα) hs hs' hss')

/-- **Headline** (Myerson and Satterthwaite 1983, Theorem 2, existence of the multiplier).  If
the seller's virtual cost is monotone and the lowest value is at most the highest cost, some
`α ∈ [0, 1]` makes the expected virtual surplus of the trade rule
"trade iff `c₁(θ 0, α) ≤ c₂(θ 1, α)`" equal to zero.

Proof sketch. `intermediate_value_Icc zero_le_one (continuousOn_virtualSurplus_tradeRule S B hS)`
maps `Icc 0 1` onto a set containing `Icc (G 0) (G 1)` with
`G α = virtualSurplus S B (tradeRule S B α)`; `0` lies in it by
`virtualSurplus_tradeRule_zero_nonpos S B h` and `virtualSurplus_tradeRule_one_nonneg S B`. -/
theorem exists_virtualSurplus_tradeRule_eq_zero
    (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi)) (h : B.lo ≤ S.hi) :
    ∃ α ∈ Icc (0 : ℝ) 1, virtualSurplus S B (tradeRule S B α) = 0 := by
  obtain ⟨α, hα, hα0⟩ := intermediate_value_Icc (zero_le_one' ℝ)
    (continuousOn_virtualSurplus_tradeRule S B hS) ⟨virtualSurplus_tradeRule_zero_nonpos S B h,
    virtualSurplus_tradeRule_one_nonneg S B⟩
  exact ⟨α, hα, hα0⟩

/-- Under regularity, a trade rule `tradeRule S B α`, `α ∈ [0, 1]`, with zero virtual surplus
is implemented by a mechanism in which the two worst-off types get zero.

Proof sketch. `exists_mechanism_of_virtualSurplus_nonneg S B (measurable_tradeRule S B α)
(antitoneOn_sellerTradeProb_tradeRule S B hS hα) (monotoneOn_buyerTradeProb_tradeRule S B hB hα)
h0.ge`, then rewrite the last component with `h0`. -/
theorem exists_mechanism_alloc_eq_tradeRule (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi))
    (hB : MonotoneOn (B.virtualValue 1) (Icc B.lo B.hi)) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (h0 : virtualSurplus S B (tradeRule S B α) = 0) :
    ∃ M : Mechanism (env S B), M.alloc = tradeRule S B α ∧ M.IsBIC ∧ M.IsIR ∧
      M.IsBudgetBalanced ∧ M.truthfulUtility 0 S.hi = 0 ∧ M.truthfulUtility 1 B.lo = 0 := by
  obtain ⟨M, hM, hBIC, hIR, hBB, h1, h2⟩ := exists_mechanism_of_virtualSurplus_nonneg S B
    (measurable_tradeRule S B α) (antitoneOn_sellerTradeProb_tradeRule S B hS hα)
    (monotoneOn_buyerTradeProb_tradeRule S B hB hα) h0.ge
  exact ⟨M, hM, hBIC, hIR, hBB, h1, h2.trans h0⟩

/-- **Headline** (Myerson and Satterthwaite 1983, Theorem 2).  If the seller's virtual cost and
the buyer's virtual value are monotone and the lowest value is at most the highest cost, there
is `α ∈ [0, 1]` and an incentive compatible, interim individually rational, ex post budget
balanced mechanism that trades if and only if `c₁(θ 0, α) ≤ c₂(θ 1, α)`, gives zero to the
highest-cost seller and to the lowest-value buyer, and maximizes the expected gains from trade
among all incentive compatible, individually rational, budget balanced mechanisms.

Proof sketch. `exists_virtualSurplus_tradeRule_eq_zero` gives `α`;
`exists_mechanism_alloc_eq_tradeRule` gives `M`; optimality is
`gains_le_of_virtualSurplus_eq_zero S B hα h0` after rewriting `M.alloc`. -/
theorem exists_secondBest (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi))
    (hB : MonotoneOn (B.virtualValue 1) (Icc B.lo B.hi)) (h : B.lo ≤ S.hi) :
    ∃ α ∈ Icc (0 : ℝ) 1, ∃ M : Mechanism (env S B), M.alloc = tradeRule S B α ∧ M.IsBIC ∧
      M.IsIR ∧ M.IsBudgetBalanced ∧ M.truthfulUtility 0 S.hi = 0 ∧
      M.truthfulUtility 1 B.lo = 0 ∧
      ∀ M' : Mechanism (env S B), M'.IsBIC → M'.IsIR → M'.IsBudgetBalanced →
        gains S B M'.alloc ≤ gains S B M.alloc := by
  obtain ⟨α, hα, h0⟩ := exists_virtualSurplus_tradeRule_eq_zero S B hS h
  obtain ⟨M, hM, hBIC, hIR, hBB, h1, h2⟩ := exists_mechanism_alloc_eq_tradeRule S B hS hB hα h0
  refine ⟨α, hα, M, hM, hBIC, hIR, hBB, h1, h2, fun M' hBIC' hIR' hBB' => ?_⟩
  rw [hM]
  exact gains_le_of_virtualSurplus_eq_zero S B hα h0 hBIC' hIR' hBB'

end BilateralTrade

end Auctions
