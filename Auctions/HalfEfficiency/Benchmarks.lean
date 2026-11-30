/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.Existence
import Auctions.BilateralTrade.WeakBudgetBalance

/-!
# First-best and second-best gains from trade

The two benchmarks of bilateral trade, in the library's terms.  For independent seller and buyer
distributions `S B : ValueDistribution`:

* `BilateralTrade.firstBest S B = E[max (θ 1 - θ 0) 0]` is the expected gains from trade of the
  efficient rule (trade whenever the buyer's value exceeds the seller's cost);
* `BilateralTrade.secondBest S B` is the supremum of the expected gains from trade over all
  Bayesian incentive compatible, interim individually rational, ex post budget balanced
  mechanisms `M : Mechanism (env S B)` (trade rules may be randomized: an alternative is a
  probability of trade in `unitInterval`).

These are the quantities `FB` and `SB` of Liu, Qin, Ren and Wang, *Second-Best Bilateral Trade is
1/2 Efficient* (arXiv:2606.03849), restricted to the library's class of distributions: **the
density case**.  That paper allows every Borel probability measure on `[0, 1]`, so also atoms,
discrete laws, gaps in the support and densities that vanish; a `ValueDistribution` has a
continuous positive density on a compact interval, hence none of these.  After an affine change of
scale a pair of `ValueDistribution`s is a pair of the paper's class, and the two notions of `SB`
agree, so the library's class is a strict subclass: a lower bound on `SB / FB` for the paper's
class implies the same bound here but not conversely, while tightness inside the library's class
is the stronger statement.

Budget balance.  `secondBest` is defined with ex post (strong) budget balance.  Replacing it by
weak budget balance (`Mechanism.IsWeaklyBudgetBalanced`: the buyer pays at least what the seller
receives) gives the same set of attainable gains (`weakFeasibleGains_eq`) and so the same second
best; every upper bound on `secondBest` is therefore a bound for all incentive compatible,
individually rational, weakly budget balanced mechanisms
(`gains_le_secondBest_of_isWeaklyBudgetBalanced`).

## Main definitions

* `BilateralTrade.firstBest`, `BilateralTrade.feasibleGains`, `BilateralTrade.secondBest`.

## Main statements

* `BilateralTrade.gains_le_firstBest`: no trade rule yields more than the first best.
* `BilateralTrade.secondBest_nonneg`, `BilateralTrade.secondBest_le_firstBest`:
  `0 ≤ secondBest ≤ firstBest`.
* `BilateralTrade.gains_le_secondBest`, `BilateralTrade.secondBest_le_of_forall`: the two halves of
  the supremum property.
* `BilateralTrade.weakFeasibleGains_eq`, `BilateralTrade.secondBest_eq_sSup_weakFeasibleGains`,
  `BilateralTrade.gains_le_secondBest_of_isWeaklyBudgetBalanced`: weak budget balance gives the
  same second best.
* `BilateralTrade.feasibleGains_eq`: by Myerson and Satterthwaite's Theorem 1
  (`implementable_iff`), the supremum is over measurable trade rules with monotone interim
  probabilities of trade and nonnegative virtual surplus.
* `BilateralTrade.secondBest_le_gains_tradeRule`: the upper bound of Theorem 2, with no regularity
  assumption; `BilateralTrade.exists_secondBest_eq_gains_tradeRule`: under regularity the second
  best is attained by a trade rule `tradeRule S B α` with zero virtual surplus.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- The first-best gains from trade `E[max (θ 1 - θ 0) 0]`: the expected gains of trading exactly
when the buyer's value exceeds the seller's cost. -/
noncomputable def firstBest : ℝ :=
  ∫ θ, max (θ 1 - θ 0) 0 ∂(env S B).prior

/-- The expected gains from trade attained by some Bayesian incentive compatible, interim
individually rational, ex post budget balanced mechanism. -/
def feasibleGains : Set ℝ :=
  {g | ∃ M : Mechanism (env S B), M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced ∧ gains S B M.alloc = g}

/-- The second-best gains from trade: the supremum of the expected gains from trade over
incentive compatible, individually rational, budget balanced mechanisms. -/
noncomputable def secondBest : ℝ :=
  sSup (feasibleGains S B)

theorem mem_feasibleGains_iff {g : ℝ} :
    g ∈ feasibleGains S B ↔ ∃ M : Mechanism (env S B),
      M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced ∧ gains S B M.alloc = g :=
  Iff.rfl

theorem secondBest_def : secondBest S B = sSup (feasibleGains S B) :=
  rfl

/-- The positive part of the gains from trade is integrable for the prior.

Proof sketch.  `Environment.integrable_of_abs_le_on_typeBox` with the bound `C` of
`exists_abs_sub_le S B`: the function is measurable (`measurable_pi_apply`, `Measurable.sub`,
`Measurable.max`, `measurable_const`), and on the type box
`|max (θ 1 - θ 0) 0| = max (θ 1 - θ 0) 0 ≤ |θ 1 - θ 0| ≤ C` (`abs_of_nonneg`, `le_max_right`,
`max_le (le_abs_self _) (abs_nonneg _)`). -/
theorem integrable_max_sub :
    Integrable (fun θ : Fin 2 → ℝ => max (θ 1 - θ 0) 0) (env S B).prior := by
  obtain ⟨C, hC⟩ := exists_abs_sub_le S B
  refine (env S B).integrable_of_abs_le_on_typeBox (B := C)
    (((measurable_pi_apply 1).sub (measurable_pi_apply 0)).max measurable_const) fun θ hθ => ?_
  rw [abs_of_nonneg (le_max_right _ _)]
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hC θ hθ)

theorem firstBest_nonneg : 0 ≤ firstBest S B :=
  integral_nonneg fun _ => le_max_right _ _

/-- No trade rule yields more than the first best.  (No measurability is assumed: the gains of a
trade rule whose integrand is not integrable are `0`.)

Proof sketch.  If `fun θ => (θ 1 - θ 0) * (p θ : ℝ)` is not integrable, `gains S B p = 0`
(`MeasureTheory.integral_undef`) and `firstBest_nonneg` concludes.  Otherwise
`MeasureTheory.integral_mono` with `integrable_max_sub S B` and the pointwise bound
`(θ 1 - θ 0) * p θ ≤ max (θ 1 - θ 0) 0`: if `0 ≤ θ 1 - θ 0` use `mul_le_of_le_one_right` with
`(p θ).2.2` and `le_max_left`; otherwise `mul_nonpos_of_nonpos_of_nonneg` with `(p θ).2.1` and
`le_max_right`. -/
theorem gains_le_firstBest (p : (Fin 2 → ℝ) → unitInterval) : gains S B p ≤ firstBest S B := by
  by_cases hi : Integrable (fun θ : Fin 2 → ℝ => (θ 1 - θ 0) * (p θ : ℝ)) (env S B).prior
  · refine integral_mono hi (integrable_max_sub S B) fun θ => ?_
    rcases le_total 0 (θ 1 - θ 0) with h | h
    · exact (mul_le_of_le_one_right h (p θ).2.2).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg h (p θ).2.1).trans (le_max_right _ _)
  · rw [gains, integral_undef hi]
    exact firstBest_nonneg S B

/-- The first best is the expected gains from trade of the efficient rule `tradeRule S B 0`.

Proof sketch.  Unfold `firstBest` and `gains`; the integrands agree at every `θ`
(`MeasureTheory.integral_congr_ae` with `Filter.Eventually.of_forall`, or `congr; funext`).  By
`coe_tradeRule` and `virtualGain_zero`, `(tradeRule S B 0 θ : ℝ) = if 0 ≤ θ 1 - θ 0 then 1 else 0`;
split on the sign of `θ 1 - θ 0` and use `max_eq_left`, `max_eq_right`, `mul_one`, `mul_zero`. -/
theorem firstBest_eq_gains_tradeRule_zero : firstBest S B = gains S B (tradeRule S B 0) := by
  unfold firstBest gains
  congr 1
  funext θ
  rw [coe_tradeRule, virtualGain_zero]
  split_ifs with h
  · rw [max_eq_left h, mul_one]
  · rw [max_eq_right (not_le.1 h).le, mul_zero]

/-- Never trading is feasible, so `0` is a feasible level of gains.

Proof sketch.  Apply `exists_mechanism_of_virtualSurplus_nonneg S B` to the constant trade rule
`fun _ => 0` (`measurable_const`).  Its interim probabilities of trade are constant: unfold
`sellerTradeProb`, `buyerTradeProb` and `interim`; the integrand is `0`, so both are the zero
function (`Set.Icc.coe_zero`, `MeasureTheory.integral_zero`) and `antitoneOn_const`,
`monotoneOn_const` apply.  Its virtual surplus and its gains are `0` for the same reason
(`mul_zero`, `integral_zero`).  The resulting mechanism has `M.alloc = fun _ => 0`; rewrite. -/
theorem zero_mem_feasibleGains : (0 : ℝ) ∈ feasibleGains S B := by
  have hS : sellerTradeProb S B (fun _ => 0) = fun _ => 0 := by
    funext s
    simp [sellerTradeProb, interim]
  have hB : buyerTradeProb S B (fun _ => 0) = fun _ => 0 := by
    funext s
    simp [buyerTradeProb, interim]
  have h0 : virtualSurplus S B (fun _ => 0) = 0 := by simp [virtualSurplus]
  obtain ⟨M, hM, hBIC, hIR, hBB, -⟩ := exists_mechanism_of_virtualSurplus_nonneg S B
    (p := fun _ => 0) measurable_const (hS ▸ antitoneOn_const) (hB ▸ monotoneOn_const) h0.ge
  exact ⟨M, hBIC, hIR, hBB, by rw [hM]; simp [gains]⟩

theorem feasibleGains_nonempty : (feasibleGains S B).Nonempty :=
  ⟨0, zero_mem_feasibleGains S B⟩

/-- The feasible gains are bounded above by the first best. -/
theorem bddAbove_feasibleGains : BddAbove (feasibleGains S B) :=
  ⟨firstBest S B, fun _ ⟨M, _, _, _, hg⟩ => hg ▸ gains_le_firstBest S B M.alloc⟩

/-- The second best is nonnegative. -/
theorem secondBest_nonneg : 0 ≤ secondBest S B :=
  le_csSup (bddAbove_feasibleGains S B) (zero_mem_feasibleGains S B)

/-- **Headline.**  The second best is at most the first best. -/
theorem secondBest_le_firstBest : secondBest S B ≤ firstBest S B :=
  csSup_le (feasibleGains_nonempty S B) fun _ ⟨M, _, _, _, hg⟩ =>
    hg ▸ gains_le_firstBest S B M.alloc

variable {S B} in
/-- The gains from trade of a feasible mechanism are at most the second best. -/
theorem gains_le_secondBest {M : Mechanism (env S B)} (hBIC : M.IsBIC) (hIR : M.IsIR)
    (hBB : M.IsBudgetBalanced) : gains S B M.alloc ≤ secondBest S B :=
  le_csSup (bddAbove_feasibleGains S B) ⟨M, hBIC, hIR, hBB, rfl⟩

/-- A bound on the gains from trade of every feasible mechanism is a bound on the second best. -/
theorem secondBest_le_of_forall {c : ℝ}
    (h : ∀ M : Mechanism (env S B), M.IsBIC → M.IsIR → M.IsBudgetBalanced →
      gains S B M.alloc ≤ c) : secondBest S B ≤ c :=
  csSup_le (feasibleGains_nonempty S B) fun _ ⟨M, hBIC, hIR, hBB, hg⟩ => hg ▸ h M hBIC hIR hBB

/-- For every `ε > 0` some feasible mechanism comes within `ε` of the second best. -/
theorem exists_secondBest_sub_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Mechanism (env S B), M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced ∧
      secondBest S B - ε < gains S B M.alloc := by
  obtain ⟨_, ⟨M, hBIC, hIR, hBB, rfl⟩, h⟩ :=
    exists_lt_of_lt_csSup (feasibleGains_nonempty S B) (sub_lt_self (secondBest S B) hε)
  exact ⟨M, hBIC, hIR, hBB, h⟩

/-- The expected gains from trade attained by some Bayesian incentive compatible, interim
individually rational, weakly budget balanced mechanism. -/
def weakFeasibleGains : Set ℝ :=
  {g | ∃ M : Mechanism (env S B),
    M.IsBIC ∧ M.IsIR ∧ M.IsWeaklyBudgetBalanced ∧ gains S B M.alloc = g}

/-- **Weak budget balance attains the same gains from trade as budget balance.** -/
theorem weakFeasibleGains_eq : weakFeasibleGains S B = feasibleGains S B := by
  ext g
  constructor
  · rintro ⟨M, hBIC, hIR, hW, rfl⟩
    obtain ⟨M', hM', hBIC', hIR', hBB'⟩ :=
      exists_isBudgetBalanced_of_isWeaklyBudgetBalanced S B hBIC hIR hW
    exact ⟨M', hBIC', hIR', hBB', by rw [hM']⟩
  · rintro ⟨M, hBIC, hIR, hBB, rfl⟩
    exact ⟨M, hBIC, hIR, hBB.isWeaklyBudgetBalanced, rfl⟩

/-- The second best is also the supremum of the gains from trade over incentive compatible,
individually rational, weakly budget balanced mechanisms. -/
theorem secondBest_eq_sSup_weakFeasibleGains : secondBest S B = sSup (weakFeasibleGains S B) := by
  rw [weakFeasibleGains_eq, secondBest]

variable {S B} in
/-- The gains from trade of an incentive compatible, individually rational, weakly budget balanced
mechanism are at most the second best. -/
theorem gains_le_secondBest_of_isWeaklyBudgetBalanced {M : Mechanism (env S B)} (hBIC : M.IsBIC)
    (hIR : M.IsIR) (hW : M.IsWeaklyBudgetBalanced) : gains S B M.alloc ≤ secondBest S B := by
  obtain ⟨M', hM', hBIC', hIR', hBB'⟩ :=
    exists_isBudgetBalanced_of_isWeaklyBudgetBalanced S B hBIC hIR hW
  exact hM' ▸ gains_le_secondBest hBIC' hIR' hBB'

/-- **The second-best program.**  By Myerson and Satterthwaite's Theorem 1, the feasible gains
are those of the measurable trade rules whose interim probabilities of trade are monotone and
whose virtual surplus is nonnegative.

Proof sketch.  `Set.ext`; unfold `feasibleGains`.  From left to right, given `M` take
`p = M.alloc` with `M.measurable_alloc`, and `(implementable_iff S B M.measurable_alloc).mp
⟨M, rfl, hBIC, hIR, hBB⟩` gives the three conditions.  From right to left,
`(implementable_iff S B hp).mpr ⟨hS, hB, h0⟩` gives `M` with `M.alloc = p`; rewrite the gains
with it. -/
theorem feasibleGains_eq :
    feasibleGains S B = {g | ∃ p : (Fin 2 → ℝ) → unitInterval, Measurable p ∧
      AntitoneOn (sellerTradeProb S B p) (Icc S.lo S.hi) ∧
      MonotoneOn (buyerTradeProb S B p) (Icc B.lo B.hi) ∧
      0 ≤ virtualSurplus S B p ∧ gains S B p = g} := by
  ext g
  constructor
  · rintro ⟨M, hBIC, hIR, hBB, rfl⟩
    obtain ⟨hS, hB, h0⟩ :=
      (implementable_iff S B M.measurable_alloc).mp ⟨M, rfl, hBIC, hIR, hBB⟩
    exact ⟨M.alloc, M.measurable_alloc, hS, hB, h0, rfl⟩
  · rintro ⟨p, hp, hS, hB, h0, rfl⟩
    obtain ⟨M, hM, hBIC, hIR, hBB⟩ := (implementable_iff S B hp).mpr ⟨hS, hB, h0⟩
    exact ⟨M, hBIC, hIR, hBB, by rw [hM]⟩

/-- The gains of a measurable trade rule with monotone interim probabilities of trade and
nonnegative virtual surplus are at most the second best. -/
theorem gains_le_secondBest_of_virtualSurplus_nonneg {p : (Fin 2 → ℝ) → unitInterval}
    (hp : Measurable p) (hS : AntitoneOn (sellerTradeProb S B p) (Icc S.lo S.hi))
    (hB : MonotoneOn (buyerTradeProb S B p) (Icc B.lo B.hi)) (h0 : 0 ≤ virtualSurplus S B p) :
    gains S B p ≤ secondBest S B := by
  obtain ⟨M, hM, hBIC, hIR, hBB, -⟩ := exists_mechanism_of_virtualSurplus_nonneg S B hp hS hB h0
  exact hM ▸ gains_le_secondBest hBIC hIR hBB

/-- **Theorem 2, upper bound, for the second best.**  If the trade rule `tradeRule S B α` has zero
virtual surplus for some `α ∈ [0, 1]`, the second best is at most its gains.  No regularity is
assumed. -/
theorem secondBest_le_gains_tradeRule {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (h0 : virtualSurplus S B (tradeRule S B α) = 0) :
    secondBest S B ≤ gains S B (tradeRule S B α) :=
  secondBest_le_of_forall S B fun _ hBIC hIR hBB =>
    gains_le_of_virtualSurplus_eq_zero S B hα h0 hBIC hIR hBB

/-- **Headline.**  Under regularity of both distributions (and `B.lo ≤ S.hi`) the second best is
attained: it is the gains from trade of a trade rule `tradeRule S B α` with zero virtual surplus,
implemented by a feasible mechanism.

The hypothesis `B.lo ≤ S.hi` is inherited from `exists_secondBest`.  In the remaining case
`S.hi < B.lo` every buyer value exceeds every seller cost, a posted price in `[S.hi, B.lo]`
implements trade with probability one, and the second best equals the first best; that case is
not stated here. -/
theorem exists_secondBest_eq_gains_tradeRule
    (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi))
    (hB : MonotoneOn (B.virtualValue 1) (Icc B.lo B.hi)) (h : B.lo ≤ S.hi) :
    ∃ α ∈ Icc (0 : ℝ) 1, secondBest S B = gains S B (tradeRule S B α) ∧
      virtualSurplus S B (tradeRule S B α) = 0 ∧
      ∃ M : Mechanism (env S B), M.alloc = tradeRule S B α ∧ M.IsBIC ∧ M.IsIR ∧
        M.IsBudgetBalanced := by
  obtain ⟨α, hα, M, hM, hBIC, hIR, hBB, h0, h1, hopt⟩ := exists_secondBest S B hS hB h
  refine ⟨α, hα, ?_, ?_, M, hM, hBIC, hIR, hBB⟩
  · rw [← hM]
    exact le_antisymm (secondBest_le_of_forall S B hopt) (gains_le_secondBest hBIC hIR hBB)
  · rw [← hM, virtualSurplus_eq_of_isBudgetBalanced S B hBIC hBB, h0, h1, add_zero]

/-- If the buyer's highest value is at most the seller's lowest cost, there are no gains from
trade.

Proof sketch.  `MeasureTheory.integral_eq_zero_of_ae`: by `(env S B).ae_mem_typeBox` and
`mem_typeBox_iff`, almost every `θ` has `θ 1 ≤ B.hi ≤ S.lo ≤ θ 0`, so `max (θ 1 - θ 0) 0 = 0`
(`max_eq_right`, `sub_nonpos`). -/
theorem firstBest_eq_zero_of_le (h : B.hi ≤ S.lo) : firstBest S B = 0 := by
  refine integral_eq_zero_of_ae ((env S B).ae_mem_typeBox.mono fun θ hθ => ?_)
  obtain ⟨⟨h0, -⟩, ⟨-, h1⟩⟩ := (mem_typeBox_iff S B).1 hθ
  exact max_eq_right (sub_nonpos.2 (h1.trans (h.trans h0)))

end BilateralTrade

end Auctions
