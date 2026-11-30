/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Benchmarks

/-!
# Interim-monotone trade rules

A trade rule is *interim monotone* when the seller's interim probability of trade is
nonincreasing in her cost and the buyer's is nondecreasing in his value, on the two intervals
of types (`BilateralTrade.IsInterimMonotone`).  By the Myerson–Satterthwaite characterization,
a measurable interim-monotone rule with nonnegative virtual surplus is implementable, so its
gains are at most the second best (`IsInterimMonotone.gains_le_secondBest`).

A rule that is pointwise nonincreasing in the seller's cost and nondecreasing in the buyer's
value is interim monotone (`isInterimMonotone_of_pointwise`).
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) {p : (Fin 2 → ℝ) → unitInterval}

/-- A trade rule is interim monotone if the seller's interim probability of trade is
nonincreasing on `[S.lo, S.hi]` and the buyer's is nondecreasing on `[B.lo, B.hi]`. -/
def IsInterimMonotone (p : (Fin 2 → ℝ) → unitInterval) : Prop :=
  AntitoneOn (sellerTradeProb S B p) (Icc S.lo S.hi) ∧
    MonotoneOn (buyerTradeProb S B p) (Icc B.lo B.hi)

/-- A measurable trade rule at a fixed seller cost is integrable in the buyer's value. -/
theorem integrable_coe_cons_left (hp : Measurable p) (s : ℝ) :
    Integrable (fun v => (p ![s, v] : ℝ)) B.law := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun v => ?_)
  · exact ((measurable_coe_comp hp).comp
      (measurable_pi_iff.mpr fun i => by fin_cases i <;> simp; fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (p _).2.1]
    exact (p _).2.2

/-- A measurable trade rule at a fixed buyer value is integrable in the seller's cost. -/
theorem integrable_coe_cons_right (hp : Measurable p) (v : ℝ) :
    Integrable (fun s => (p ![s, v] : ℝ)) S.law := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun s => ?_)
  · exact ((measurable_coe_comp hp).comp
      (measurable_pi_iff.mpr fun i => by fin_cases i <;> simp; fun_prop)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (p _).2.1]
    exact (p _).2.2

/-- A measurable trade rule that is pointwise nonincreasing in the seller's cost and
nondecreasing in the buyer's value is interim monotone (on the whole line, in fact).

Proof sketch. Seller: for `s ≤ s'` rewrite both sides with `sellerTradeProb_eq_integral S B hp`
and apply `MeasureTheory.integral_mono` with `integrable_coe_cons_left B hp` twice and
`fun v => h0 s s' v hss'` (coerced: `Subtype.coe_le_coe`).  Buyer: the same with
`buyerTradeProb_eq_integral`, `integrable_coe_cons_right S hp` and `h1`. -/
theorem isInterimMonotone_of_pointwise (hp : Measurable p)
    (h0 : ∀ s s' v : ℝ, s ≤ s' → p ![s', v] ≤ p ![s, v])
    (h1 : ∀ s v v' : ℝ, v ≤ v' → p ![s, v] ≤ p ![s, v']) : IsInterimMonotone S B p := by
  refine ⟨fun s _ s' _ hss' => ?_, fun v _ v' _ hvv' => ?_⟩
  · rw [sellerTradeProb_eq_integral S B hp, sellerTradeProb_eq_integral S B hp]
    exact integral_mono (integrable_coe_cons_left B hp s') (integrable_coe_cons_left B hp s)
      fun v => Subtype.coe_le_coe.mpr (h0 s s' v hss')
  · rw [buyerTradeProb_eq_integral S B hp, buyerTradeProb_eq_integral S B hp]
    exact integral_mono (integrable_coe_cons_right S hp v) (integrable_coe_cons_right S hp v')
      fun s => Subtype.coe_le_coe.mpr (h1 s v v' hvv')

variable {S B}

/-- The gains of a measurable interim-monotone trade rule with nonnegative virtual surplus are
at most the second best. -/
theorem IsInterimMonotone.gains_le_secondBest (h : IsInterimMonotone S B p) (hp : Measurable p)
    (h0 : 0 ≤ virtualSurplus S B p) : gains S B p ≤ secondBest S B :=
  gains_le_secondBest_of_virtualSurplus_nonneg S B hp h.1 h.2 h0

/-- Under regularity the virtual-gain-maximizing rules are interim monotone. -/
example (hS : MonotoneOn (S.virtualCost 1) (Icc S.lo S.hi))
    (hB : MonotoneOn (B.virtualValue 1) (Icc B.lo B.hi)) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    IsInterimMonotone S B (tradeRule S B α) :=
  ⟨antitoneOn_sellerTradeProb_tradeRule S B hS hα, monotoneOn_buyerTradeProb_tradeRule S B hB hα⟩

end BilateralTrade

end Auctions
