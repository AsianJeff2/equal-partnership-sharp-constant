/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.Basic

/-!
# The split-the-difference double auction

In the double auction of Chatterjee and Samuelson (1983) the seller names an ask `s` and the
buyer a bid `b`.  If `s ≤ b` the object is traded at the price `(s + b) / 2`; otherwise there is
no trade and no payment.

Ties `s = b` trade here.  Some accounts of the game trade only when the bid is strictly higher;
against a strictly increasing strategy a given ask or bid ties with a single type of the other
agent, which has probability zero, so expected payoffs do not depend on the tie rule.

## Main definitions

* `DoubleAuction.sellerPayoff v s b`, `DoubleAuction.buyerPayoff v s b`: ex post payoffs of a
  seller with cost `v`, respectively a buyer with value `v`.
* `DoubleAuction.IsBayesNash S B σ₁ σ₂`: the strategies `σ₁` (ask as a function of the cost) and
  `σ₂` (bid as a function of the value) form a Bayesian Nash equilibrium: no type of either
  agent gains by deviating to any real number.
* `DoubleAuction.IsAdmissible S B σ₁ σ₂`: both strategies are measurable and bounded on the
  type intervals, so that all expected payoffs are genuine integrals.
* `DoubleAuction.mechanism S B h`: the direct mechanism induced by admissible strategies.

## Main statements

* `interimUtility_mechanism_zero`, `interimUtility_mechanism_one`: reporting `r` in the induced
  mechanism is bidding as type `r` in the double auction.
* `IsBayesNash.isBIC`, `IsBayesNash.isIR`, `isBudgetBalanced_mechanism`: the direct mechanism
  induced by an equilibrium is incentive compatible, interim individually rational (each agent
  can avoid trade by an extreme bid) and ex post budget balanced.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

namespace DoubleAuction

/-- The payoff of a seller with cost `v` who asks `s` when the buyer bids `b`. -/
noncomputable def sellerPayoff (v s b : ℝ) : ℝ :=
  if s ≤ b then (s + b) / 2 - v else 0

/-- The payoff of a buyer with value `v` who bids `b` when the seller asks `s`. -/
noncomputable def buyerPayoff (v s b : ℝ) : ℝ :=
  if s ≤ b then v - (s + b) / 2 else 0

variable (S B : ValueDistribution) (σ₁ σ₂ : ℝ → ℝ)

/-- The strategies `σ₁` of the seller and `σ₂` of the buyer are a Bayesian Nash equilibrium of
the double auction: for every type in the interval, no deviation to any real ask or bid raises
the expected payoff against the other agent's strategy.

The expected payoffs are Bochner integrals, which are `0` for a non-integrable payoff.  They are
genuine expectations when the strategies are admissible (`DoubleAuction.IsAdmissible`), and the
definition is only meaningful together with that hypothesis: every statement about equilibria
in this library assumes both. -/
structure IsBayesNash : Prop where
  /-- No seller type gains by deviating to another ask. -/
  seller : ∀ v ∈ Icc S.lo S.hi, ∀ s : ℝ,
    ∫ w, sellerPayoff v s (σ₂ w) ∂B.law ≤ ∫ w, sellerPayoff v (σ₁ v) (σ₂ w) ∂B.law
  /-- No buyer type gains by deviating to another bid. -/
  buyer : ∀ v ∈ Icc B.lo B.hi, ∀ b : ℝ,
    ∫ w, buyerPayoff v (σ₁ w) b ∂S.law ≤ ∫ w, buyerPayoff v (σ₁ w) (σ₂ v) ∂S.law

/-- Admissible strategies: measurable and bounded on the type intervals. -/
structure IsAdmissible : Prop where
  /-- The seller's strategy is measurable. -/
  measurable_seller : Measurable σ₁
  /-- The buyer's strategy is measurable. -/
  measurable_buyer : Measurable σ₂
  /-- The seller's asks are bounded on the interval of costs. -/
  bounded_seller : ∃ C, ∀ v ∈ Icc S.lo S.hi, |σ₁ v| ≤ C
  /-- The buyer's bids are bounded on the interval of values. -/
  bounded_buyer : ∃ C, ∀ v ∈ Icc B.lo B.hi, |σ₂ v| ≤ C

/-- The trade rule induced by the strategies: trade when the ask is at most the bid. -/
noncomputable def alloc (θ : Fin 2 → ℝ) : unitInterval :=
  if σ₁ (θ 0) ≤ σ₂ (θ 1) then 1 else 0

/-- The payments induced by the strategies: under trade the buyer pays the seller the average
of the ask and the bid. -/
noncomputable def transfer (i : Fin 2) (θ : Fin 2 → ℝ) : ℝ :=
  side i * if σ₁ (θ 0) ≤ σ₂ (θ 1) then (σ₁ (θ 0) + σ₂ (θ 1)) / 2 else 0

variable {S B σ₁ σ₂}

/-- The induced trade rule is measurable.

Proof sketch. `Measurable.ite` on the set `{θ | σ₁ (θ 0) ≤ σ₂ (θ 1)}`, measurable by
`measurableSet_le (h₁.comp (measurable_pi_apply 0)) (h₂.comp (measurable_pi_apply 1))`. -/
theorem measurable_alloc (h₁ : Measurable σ₁) (h₂ : Measurable σ₂) :
    Measurable (alloc σ₁ σ₂) :=
  Measurable.ite
    (measurableSet_le (h₁.comp (measurable_pi_apply 0)) (h₂.comp (measurable_pi_apply 1)))
    measurable_const measurable_const

/-- The induced payments are measurable.

Proof sketch. `measurable_const.mul (Measurable.ite _ _ measurable_const)` with the set of
`measurable_alloc` and `((h₁.comp _).add (h₂.comp _)).div_const 2`. -/
theorem measurable_transfer (h₁ : Measurable σ₁) (h₂ : Measurable σ₂) (i : Fin 2) :
    Measurable (transfer σ₁ σ₂ i) :=
  measurable_const.mul (Measurable.ite
    (measurableSet_le (h₁.comp (measurable_pi_apply 0)) (h₂.comp (measurable_pi_apply 1)))
    (((h₁.comp (measurable_pi_apply 0)).add (h₂.comp (measurable_pi_apply 1))).div_const 2)
    measurable_const)

/-- The induced payments are bounded on the type box.

Proof sketch. With `C₁`, `C₂` from `h.bounded_seller`, `h.bounded_buyer`, the bound
`(C₁ + C₂) / 2` works (`0 ≤ C₁`, `0 ≤ C₂` from the bounds at `S.lo`, `B.lo`): `abs_mul`,
`|side i| = 1` (`fin_cases i`), `split_ifs`, `abs_div`, `abs_add_le`, `mem_typeBox_iff`. -/
theorem exists_abs_transfer_le (h : IsAdmissible S B σ₁ σ₂) (i : Fin 2) :
    ∃ C, ∀ θ ∈ (env S B).typeBox, |transfer σ₁ σ₂ i θ| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := h.bounded_seller
  obtain ⟨C₂, hC₂⟩ := h.bounded_buyer
  refine ⟨|C₁| + |C₂|, fun θ hθ => ?_⟩
  rw [mem_typeBox_iff] at hθ
  have ha := (hC₁ _ hθ.1).trans (le_abs_self C₁)
  have hb := (hC₂ _ hθ.2).trans (le_abs_self C₂)
  have hs : |side i| = 1 := by fin_cases i <;> simp
  have h₁ := abs_nonneg C₁
  have h₂ := abs_nonneg C₂
  simp only [transfer, abs_mul, hs, one_mul]
  split_ifs
  · rw [abs_div, abs_two]
    have := abs_add_le (σ₁ (θ 0)) (σ₂ (θ 1))
    linarith
  · simp only [abs_zero]
    positivity

/-- The direct mechanism induced by admissible strategies: each agent reports a type and the
mechanism bids for it. -/
noncomputable def mechanism (h : IsAdmissible S B σ₁ σ₂) : Mechanism (env S B) :=
  Mechanism.ofBounded (alloc σ₁ σ₂) (transfer σ₁ σ₂)
    (measurable_alloc h.measurable_seller h.measurable_buyer)
    (measurable_transfer h.measurable_seller h.measurable_buyer) (exists_abs_transfer_le h)

@[simp]
theorem alloc_mechanism (h : IsAdmissible S B σ₁ σ₂) : (mechanism h).alloc = alloc σ₁ σ₂ :=
  rfl

@[simp]
theorem payment_mechanism (h : IsAdmissible S B σ₁ σ₂) :
    (mechanism h).payment = transfer σ₁ σ₂ :=
  rfl

/-- The induced mechanism balances the budget at every profile. -/
theorem isBudgetBalanced_mechanism (h : IsAdmissible S B σ₁ σ₂) :
    (mechanism h).IsBudgetBalanced := by
  rw [isBudgetBalanced_iff]
  intro θ _
  simp only [payment_mechanism, transfer, side_zero, side_one]
  ring

/-- The seller's ex post utility in the induced mechanism is the double auction payoff.

Proof sketch. Unfold `Mechanism.utility`, `alloc`, `transfer`, `sellerPayoff`; `value_zero`,
`side_zero`; `split_ifs <;> simp` and `ring`. -/
theorem utility_mechanism_zero (h : IsAdmissible S B σ₁ σ₂) (t : ℝ) (θ : Fin 2 → ℝ) :
    (mechanism h).utility 0 t θ = sellerPayoff t (σ₁ (θ 0)) (σ₂ (θ 1)) := by
  simp only [Mechanism.utility, alloc_mechanism, payment_mechanism, value_zero, alloc, transfer,
    side_zero, sellerPayoff]
  split_ifs
  · simp
    ring
  · simp

/-- The buyer's ex post utility in the induced mechanism is the double auction payoff.

Proof sketch. As `utility_mechanism_zero`, with `value_one`, `side_one`, `buyerPayoff`. -/
theorem utility_mechanism_one (h : IsAdmissible S B σ₁ σ₂) (t : ℝ) (θ : Fin 2 → ℝ) :
    (mechanism h).utility 1 t θ = buyerPayoff t (σ₁ (θ 0)) (σ₂ (θ 1)) := by
  simp only [Mechanism.utility, alloc_mechanism, payment_mechanism, value_one, alloc, transfer,
    side_one, buyerPayoff]
  split_ifs <;> simp

/-- The seller's payoff is measurable in measurable asks and bids. -/
theorem measurable_sellerPayoff {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (v : ℝ) :
    Measurable fun x => sellerPayoff v (f x) (g x) := by
  unfold sellerPayoff
  exact Measurable.ite (measurableSet_le hf hg) (((hf.add hg).div_const 2).sub_const v)
    measurable_const

/-- The buyer's payoff is measurable in measurable asks and bids. -/
theorem measurable_buyerPayoff {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (v : ℝ) :
    Measurable fun x => buyerPayoff v (f x) (g x) := by
  unfold buyerPayoff
  exact Measurable.ite (measurableSet_le hf hg) (((hf.add hg).div_const 2).const_sub v)
    measurable_const

/-- A seller of cost `t` who reports `r` gets the expected payoff of asking `σ₁ r`.

Proof sketch. Unfold `Mechanism.interimUtility`; `interim_zero` needs measurability of
`(mechanism h).utility 0 t`, which by `utility_mechanism_zero` (`funext`) is a measurable
`ite`; then `utility_mechanism_zero` and `Matrix.cons_val_zero`, `Matrix.cons_val_one`. -/
theorem interimUtility_mechanism_zero (h : IsAdmissible S B σ₁ σ₂) (t r : ℝ) :
    (mechanism h).interimUtility 0 t r = ∫ w, sellerPayoff t (σ₁ r) (σ₂ w) ∂B.law := by
  have hu : (mechanism h).utility 0 t = fun θ => sellerPayoff t (σ₁ (θ 0)) (σ₂ (θ 1)) :=
    funext (utility_mechanism_zero h t)
  have hm : Measurable fun θ : Fin 2 → ℝ => sellerPayoff t (σ₁ (θ 0)) (σ₂ (θ 1)) :=
    measurable_sellerPayoff (h.measurable_seller.comp (measurable_pi_apply 0))
      (h.measurable_buyer.comp (measurable_pi_apply 1)) t
  rw [Mechanism.interimUtility, hu, interim_zero S B hm]
  simp

/-- A buyer of value `t` who reports `r` gets the expected payoff of bidding `σ₂ r`.

Proof sketch. As `interimUtility_mechanism_zero`, with `interim_one` and
`utility_mechanism_one`. -/
theorem interimUtility_mechanism_one (h : IsAdmissible S B σ₁ σ₂) (t r : ℝ) :
    (mechanism h).interimUtility 1 t r = ∫ w, buyerPayoff t (σ₁ w) (σ₂ r) ∂S.law := by
  have hu : (mechanism h).utility 1 t = fun θ => buyerPayoff t (σ₁ (θ 0)) (σ₂ (θ 1)) :=
    funext (utility_mechanism_one h t)
  have hm : Measurable fun θ : Fin 2 → ℝ => buyerPayoff t (σ₁ (θ 0)) (σ₂ (θ 1)) :=
    measurable_buyerPayoff (h.measurable_seller.comp (measurable_pi_apply 0))
      (h.measurable_buyer.comp (measurable_pi_apply 1)) t
  rw [Mechanism.interimUtility, hu, interim_one S B hm]
  simp

/-- **The direct mechanism induced by a Bayesian Nash equilibrium is incentive compatible.**

Proof sketch. `Fin.forall_fin_two`; for the seller rewrite both sides with
`interimUtility_mechanism_zero` (`Mechanism.truthfulUtility` is `interimUtility` at `t t`) and
apply `hN.seller t ht (σ₁ s)`; for the buyer `hN.buyer t ht (σ₂ s)`. -/
theorem IsBayesNash.isBIC (hN : IsBayesNash S B σ₁ σ₂) (h : IsAdmissible S B σ₁ σ₂) :
    (mechanism h).IsBIC := by
  refine Fin.forall_fin_two.2 ⟨fun t ht s _ => ?_, fun t ht s _ => ?_⟩
  · rw [Mechanism.truthfulUtility, interimUtility_mechanism_zero, interimUtility_mechanism_zero]
    exact hN.seller t ht (σ₁ s)
  · rw [Mechanism.truthfulUtility, interimUtility_mechanism_one, interimUtility_mechanism_one]
    exact hN.buyer t ht (σ₂ s)

/-- A seller can avoid trade: some ask gives expected payoff zero against an admissible buyer
strategy.

Proof sketch. With `C` from `h.bounded_buyer` take `s = C + 1`.  For `w ∈ Icc B.lo B.hi`
(`B.ae_mem_Icc`), `σ₂ w ≤ |σ₂ w| ≤ C < s`, so `sellerPayoff v s (σ₂ w) = 0` (`if_neg`);
`integral_eq_zero_of_ae`. -/
theorem exists_integral_sellerPayoff_eq_zero (h : IsAdmissible S B σ₁ σ₂) (v : ℝ) :
    ∃ s, ∫ w, sellerPayoff v s (σ₂ w) ∂B.law = 0 := by
  obtain ⟨C, hC⟩ := h.bounded_buyer
  refine ⟨C + 1, integral_eq_zero_of_ae (B.ae_mem_Icc.mono fun w hw => ?_)⟩
  have := (le_abs_self _).trans (hC w hw)
  simp only [sellerPayoff, Pi.zero_apply]
  exact ite_eq_right_iff.2 fun h' => absurd h' (not_le.2 (by linarith))

/-- A buyer can avoid trade: some bid gives expected payoff zero against an admissible seller
strategy.

Proof sketch. With `C` from `h.bounded_seller` take `b = -C - 1`; for `w` in the interval
`b < -C ≤ σ₁ w` (`neg_abs_le`), so the payoff is `0`. -/
theorem exists_integral_buyerPayoff_eq_zero (h : IsAdmissible S B σ₁ σ₂) (v : ℝ) :
    ∃ b, ∫ w, buyerPayoff v (σ₁ w) b ∂S.law = 0 := by
  obtain ⟨C, hC⟩ := h.bounded_seller
  refine ⟨-C - 1, integral_eq_zero_of_ae (S.ae_mem_Icc.mono fun w hw => ?_)⟩
  have := (neg_abs_le _).trans' (neg_le_neg (hC w hw))
  simp only [buyerPayoff, Pi.zero_apply]
  exact ite_eq_right_iff.2 fun h' => absurd h' (not_le.2 (by linarith))

/-- **The direct mechanism induced by a Bayesian Nash equilibrium is interim individually
rational**, because each agent can avoid trade.

Proof sketch. `Fin.forall_fin_two`.  Seller of cost `t`: `truthfulUtility` is
`∫ w, sellerPayoff t (σ₁ t) (σ₂ w) ∂B.law` (`interimUtility_mechanism_zero`), which by
`hN.seller t ht s` is at least the payoff `0` of the ask `s` from
`exists_integral_sellerPayoff_eq_zero`.  Buyer: symmetric. -/
theorem IsBayesNash.isIR (hN : IsBayesNash S B σ₁ σ₂) (h : IsAdmissible S B σ₁ σ₂) :
    (mechanism h).IsIR := by
  refine Fin.forall_fin_two.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨s, hs⟩ := exists_integral_sellerPayoff_eq_zero h t
    rw [Mechanism.truthfulUtility, interimUtility_mechanism_zero, ← hs]
    exact hN.seller t ht s
  · obtain ⟨b, hb⟩ := exists_integral_buyerPayoff_eq_zero h t
    rw [Mechanism.truthfulUtility, interimUtility_mechanism_one, ← hb]
    exact hN.buyer t ht b

end DoubleAuction

end BilateralTrade

end Auctions
