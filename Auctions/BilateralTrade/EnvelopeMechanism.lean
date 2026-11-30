/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.Identity

/-!
# The envelope mechanism for a trade rule

Given a measurable trade rule `p`, the *envelope mechanism* has trade rule `p` and lets the
buyer pay the seller

`buyerEnvelope p (θ 1) - sellerEnvelope p (θ 0) - E[buyerEnvelope p]`,

where `sellerEnvelope` and `buyerEnvelope` are the library's envelope payments
(`Environment.envelopePayment`) with base points `S.hi` and `B.lo`.  Each agent's payment
depends on the own report through the own envelope payment only, so the interim payments are
envelope payments up to constants and the truthful utilities are primitives of the interim
probabilities of trade.  The budget is balanced by construction, and the constant is chosen so
that the highest-cost seller gets exactly zero.

## Main statements

* `isBudgetBalanced_envelopeMechanism`.
* `truthfulUtility_envelopeMechanism_zero`, `truthfulUtility_envelopeMechanism_one`: the
  truthful utilities.
* `isBIC_envelopeMechanism`: incentive compatibility when the seller's interim probability of
  trade is nonincreasing and the buyer's is nondecreasing.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) (p : (Fin 2 → ℝ) → unitInterval)

/-- The seller's envelope payment, with the highest cost as base point. -/
noncomputable def sellerEnvelope (s : ℝ) : ℝ :=
  (env S B).envelopePayment p 0 S.hi s

/-- The buyer's envelope payment, with the lowest value as base point. -/
noncomputable def buyerEnvelope (s : ℝ) : ℝ :=
  (env S B).envelopePayment p 1 B.lo s

/-- The payments of the envelope mechanism: the buyer pays the seller
`buyerEnvelope p (θ 1) - sellerEnvelope p (θ 0) - E[buyerEnvelope p]`. -/
noncomputable def envelopeTransfer (i : Fin 2) (θ : Fin 2 → ℝ) : ℝ :=
  side i * (buyerEnvelope S B p (θ 1) - sellerEnvelope S B p (θ 0) -
    ∫ s, buyerEnvelope S B p s ∂B.law)

variable {p}

/-- The seller's envelope payment is integrable for the seller's law.

Proof sketch. Measurable by `Environment.measurable_envelopePayment` and bounded on
`Icc S.lo S.hi` by `Environment.exists_abs_envelopePayment_le` (agent `0`); `S.ae_mem_Icc` and
`Integrable.of_bound`. -/
theorem integrable_sellerEnvelope (hp : Measurable p) :
    Integrable (sellerEnvelope S B p) S.law := by
  obtain ⟨C, hC⟩ := (env S B).exists_abs_envelopePayment_le p 0 S.hi
  refine Integrable.of_bound ((env S B).measurable_envelopePayment hp 0 S.hi).aestronglyMeasurable
    C (S.ae_mem_Icc.mono fun s hs => ?_)
  rw [Real.norm_eq_abs]
  exact hC s hs

/-- The buyer's envelope payment is integrable for the buyer's law.

Proof sketch. As `integrable_sellerEnvelope`, for agent `1`. -/
theorem integrable_buyerEnvelope (hp : Measurable p) :
    Integrable (buyerEnvelope S B p) B.law := by
  obtain ⟨C, hC⟩ := (env S B).exists_abs_envelopePayment_le p 1 B.lo
  refine Integrable.of_bound ((env S B).measurable_envelopePayment hp 1 B.lo).aestronglyMeasurable
    C (B.ae_mem_Icc.mono fun s hs => ?_)
  rw [Real.norm_eq_abs]
  exact hC s hs

/-- The payments of the envelope mechanism are measurable.

Proof sketch. `measurable_const.mul`; the two envelope terms are
`Environment.measurable_envelopePayment` composed with `measurable_pi_apply`. -/
theorem measurable_envelopeTransfer (hp : Measurable p) (i : Fin 2) :
    Measurable (envelopeTransfer S B p i) := by
  have h0 := ((env S B).measurable_envelopePayment hp 0 S.hi).comp (measurable_pi_apply (X := fun _ : Fin 2 => ℝ) 0)
  have h1 := ((env S B).measurable_envelopePayment hp 1 B.lo).comp (measurable_pi_apply (X := fun _ : Fin 2 => ℝ) 1)
  exact measurable_const.mul ((h1.sub h0).sub measurable_const)

variable (p) in
/-- The payments of the envelope mechanism are bounded on the type box.

Proof sketch. With `C₀`, `C₁` from `Environment.exists_abs_envelopePayment_le` for the two
agents and `m = ∫ s, buyerEnvelope S B p s ∂B.law`, the bound `C₁ + C₀ + |m|` works:
`abs_mul`, `|side i| = 1` (`fin_cases i`), `abs_sub`, and `mem_typeBox_iff` for the two
coordinates. -/
theorem exists_abs_envelopeTransfer_le (i : Fin 2) :
    ∃ C, ∀ θ ∈ (env S B).typeBox, |envelopeTransfer S B p i θ| ≤ C := by
  obtain ⟨C₀, h₀⟩ := (env S B).exists_abs_envelopePayment_le p 0 S.hi
  obtain ⟨C₁, h₁⟩ := (env S B).exists_abs_envelopePayment_le p 1 B.lo
  refine ⟨C₁ + C₀ + |∫ s, buyerEnvelope S B p s ∂B.law|, fun θ hθ => ?_⟩
  rw [mem_typeBox_iff] at hθ
  have hside : |side i| = 1 := by fin_cases i <;> simp
  rw [envelopeTransfer, abs_mul, hside, one_mul]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) le_rfl)
  · exact h₁ _ hθ.2
  · exact h₀ _ hθ.1

variable (p) in
/-- The envelope mechanism of a measurable trade rule. -/
noncomputable def envelopeMechanism (hp : Measurable p) : Mechanism (env S B) :=
  Mechanism.ofBounded p (envelopeTransfer S B p) hp (measurable_envelopeTransfer S B hp)
    (exists_abs_envelopeTransfer_le S B p)

@[simp]
theorem alloc_envelopeMechanism (hp : Measurable p) : (envelopeMechanism S B p hp).alloc = p :=
  rfl

@[simp]
theorem payment_envelopeMechanism (hp : Measurable p) :
    (envelopeMechanism S B p hp).payment = envelopeTransfer S B p :=
  rfl

/-- The envelope mechanism balances the budget at every profile. -/
theorem isBudgetBalanced_envelopeMechanism (hp : Measurable p) :
    (envelopeMechanism S B p hp).IsBudgetBalanced := by
  rw [isBudgetBalanced_iff]
  intro θ _
  simp [envelopeTransfer]

/-- The seller's interim expected payment in the envelope mechanism is the seller's envelope
payment.

Proof sketch. `interim_zero` (with `measurable_envelopeTransfer`) turns the left side into
`∫ v, -(buyerEnvelope S B p v - sellerEnvelope S B p s - m) ∂B.law` with
`m = ∫ s, buyerEnvelope S B p s ∂B.law` (`simp [envelopeTransfer]`).  Then `integral_neg`,
`integral_sub` with `integrable_buyerEnvelope` and `integrable_const`, `integral_const`,
`probReal_univ`; `ring`. -/
theorem interim_envelopeTransfer_zero (hp : Measurable p) (s : ℝ) :
    interim (env S B).μ (envelopeTransfer S B p 0) 0 s = sellerEnvelope S B p s := by
  rw [interim_zero S B (measurable_envelopeTransfer S B hp 0)]
  simp only [envelopeTransfer, side_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, neg_one_mul]
  set m := ∫ s, buyerEnvelope S B p s ∂B.law
  have hi : Integrable (fun v => buyerEnvelope S B p v - sellerEnvelope S B p s) B.law :=
    (integrable_buyerEnvelope S B hp).sub (integrable_const _)
  rw [integral_neg, integral_sub hi (integrable_const _),
    integral_sub (integrable_buyerEnvelope S B hp) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul, m]
  ring

/-- The buyer's interim expected payment in the envelope mechanism is the buyer's envelope
payment minus the sum of the two expected envelope payments.

Proof sketch. `interim_one` turns the left side into
`∫ v, (buyerEnvelope S B p s - sellerEnvelope S B p v - m) ∂S.law`; `integral_sub` with
`integrable_sellerEnvelope` and `integrable_const`. -/
theorem interim_envelopeTransfer_one (hp : Measurable p) (s : ℝ) :
    interim (env S B).μ (envelopeTransfer S B p 1) 1 s =
      buyerEnvelope S B p s -
        ((∫ v, sellerEnvelope S B p v ∂S.law) + ∫ v, buyerEnvelope S B p v ∂B.law) := by
  rw [interim_one S B (measurable_envelopeTransfer S B hp 1)]
  simp only [envelopeTransfer, side_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul]
  set m := ∫ s, buyerEnvelope S B p s ∂B.law
  have hi : Integrable (fun v => buyerEnvelope S B p s - sellerEnvelope S B p v) S.law :=
    (integrable_const _).sub (integrable_sellerEnvelope S B hp)
  rw [integral_sub hi (integrable_const _),
    integral_sub (integrable_const _) (integrable_sellerEnvelope S B hp)]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- In the envelope mechanism a seller of cost `t` expects the integral of the interim
probability of trade from `t` to the highest cost.

Proof sketch. `Mechanism.truthfulUtility_eq_of_interim_payment` for agent `0` with `c = S.hi`,
`d = 0` and `interim_envelopeTransfer_zero` gives `∫ u in S.hi..t, interimSlope p 0 u`.  Then
`interimSlope_zero`, `intervalIntegral.integral_neg` and `intervalIntegral.integral_symm`. -/
theorem truthfulUtility_envelopeMechanism_zero (hp : Measurable p) {t : ℝ}
    (ht : t ∈ Icc S.lo S.hi) :
    (envelopeMechanism S B p hp).truthfulUtility 0 t = ∫ u in t..S.hi, sellerTradeProb S B p u := by
  have hpay : interim (env S B).μ ((envelopeMechanism S B p hp).payment 0) 0 t =
      (env S B).envelopePayment (envelopeMechanism S B p hp).alloc 0 S.hi t - 0 := by
    rw [sub_zero]
    exact interim_envelopeTransfer_zero S B hp t
  rw [(envelopeMechanism S B p hp).truthfulUtility_eq_of_interim_payment 0 ht hpay, add_zero]
  simp only [alloc_envelopeMechanism, interimSlope_zero, intervalIntegral.integral_neg,
    intervalIntegral.integral_symm S.hi t]

/-- In the envelope mechanism a buyer of value `t` expects the integral of the interim
probability of trade from the lowest value to `t`, plus a constant.

Proof sketch. `Mechanism.truthfulUtility_eq_of_interim_payment` for agent `1` with `c = B.lo`
and `d` the sum of the two expected envelope payments (`interim_envelopeTransfer_one`), then
`interimSlope_one`. -/
theorem truthfulUtility_envelopeMechanism_one (hp : Measurable p) {t : ℝ}
    (ht : t ∈ Icc B.lo B.hi) :
    (envelopeMechanism S B p hp).truthfulUtility 1 t =
      (∫ u in B.lo..t, buyerTradeProb S B p u) +
        ((∫ v, sellerEnvelope S B p v ∂S.law) + ∫ v, buyerEnvelope S B p v ∂B.law) := by
  have hpay := interim_envelopeTransfer_one S B hp t
  rw [(envelopeMechanism S B p hp).truthfulUtility_eq_of_interim_payment 1 ht hpay]
  simp only [alloc_envelopeMechanism, interimSlope_one]

/-- **The envelope mechanism is incentive compatible** when the seller's interim probability of
trade is nonincreasing and the buyer's is nondecreasing.

Proof sketch. `Mechanism.isBIC_of_truthfulUtility_eq` with base points `c = ![S.hi, B.lo]` and
constants `d = ![0, E[sellerEnvelope] + E[buyerEnvelope]]`; go through the two agents with
`Fin.forall_fin_two`.  Monotone slopes: `interimSlope_zero` with `hS.neg` and `interimSlope_one`
with `hB`.  The utility formulas are `Mechanism.truthfulUtility_eq_of_interim_payment` with
`interim_envelopeTransfer_zero` and `interim_envelopeTransfer_one`. -/
theorem isBIC_envelopeMechanism (hp : Measurable p)
    (hS : AntitoneOn (sellerTradeProb S B p) (Icc S.lo S.hi))
    (hB : MonotoneOn (buyerTradeProb S B p) (Icc B.lo B.hi)) :
    (envelopeMechanism S B p hp).IsBIC := by
  refine (envelopeMechanism S B p hp).isBIC_of_truthfulUtility_eq (fun i => ?_) ![S.hi, B.lo]
    ![0, (∫ v, sellerEnvelope S B p v ∂S.law) + ∫ v, buyerEnvelope S B p v ∂B.law]
    (fun i => ?_) (fun i t ht => ?_)
  · fin_cases i
    · have h : (env S B).interimSlope p 0 = -sellerTradeProb S B p :=
        funext (interimSlope_zero S B p)
      show MonotoneOn ((env S B).interimSlope p 0) (Icc S.lo S.hi)
      rw [h]
      exact hS.neg
    · have h : (env S B).interimSlope p 1 = buyerTradeProb S B p :=
        funext (interimSlope_one S B p)
      show MonotoneOn ((env S B).interimSlope p 1) (Icc B.lo B.hi)
      rw [h]
      exact hB
  · fin_cases i
    · exact S.hi_mem_Icc
    · exact B.lo_mem_Icc
  · fin_cases i
    · have hpay : interim (env S B).μ ((envelopeMechanism S B p hp).payment 0) 0 t =
          (env S B).envelopePayment (envelopeMechanism S B p hp).alloc 0 S.hi t - 0 := by
        rw [sub_zero]
        exact interim_envelopeTransfer_zero S B hp t
      exact (envelopeMechanism S B p hp).truthfulUtility_eq_of_interim_payment 0 ht hpay
    · exact (envelopeMechanism S B p hp).truthfulUtility_eq_of_interim_payment 1 ht
        (interim_envelopeTransfer_one S B hp t)

end BilateralTrade

end Auctions
