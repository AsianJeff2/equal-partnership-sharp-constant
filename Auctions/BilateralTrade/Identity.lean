/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.WorstOff

/-!
# The virtual surplus identity

For every incentive compatible bilateral trade mechanism `M` with trade rule `p = M.alloc`,

`U₀(S.hi) + U₁(B.lo) + E[payment 0] + E[payment 1] = virtualSurplus S B p`,

where `U₀(S.hi)` is the interim utility of the highest-cost seller and `U₁(B.lo)` that of the
lowest-value buyer (`BilateralTrade.virtualSurplus_eq`).  Under budget balance the payments
cancel; this is the identity in Theorem 1 of Myerson and Satterthwaite (1983).

The proof uses the envelope formula at every type (`Mechanism.IsBIC.integral_truthfulUtility_eq_hi`,
`…_eq_lo`), the tower property and the conversion of an integral against the distribution
function into an expectation against the hazard term; no integration by parts.

## Main statements

* `integral_truthfulUtility_zero`, `integral_truthfulUtility_one`: an agent's ex ante expected
  utility is the utility of the worst-off type plus the expected information rent.
* `virtualSurplus_eq`: the identity.
* `virtualSurplus_eq_of_isBudgetBalanced`, `gains_eq_of_isBudgetBalanced`,
  `virtualSurplus_nonneg`: its consequences under budget balance.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution) {M : Mechanism (env S B)} {p : (Fin 2 → ℝ) → unitInterval}

/-- The seller's expected information rent as an integral of the interim probability of trade
against the distribution function.

Proof sketch. Tower property `integral_interim` for agent `0` and
`f θ = S.lowerHazard (θ 0) * p θ` (integrable by `integrable_lowerHazard_mul`).  For each `s`,
`interim μ f 0 s = S.lowerHazard s * sellerTradeProb S B p s`: `interim_congr` replaces `θ 0` by
`s` (`Function.update_self`), then `interim_const_mul`.  Finally
`(S.integral_mul_cdf (sellerTradeProb S B p)).symm` after `mul_comm`. -/
theorem integral_lowerHazard_mul (hp : Measurable p) :
    ∫ θ, S.lowerHazard (θ 0) * (p θ : ℝ) ∂(env S B).prior =
      ∫ s in S.lo..S.hi, sellerTradeProb S B p s * S.cdf s := by
  have hint := integral_interim (env S B).μ (integrable_lowerHazard_mul S B hp) 0
  have key : ∀ s, interim (env S B).μ (fun θ => S.lowerHazard (θ 0) * (p θ : ℝ)) 0 s =
      sellerTradeProb S B p s * S.lowerHazard s := by
    intro s
    rw [interim_congr (env S B).μ (g := fun θ => S.lowerHazard s * (p θ : ℝ))
      (fun θ => by simp only [update_self]), interim_const_mul, sellerTradeProb, mul_comm]
  rw [S.integral_mul_cdf]
  exact hint.symm.trans (integral_congr_ae (Filter.Eventually.of_forall key))

/-- The buyer's expected information rent as an integral of the interim probability of trade
against the survival function.

Proof sketch. As `integral_lowerHazard_mul`, for agent `1`, with
`B.integral_mul_one_sub_cdf`. -/
theorem integral_upperHazard_mul (hp : Measurable p) :
    ∫ θ, B.upperHazard (θ 1) * (p θ : ℝ) ∂(env S B).prior =
      ∫ s in B.lo..B.hi, buyerTradeProb S B p s * (1 - B.cdf s) := by
  have hint := integral_interim (env S B).μ (integrable_upperHazard_mul S B hp) 1
  have key : ∀ s, interim (env S B).μ (fun θ => B.upperHazard (θ 1) * (p θ : ℝ)) 1 s =
      buyerTradeProb S B p s * B.upperHazard s := by
    intro s
    rw [interim_congr (env S B).μ (g := fun θ => B.upperHazard s * (p θ : ℝ))
      (fun θ => by simp only [update_self]), interim_const_mul, buyerTradeProb, mul_comm]
  rw [B.integral_mul_one_sub_cdf]
  exact hint.symm.trans (integral_congr_ae (Filter.Eventually.of_forall key))

/-- The seller's ex ante expected utility is the utility of the highest-cost seller plus the
seller's expected information rent.

Proof sketch. `h.integral_truthfulUtility_eq_hi 0` gives
`U₀ S.hi - ∫ s in S.lo..S.hi, interimSlope M.alloc 0 s * S.law.real (Iio s)`.  Rewrite the
integrand with `interimSlope_zero` and `S.law_real_Iio` (`intervalIntegral.integral_congr`),
pull the sign out (`neg_mul`, `intervalIntegral.integral_neg`, `sub_neg_eq_add`), and use
`integral_lowerHazard_mul S B M.measurable_alloc`. -/
theorem integral_truthfulUtility_zero (h : M.IsBIC) :
    ∫ t, M.truthfulUtility 0 t ∂S.law =
      M.truthfulUtility 0 S.hi + ∫ θ, S.lowerHazard (θ 0) * (M.alloc θ : ℝ) ∂(env S B).prior := by
  have h0 := h.integral_truthfulUtility_eq_hi 0
  have hcongr : ∫ s in (env S B).lo 0..(env S B).hi 0,
      (env S B).interimSlope M.alloc 0 s * ((env S B).μ 0).real (Iio s) =
      -∫ s in S.lo..S.hi, sellerTradeProb S B M.alloc s * S.cdf s := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [interimSlope_zero, env_μ_zero, S.law_real_Iio, neg_mul]
  refine h0.trans ?_
  rw [hcongr, sub_neg_eq_add, integral_lowerHazard_mul S B M.measurable_alloc]
  rfl

/-- The buyer's ex ante expected utility is the utility of the lowest-value buyer plus the
buyer's expected information rent.

Proof sketch. `h.integral_truthfulUtility_eq_lo 1`, `interimSlope_one`, `B.law_real_Ici` and
`integral_upperHazard_mul`. -/
theorem integral_truthfulUtility_one (h : M.IsBIC) :
    ∫ t, M.truthfulUtility 1 t ∂B.law =
      M.truthfulUtility 1 B.lo + ∫ θ, B.upperHazard (θ 1) * (M.alloc θ : ℝ) ∂(env S B).prior := by
  have h1 := h.integral_truthfulUtility_eq_lo 1
  have hcongr : ∫ s in (env S B).lo 1..(env S B).hi 1,
      (env S B).interimSlope M.alloc 1 s * ((env S B).μ 1).real (Ici s) =
      ∫ s in B.lo..B.hi, buyerTradeProb S B M.alloc s * (1 - B.cdf s) := by
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [interimSlope_one, env_μ_one, B.law_real_Ici]
  refine h1.trans ?_
  rw [hcongr, integral_upperHazard_mul S B M.measurable_alloc]
  rfl

variable (M) in
/-- The two agents' ex ante expected utilities add up to the expected gains from trade minus
the expected payments.  No incentive assumption.

Proof sketch. `Mechanism.integral_truthfulUtility` for `i = 0` and `i = 1` (the laws are
`(env S B).μ 0 = S.law`, `(env S B).μ 1 = B.law` by `rfl`).  The two value integrals add up to
`gains`: `integral_add` with `M.integrable_value_self`, then `value_zero`, `value_one` and
`ring_nf` under `integral_congr_ae`/`funext`. -/
theorem integral_truthfulUtility_add :
    (∫ t, M.truthfulUtility 0 t ∂S.law) + ∫ t, M.truthfulUtility 1 t ∂B.law =
      gains S B M.alloc - M.expectedPayment 0 - M.expectedPayment 1 := by
  have h0 := M.integral_truthfulUtility 0
  have h1 := M.integral_truthfulUtility 1
  simp only [env_μ_zero, env_μ_one] at h0 h1
  have hsum : ∫ θ, (env S B).value 0 (M.alloc θ) (θ 0) ∂(env S B).prior +
      ∫ θ, (env S B).value 1 (M.alloc θ) (θ 1) ∂(env S B).prior = gains S B M.alloc := by
    rw [← integral_add (M.integrable_value_self 0) (M.integrable_value_self 1), gains]
    congr 1
    funext θ
    simp only [value_zero, value_one]
    ring
  rw [h0, h1, ← hsum]
  ring

/-- **Headline** (the virtual surplus identity; Myerson and Satterthwaite 1983, Theorem 1).
For every incentive compatible mechanism, the utility of the highest-cost seller plus the
utility of the lowest-value buyer plus the expected payments is the virtual surplus of the trade
rule.

Proof sketch. `integral_truthfulUtility_zero`, `integral_truthfulUtility_one`,
`integral_truthfulUtility_add` and `virtualSurplus_eq_gains_sub S B M.measurable_alloc`;
`linarith`. -/
theorem virtualSurplus_eq (h : M.IsBIC) :
    M.truthfulUtility 0 S.hi + M.truthfulUtility 1 B.lo + M.expectedPayment 0 +
      M.expectedPayment 1 = virtualSurplus S B M.alloc := by
  have h0 := integral_truthfulUtility_zero S B h
  have h1 := integral_truthfulUtility_one S B h
  have hadd := integral_truthfulUtility_add S B M
  have hvs := virtualSurplus_eq_gains_sub S B M.measurable_alloc
  linarith

/-- Under budget balance, the virtual surplus is the sum of the utilities of the two worst-off
types.

Proof sketch. `virtualSurplus_eq` and `hBB.sum_expectedPayment` (`Fin.sum_univ_two`);
`linarith`. -/
theorem virtualSurplus_eq_of_isBudgetBalanced (h : M.IsBIC) (hBB : M.IsBudgetBalanced) :
    virtualSurplus S B M.alloc = M.truthfulUtility 0 S.hi + M.truthfulUtility 1 B.lo := by
  have h0 := virtualSurplus_eq S B h
  have hsum := hBB.sum_expectedPayment
  rw [Fin.sum_univ_two] at hsum
  linarith

/-- Under budget balance, the expected gains from trade are the sum of the two agents' ex ante
expected utilities.

Proof sketch. `integral_truthfulUtility_add` and `hBB.sum_expectedPayment`
(`Fin.sum_univ_two`); `linarith`. -/
theorem gains_eq_of_isBudgetBalanced (hBB : M.IsBudgetBalanced) :
    gains S B M.alloc =
      (∫ t, M.truthfulUtility 0 t ∂S.law) + ∫ t, M.truthfulUtility 1 t ∂B.law := by
  have hadd := integral_truthfulUtility_add S B M
  have hsum := hBB.sum_expectedPayment
  rw [Fin.sum_univ_two] at hsum
  linarith

/-- The trade rule of an incentive compatible, individually rational, budget balanced mechanism
has nonnegative virtual surplus.

Proof sketch. `virtualSurplus_eq_of_isBudgetBalanced` and `(isIR_iff S B h).mp hIR`. -/
theorem virtualSurplus_nonneg (h : M.IsBIC) (hIR : M.IsIR) (hBB : M.IsBudgetBalanced) :
    0 ≤ virtualSurplus S B M.alloc := by
  rw [virtualSurplus_eq_of_isBudgetBalanced S B h hBB]
  exact add_nonneg ((isIR_iff S B h).mp hIR).1 ((isIR_iff S B h).mp hIR).2

end BilateralTrade

end Auctions
