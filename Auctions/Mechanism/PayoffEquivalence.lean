/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.SubgradientSandwich
import Auctions.Mechanism.Basic
import Auctions.Mechanism.InterimWelfare

/-!
# Payoff equivalence for efficient Bayesian incentive compatible mechanisms

In a Bayesian incentive compatible mechanism the interim slope of the allocation rule is a
subgradient selection of the truthful interim utility
(`Mechanism.IsBIC.truthfulUtility_add_le`).  For an efficient allocation rule it is also a
subgradient selection of interim welfare
(`Environment.IsEfficient.interimWelfare_add_interimSlope_mul_le`).  The subgradient sandwich
`Auctions.exists_eq_add_of_subgradient` then gives *payoff equivalence*: in every efficient
Bayesian incentive compatible mechanism, each agent's truthful interim utility is interim
welfare plus a constant, at every type of the interval
(`Mechanism.exists_truthfulUtility_eq_interimWelfare_add`).

Consequences proved here:

* `Mechanism.expectedPayment_eq_of_truthfulUtility_eq`: the expected payment in terms of the
  constant.
* `Mechanism.expectedPayment_le`: interim individual rationality bounds each expected payment.
* `Mechanism.sum_expectedPayment_le_vcgSurplus`: total expected payments are at most the VCG
  surplus.
* `Mechanism.vcgSurplus_nonneg`: an efficient, Bayesian incentive compatible, interim
  individually rational and budget balanced mechanism forces a nonnegative VCG surplus.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Mechanism

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A] {E : Environment ι A}
  {M M' : Mechanism E}

/-- **Incentive compatibility gives the subgradient inequality for truthful utility.**

Proof sketch. By `h i t ht s hs`, `M.interimUtility i t s ≤ M.truthfulUtility i t`, and by
`interimUtility_eq_add` (true type `t` versus `s`, report `s`),
`M.interimUtility i t s = M.truthfulUtility i s + E.interimSlope M.alloc i s * (t - s)`. -/
theorem IsBIC.truthfulUtility_add_le (h : M.IsBIC) {i : ι} {s t : ℝ} (hs : s ∈ E.typeSet i)
    (ht : t ∈ E.typeSet i) :
    M.truthfulUtility i s + E.interimSlope M.alloc i s * (t - s) ≤ M.truthfulUtility i t := by
  have h1 := h i t ht s hs
  have h2 := M.interimUtility_eq_add i t s hs
  unfold truthfulUtility at h1 ⊢
  linarith

/-- **Payoff equivalence.** In an efficient Bayesian incentive compatible mechanism, each
agent's truthful interim utility equals interim welfare plus a constant, at every type of the
interval. -/
theorem exists_truthfulUtility_eq_interimWelfare_add (hEff : M.IsEfficient) (hBIC : M.IsBIC)
    (i : ι) : ∃ C : ℝ, ∀ t ∈ E.typeSet i, M.truthfulUtility i t = E.interimWelfare i t + C :=
  exists_eq_add_of_subgradient (E.ordConnected_typeSet i)
    (fun _ hs _ ht => hBIC.truthfulUtility_add_le hs ht)
    (fun _ hs t _ => hEff.interimWelfare_add_interimSlope_mul_le M.measurable_alloc hs t)

/-- **Revenue equivalence.** Two Bayesian incentive compatible mechanisms whose allocation
rules have the same interim slope for agent `i` give agent `i` the same truthful interim
utility up to a constant.

Proof sketch. `exists_eq_add_of_subgradient` with `IsBIC.truthfulUtility_add_le` for both
mechanisms, rewriting the slope of `M` with `hQ`. -/
theorem IsBIC.exists_truthfulUtility_eq_add (hM : M.IsBIC) (hM' : M'.IsBIC) {i : ι}
    (hQ : ∀ s ∈ E.typeSet i, E.interimSlope M.alloc i s = E.interimSlope M'.alloc i s) :
    ∃ C : ℝ, ∀ t ∈ E.typeSet i, M.truthfulUtility i t = M'.truthfulUtility i t + C := by
  have hI := E.ordConnected_typeSet i
  obtain ⟨C, hC⟩ := exists_eq_add_of_subgradient hI
    (fun _ hs _ ht => hM.truthfulUtility_add_le hs ht)
    (fun s hs _ ht => (hQ s hs) ▸ hM'.truthfulUtility_add_le hs ht)
  exact ⟨C, hC⟩

/-- If truthful interim utility is interim welfare plus `C`, the expected payment is the
expected value minus expected maximal welfare minus `C`.

Proof sketch. By `integral_truthfulUtility`,
`M.expectedPayment i = ∫ θ, E.value i (M.alloc θ) (θ i) ∂E.prior
  - ∫ t, M.truthfulUtility i t ∂E.μ i`.
By `hC` and `Environment.ae_mem_typeSet` (`MeasureTheory.integral_congr_ae`), the last integral
is `∫ t, (E.interimWelfare i t + C) ∂E.μ i`, which is `E.expectedMaxWelfare + C` by
`MeasureTheory.integral_add`, `integrable_interim` (with `Environment.integrable_maxWelfare`),
`Environment.integral_interimWelfare` and `MeasureTheory.integral_const`. -/
theorem expectedPayment_eq_of_truthfulUtility_eq {i : ι} {C : ℝ}
    (hC : ∀ t ∈ E.typeSet i, M.truthfulUtility i t = E.interimWelfare i t + C) :
    M.expectedPayment i =
      ∫ θ, E.value i (M.alloc θ) (θ i) ∂E.prior - E.expectedMaxWelfare - C := by
  have hU : ∫ t, M.truthfulUtility i t ∂E.μ i = E.expectedMaxWelfare + C := by
    rw [integral_congr_ae ((E.ae_mem_typeSet i).mono fun t ht => hC t ht),
      integral_add (f := E.interimWelfare i)
        (integrable_interim E.μ E.integrable_maxWelfare i) (integrable_const C),
      E.integral_interimWelfare i, integral_const]
    simp
  have h := M.integral_truthfulUtility i
  linarith

/-- Under interim individual rationality the constant of payoff equivalence is at least minus
the least interim welfare.

Proof sketch. Rewrite as `-C ≤ E.minInterimWelfare i` and apply
`Environment.le_minInterimWelfare`: for `t` in the interval, `h i t ht` and `hC t ht` give
`0 ≤ E.interimWelfare i t + C`. -/
theorem IsIR.neg_minInterimWelfare_le (h : M.IsIR) {i : ι} {C : ℝ}
    (hC : ∀ t ∈ E.typeSet i, M.truthfulUtility i t = E.interimWelfare i t + C) :
    -E.minInterimWelfare i ≤ C := by
  have : -C ≤ E.minInterimWelfare i :=
    E.le_minInterimWelfare fun t ht => by linarith [h i t ht, hC t ht]
  linarith

/-- Conversely, if truthful interim utility is interim welfare plus a constant that is at least
minus the least interim welfare, the mechanism is interim individually rational.

Proof sketch. For `t` in the interval, `hC i t ht`, `Environment.minInterimWelfare_le ht` and
`h i`; `linarith`. -/
theorem isIR_of_truthfulUtility_eq {C : ι → ℝ}
    (hC : ∀ i, ∀ t ∈ E.typeSet i, M.truthfulUtility i t = E.interimWelfare i t + C i)
    (h : ∀ i, -E.minInterimWelfare i ≤ C i) : M.IsIR := by
  intro i t ht
  linarith [hC i t ht, E.minInterimWelfare_le (i := i) ht, h i]

/-- In an efficient, Bayesian incentive compatible and interim individually rational mechanism
each agent's expected payment is at most the agent's expected value, minus expected maximal
welfare, plus the agent's least interim welfare.

Proof sketch. Obtain `C` from `exists_truthfulUtility_eq_interimWelfare_add`; combine
`expectedPayment_eq_of_truthfulUtility_eq` with `IsIR.neg_minInterimWelfare_le`. -/
theorem expectedPayment_le (hEff : M.IsEfficient) (hBIC : M.IsBIC) (hIR : M.IsIR) (i : ι) :
    M.expectedPayment i ≤
      ∫ θ, E.value i (M.alloc θ) (θ i) ∂E.prior - E.expectedMaxWelfare
        + E.minInterimWelfare i := by
  obtain ⟨C, hC⟩ := exists_truthfulUtility_eq_interimWelfare_add hEff hBIC i
  rw [expectedPayment_eq_of_truthfulUtility_eq hC]
  linarith [hIR.neg_minInterimWelfare_le hC]

/-- In an efficient, Bayesian incentive compatible and interim individually rational mechanism
total expected payments are at most the VCG surplus.

Proof sketch. Sum `expectedPayment_le` over `i` (`Finset.sum_le_sum`).  The expected values add
up to `E.expectedMaxWelfare` by `Environment.sum_integral_value_of_isEfficient`; the rest is
`Finset.sum_add_distrib`, `Finset.sum_sub_distrib`, `Finset.sum_const`, `Finset.card_univ`,
`nsmul_eq_mul`, unfolding `Environment.vcgSurplus`, and `ring`. -/
theorem sum_expectedPayment_le_vcgSurplus (hEff : M.IsEfficient) (hBIC : M.IsBIC)
    (hIR : M.IsIR) : ∑ i, M.expectedPayment i ≤ E.vcgSurplus := by
  calc ∑ i, M.expectedPayment i
      ≤ ∑ i, (∫ θ, E.value i (M.alloc θ) (θ i) ∂E.prior - E.expectedMaxWelfare
          + E.minInterimWelfare i) :=
        Finset.sum_le_sum fun i _ => expectedPayment_le hEff hBIC hIR i
    _ = E.vcgSurplus := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          E.sum_integral_value_of_isEfficient M.measurable_alloc hEff, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Environment.vcgSurplus]
        ring

/-- **Necessity of a VCG surplus.** If some efficient, Bayesian incentive compatible, interim
individually rational mechanism balances the budget, the VCG surplus is nonnegative. -/
theorem vcgSurplus_nonneg (hEff : M.IsEfficient) (hBIC : M.IsBIC) (hIR : M.IsIR)
    (hBB : M.IsBudgetBalanced) : 0 ≤ E.vcgSurplus := by
  rw [← hBB.sum_expectedPayment]
  exact sum_expectedPayment_le_vcgSurplus hEff hBIC hIR

end Mechanism

end Auctions
