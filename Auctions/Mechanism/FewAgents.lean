/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Finite

/-!
# Proposition 5.6 for any number of agents

`Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff` and its variants assume at
least two agents, because the expected-externality construction divides by the number of other
agents.  The equivalence itself holds for every finite set of agents.  With at most one agent
the VCG surplus is the least interim welfare of that agent (or the expected maximal welfare,
which is `0`, when there is no agent), and the mechanism that chooses an efficient alternative
and charges nothing is incentive compatible, budget balanced, and individually rational as
soon as the VCG surplus is nonnegative.

## Main definitions

* `Environment.zeroPaymentMechanism`: the mechanism with a given allocation rule and no
  payments.

## Main statements

* `Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_of_vcgSurplus_nonneg`:
  sufficiency for any number of agents.
* `Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_sum_expectedPayment_nonneg`,
  `Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus_nonneg`,
  `Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus_nonneg_of_finite`:
  the three forms of Proposition 5.6 without the hypothesis of at least two agents.

The statements with `[Nontrivial ι]` in `Auctions.Mechanism.KrishnaPerry` and
`Auctions.Mechanism.Finite` are unchanged; they are the instances of the statements here.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Environment

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A] (E : Environment ι A)
  {k : (ι → ℝ) → A} (hk : Measurable k)

/-- The mechanism that chooses `k θ` and charges nobody anything. -/
noncomputable def zeroPaymentMechanism (k : (ι → ℝ) → A) (hk : Measurable k) : Mechanism E :=
  Mechanism.ofBounded k (fun _ _ => 0) hk (fun _ => measurable_const)
    fun _ => ⟨0, fun _ _ => by simp⟩

@[simp]
theorem alloc_zeroPaymentMechanism : (E.zeroPaymentMechanism k hk).alloc = k :=
  rfl

@[simp]
theorem payment_zeroPaymentMechanism (i : ι) (θ : ι → ℝ) :
    (E.zeroPaymentMechanism k hk).payment i θ = 0 :=
  rfl

theorem zeroPaymentMechanism_isEfficient (hkeff : E.IsEfficient k) :
    (E.zeroPaymentMechanism k hk).IsEfficient :=
  hkeff

theorem zeroPaymentMechanism_isBudgetBalanced :
    (E.zeroPaymentMechanism k hk).IsBudgetBalanced := by
  intro θ _
  simp

omit [DecidableEq ι] in
/-- With at most one agent, welfare is that agent's value.

Proof sketch. `ι` has the unique element `i` (`Unique.mk' ι` after `⟨i⟩ : Nonempty ι`, or
`uniqueOfSubsingleton i`); `Fintype.sum_unique` reduces the sum to the term at `default`, and
`Subsingleton.elim default i` identifies it. -/
theorem welfare_eq_value_of_subsingleton [Subsingleton ι] (i : ι) (x : A) (θ : ι → ℝ) :
    E.welfare x θ = E.value i x (θ i) := by
  have : Unique ι := uniqueOfSubsingleton i
  rw [welfare, Fintype.sum_unique, Subsingleton.elim default i]

omit [Fintype ι] in
variable {E} in
/-- With at most one agent, replacing that agent's type by a type of the interval gives a
profile of the type box, whatever the profile was.

Proof sketch. `mem_typeBox`; for every `j`, `Subsingleton.elim j i` and `update_self`. -/
theorem update_mem_typeBox_of_subsingleton [Subsingleton ι] {i : ι} {t : ℝ}
    (ht : t ∈ E.typeSet i) (θ : ι → ℝ) : update θ i t ∈ E.typeBox := by
  rw [mem_typeBox]
  intro j
  rw [Subsingleton.elim j i, update_self]
  exact ht

/-- With exactly one possible agent `i`, the VCG surplus is the least interim welfare of `i`.

Proof sketch. Unfold `vcgSurplus`; with `Unique ι` use `Fintype.sum_unique` and
`Fintype.card_unique`, so the factor `card ι - 1` is `0`; identify `default` with `i`. -/
theorem vcgSurplus_eq_minInterimWelfare_of_subsingleton [Subsingleton ι] (i : ι) :
    E.vcgSurplus = E.minInterimWelfare i := by
  have : Unique ι := uniqueOfSubsingleton i
  rw [vcgSurplus, Fintype.sum_unique, Fintype.card_unique, Subsingleton.elim default i]
  simp

/-- With at most one agent and an efficient rule, the agent's value from reporting `s` at the
true type `t` is at most the value from the truth, at every profile.

Proof sketch. By `welfare_eq_value_of_subsingleton` (at the profile `update θ i t`, whose
`i`-th coordinate is `t` by `update_self`) both sides are welfare at `update θ i t`, of the
alternatives `k (update θ i s)` and `k (update θ i t)`; conclude by `hkeff` at
`update_mem_typeBox_of_subsingleton ht θ`. -/
theorem value_update_le_of_subsingleton [Subsingleton ι] (hkeff : E.IsEfficient k) {i : ι}
    {t : ℝ} (ht : t ∈ E.typeSet i) (s : ℝ) (θ : ι → ℝ) :
    E.value i (k (update θ i s)) t ≤ E.value i (k (update θ i t)) t := by
  have h := hkeff _ (update_mem_typeBox_of_subsingleton ht θ) (k (update θ i s))
  rwa [welfare_eq_value_of_subsingleton E i, welfare_eq_value_of_subsingleton E i,
    update_self] at h

/-- With at most one agent, choosing an efficient alternative and charging nothing is
Bayesian incentive compatible.

Proof sketch. Unfold `IsBIC`, `Mechanism.truthfulUtility`, `Mechanism.interimUtility_def`
(`interim_def`); both sides are integrals over the prior of `M.utility i t (update θ i ·)`,
integrable by `Mechanism.integrable_utility_update`; `integral_mono` with the pointwise bound
`value_update_le_of_subsingleton` (`Mechanism.utility`, payments `0`, `sub_zero`). -/
theorem zeroPaymentMechanism_isBIC [Subsingleton ι] (hkeff : E.IsEfficient k) :
    (E.zeroPaymentMechanism k hk).IsBIC := by
  intro i t ht s hs
  rw [Mechanism.truthfulUtility, Mechanism.interimUtility_def, Mechanism.interimUtility_def]
  refine integral_mono ?_ ?_ fun θ => ?_
  · exact (E.zeroPaymentMechanism k hk).integrable_utility_update i t hs
  · exact (E.zeroPaymentMechanism k hk).integrable_utility_update i t ht
  · simpa using value_update_le_of_subsingleton E hkeff ht s θ

/-- With at most one agent, the truthful utility in the zero-payment mechanism of an efficient
rule is the interim welfare.

Proof sketch. Both sides are integrals over the prior (`Mechanism.interimUtility_def`,
`interimWelfare`, `interim_def`).  Pointwise, `value i (k (update θ i t)) t - 0` is the welfare
of `k (update θ i t)` at `update θ i t` (`welfare_eq_value_of_subsingleton`, `update_self`),
which is `maxWelfare (update θ i t)` by `IsEfficient.welfare_eq_maxWelfare` at
`update_mem_typeBox_of_subsingleton ht θ`.  `integral_congr_ae` (or `congrArg`). -/
theorem truthfulUtility_zeroPaymentMechanism [Subsingleton ι] (hkeff : E.IsEfficient k) {i : ι}
    {t : ℝ} (ht : t ∈ E.typeSet i) :
    (E.zeroPaymentMechanism k hk).truthfulUtility i t = E.interimWelfare i t := by
  rw [Mechanism.truthfulUtility, Mechanism.interimUtility_def, interimWelfare, interim_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  have h := hkeff.welfare_eq_maxWelfare (update_mem_typeBox_of_subsingleton ht θ)
  rw [welfare_eq_value_of_subsingleton E i, update_self] at h
  simpa using h

/-- With at most one agent and a nonnegative VCG surplus, choosing an efficient alternative
and charging nothing is interim individually rational.

Proof sketch. For `t` in the interval, `truthfulUtility_zeroPaymentMechanism` and
`minInterimWelfare_le ht` give `truthfulUtility ≥ minInterimWelfare i`, which is `vcgSurplus`
by `vcgSurplus_eq_minInterimWelfare_of_subsingleton`. -/
theorem zeroPaymentMechanism_isIR [Subsingleton ι] (hkeff : E.IsEfficient k)
    (hS : 0 ≤ E.vcgSurplus) : (E.zeroPaymentMechanism k hk).IsIR := by
  intro i t ht
  rw [truthfulUtility_zeroPaymentMechanism E hk hkeff ht]
  rw [vcgSurplus_eq_minInterimWelfare_of_subsingleton E i] at hS
  exact hS.trans (minInterimWelfare_le ht)

include hk in
/-- **Sufficiency of a VCG surplus, for any number of agents.**  A measurable efficient
allocation rule and a nonnegative VCG surplus give an efficient, Bayesian incentive compatible,
interim individually rational and ex post budget balanced mechanism: the zero-payment
mechanism with at most one agent, `Environment.balancedMechanism` with at least two. -/
theorem exists_isEfficient_isBIC_isIR_isBudgetBalanced_of_vcgSurplus_nonneg
    (hkeff : E.IsEfficient k) (hS : 0 ≤ E.vcgSurplus) :
    ∃ M : Mechanism E, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced := by
  rcases subsingleton_or_nontrivial ι with h | h
  · exact ⟨E.zeroPaymentMechanism k hk, zeroPaymentMechanism_isEfficient E hk hkeff,
      zeroPaymentMechanism_isBIC E hk hkeff, zeroPaymentMechanism_isIR E hk hkeff hS,
      zeroPaymentMechanism_isBudgetBalanced E hk⟩
  · exact exists_isEfficient_isBIC_isIR_isBudgetBalanced hk hkeff hS

/-- **Headline** (Krishna, Proposition 5.6, any number of agents).  Let `k` be a measurable
efficient allocation rule.  An efficient, Bayesian incentive compatible, interim individually
rational and ex post budget balanced mechanism exists if and only if the generalized VCG
mechanism of `k` runs an expected surplus.  No lower bound on the number of agents is
assumed. -/
theorem exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_sum_expectedPayment_nonneg
    (hkeff : E.IsEfficient k) :
    (∃ M : Mechanism E, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced) ↔
      0 ≤ ∑ i, (E.generalizedVCG k hk).expectedPayment i := by
  rw [sum_expectedPayment_generalizedVCG hk hkeff]
  exact ⟨fun ⟨_, hEff, hBIC, hIR, hBB⟩ => Mechanism.vcgSurplus_nonneg hEff hBIC hIR hBB,
    exists_isEfficient_isBIC_isIR_isBudgetBalanced_of_vcgSurplus_nonneg E hk hkeff⟩

/-- **Headline** (Krishna, Proposition 5.6, any number of agents, in terms of the environment
alone).  An efficient, Bayesian incentive compatible, interim individually rational and ex post
budget balanced mechanism exists if and only if a measurable efficient allocation rule exists
and the VCG surplus is nonnegative. -/
theorem exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus_nonneg :
    (∃ M : Mechanism E, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced) ↔
      (∃ k : (ι → ℝ) → A, Measurable k ∧ E.IsEfficient k) ∧ 0 ≤ E.vcgSurplus :=
  ⟨fun ⟨M, hEff, hBIC, hIR, hBB⟩ =>
      ⟨⟨M.alloc, M.measurable_alloc, hEff⟩, Mechanism.vcgSurplus_nonneg hEff hBIC hIR hBB⟩,
    fun ⟨⟨_, hk, hkeff⟩, hS⟩ =>
      exists_isEfficient_isBIC_isIR_isBudgetBalanced_of_vcgSurplus_nonneg E hk hkeff hS⟩

/-- **Headline** (Krishna, Proposition 5.6, any number of agents, finite alternatives).  With
a finite nonempty set of alternatives, an efficient, Bayesian incentive compatible, interim
individually rational and ex post budget balanced mechanism exists if and only if the VCG
surplus is nonnegative. -/
theorem exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus_nonneg_of_finite
    [Finite A] [Nonempty A] :
    (∃ M : Mechanism E, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced) ↔
      0 ≤ E.vcgSurplus := by
  rw [E.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus_nonneg]
  exact and_iff_right E.exists_measurable_isEfficient

/-- Sanity check: with no agents the VCG surplus is the expected maximal welfare. -/
example [IsEmpty ι] : E.vcgSurplus = E.expectedMaxWelfare := by
  simp [vcgSurplus]

end Environment

end Auctions
