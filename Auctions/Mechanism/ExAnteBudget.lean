/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Basic

/-!
# From an expected budget surplus to ex post budget balance, for two agents

Let `M` be a mechanism for an environment with two agents.  If `M` is Bayesian incentive
compatible and interim individually rational and its expected payments sum to a nonnegative
number, there is a mechanism with the same allocation rule that is Bayesian incentive
compatible, interim individually rational and ex post budget balanced.

The new payments are `P₀(θ₀) - P₁(θ₁) - E[p₀]` for agent `0` and the negative for agent `1`,
where `P_i` is agent `i`'s interim expected payment.  The interim payments of agent `0` fall by
the expected surplus and those of agent `1` are unchanged.

## Main definitions

* `Mechanism.interimPayment`, `Mechanism.balancedPayment`, `Mechanism.exAnteBalanced`.

## Main statements

* `Mechanism.interimUtility_exAnteBalanced`.
* `Mechanism.exists_isBIC_isIR_isBudgetBalanced_of_sum_expectedPayment_nonneg`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Mechanism

variable {A : Type*} [MeasurableSpace A] {E : Environment (Fin 2) A} (M : Mechanism E)

/-- The interim expected payment of agent `i` at the report `s`. -/
noncomputable def interimPayment (i : Fin 2) (s : ℝ) : ℝ :=
  interim E.μ (M.payment i) i s

theorem measurable_interimPayment (i : Fin 2) : Measurable (M.interimPayment i) :=
  measurable_interim E.μ (M.measurable_payment i) i

/-- The interim expected payment at the realized own type is integrable for the prior.

Proof sketch.  `integrable_interim E.μ (M.integrable_payment i) i` is integrability of
`interim E.μ (M.payment i) i` for `E.μ i`; compose with the coordinate map, which preserves
measure: `(measurePreserving_eval E.μ i).integrable_comp_of_integrable`. -/
theorem integrable_interimPayment_eval (i : Fin 2) :
    Integrable (fun θ : Fin 2 → ℝ => M.interimPayment i (θ i)) E.prior :=
  (measurePreserving_eval E.μ i).integrable_comp_of_integrable
    (integrable_interim E.μ (M.integrable_payment i) i)

/-- The expectation of the interim expected payment at the realized own type is the expected
payment.

Proof sketch.  `E.integral_eval_prior i (M.measurable_interimPayment i)` turns the left side
into `∫ s, interim E.μ (M.payment i) i s ∂E.μ i`, which is `∫ θ, M.payment i θ ∂Measure.pi E.μ`
by `integral_interim E.μ (M.integrable_payment i) i`; `Mechanism.expectedPayment` and
`Environment.prior` unfold by `rfl`. -/
theorem integral_interimPayment_eval (i : Fin 2) :
    ∫ θ, M.interimPayment i (θ i) ∂E.prior = M.expectedPayment i := by
  rw [E.integral_eval_prior i (M.measurable_interimPayment i)]
  exact integral_interim E.μ (M.integrable_payment i) i

/-- The balanced payments: agent `0` pays `P₀(θ 0) - P₁(θ 1) - E[p₀]` and agent `1` the
negative, where `P_i` is the interim expected payment of agent `i`. -/
noncomputable def balancedPayment (i : Fin 2) (θ : Fin 2 → ℝ) : ℝ :=
  (if i = 0 then 1 else -1) *
    (M.interimPayment 0 (θ 0) - M.interimPayment 1 (θ 1) - M.expectedPayment 0)

theorem measurable_balancedPayment (i : Fin 2) : Measurable (M.balancedPayment i) :=
  measurable_const.mul
    ((((M.measurable_interimPayment 0).comp (measurable_pi_apply 0)).sub
      ((M.measurable_interimPayment 1).comp (measurable_pi_apply 1))).sub measurable_const)

theorem integrable_balancedPayment (i : Fin 2) : Integrable (M.balancedPayment i) E.prior :=
  (((M.integrable_interimPayment_eval 0).sub (M.integrable_interimPayment_eval 1)).sub
    (integrable_const _)).const_mul _

/-- The balanced payment of an agent is integrable with the agent's own report frozen at any
real number.

Proof sketch.  `fin_cases i`.  For `i = 0`, `update θ 0 s 0 = s` and `update θ 0 s 1 = θ 1`
(`Function.update_self`, `Function.update_of_ne`), so the function is a constant multiple of
`M.interimPayment 0 s - M.interimPayment 1 (θ 1) - M.expectedPayment 0`: use
`integrable_const`, `M.integrable_interimPayment_eval 1`, `Integrable.sub`,
`Integrable.const_mul`.  Symmetric for `i = 1`. -/
theorem integrable_balancedPayment_update (i : Fin 2) (s : ℝ) :
    Integrable (fun θ => M.balancedPayment i (update θ i s)) E.prior := by
  fin_cases i
  · have h : (fun θ => M.balancedPayment 0 (update θ 0 s)) = fun θ : Fin 2 → ℝ =>
        1 * (M.interimPayment 0 s - M.interimPayment 1 (θ 1) - M.expectedPayment 0) := by
      funext θ
      simp [balancedPayment]
    simp only [Fin.zero_eta, Fin.isValue]
    rw [h]
    exact (((integrable_const _).sub (M.integrable_interimPayment_eval 1)).sub
      (integrable_const _)).const_mul _
  · have h : (fun θ => M.balancedPayment 1 (update θ 1 s)) = fun θ : Fin 2 → ℝ =>
        -1 * (M.interimPayment 0 (θ 0) - M.interimPayment 1 s - M.expectedPayment 0) := by
      funext θ
      simp [balancedPayment]
    simp only [Fin.mk_one, Fin.isValue]
    rw [h]
    exact (((M.integrable_interimPayment_eval 0).sub (integrable_const _)).sub
      (integrable_const _)).const_mul _

/-- The mechanism with the allocation rule of `M` and the balanced payments. -/
noncomputable def exAnteBalanced : Mechanism E where
  alloc := M.alloc
  payment := M.balancedPayment
  measurable_alloc := M.measurable_alloc
  measurable_payment := M.measurable_balancedPayment
  integrable_payment := M.integrable_balancedPayment
  integrable_payment_update i s _ := M.integrable_balancedPayment_update i s

@[simp] theorem alloc_exAnteBalanced : M.exAnteBalanced.alloc = M.alloc :=
  rfl

/-- The interim balanced payment of agent `0` is the interim payment minus the expected sum of
the payments.

Proof sketch.  `interim_def`; the integrand at `θ` is
`1 * (M.interimPayment 0 s - M.interimPayment 1 (θ 1) - M.expectedPayment 0)` (`if_pos rfl`,
`Function.update_self`, `Function.update_of_ne`).  Split with `integral_sub`, `integral_const`
(`probReal_univ`), and `M.integral_interimPayment_eval 1`; the result is
`P₀ s - E[p₁] - E[p₀]`; `Fin.sum_univ_two` and `ring`. -/
theorem interim_balancedPayment_zero (s : ℝ) :
    interim E.μ (M.balancedPayment 0) 0 s =
      M.interimPayment 0 s - ∑ i, M.expectedPayment i := by
  have h : ∀ θ : Fin 2 → ℝ, M.balancedPayment 0 (update θ 0 s) =
      (M.interimPayment 0 s - M.expectedPayment 0) - M.interimPayment 1 (θ 1) := by
    intro θ
    simp [balancedPayment]
    ring
  change ∫ θ, M.balancedPayment 0 (update θ 0 s) ∂E.prior = _
  simp_rw [h]
  rw [integral_sub (integrable_const _) (M.integrable_interimPayment_eval 1)]
  rw [integral_const, M.integral_interimPayment_eval 1, Fin.sum_univ_two]
  simp
  ring

/-- The interim balanced payment of agent `1` is the interim payment.

Proof sketch.  As `interim_balancedPayment_zero`: the integrand is
`-1 * (M.interimPayment 0 (θ 0) - M.interimPayment 1 s - M.expectedPayment 0)`, whose integral
is `-(E[p₀] - P₁ s - E[p₀]) = P₁ s` by `M.integral_interimPayment_eval 0`. -/
theorem interim_balancedPayment_one (s : ℝ) :
    interim E.μ (M.balancedPayment 1) 1 s = M.interimPayment 1 s := by
  have h : ∀ θ : Fin 2 → ℝ, M.balancedPayment 1 (update θ 1 s) =
      (M.interimPayment 1 s + M.expectedPayment 0) - M.interimPayment 0 (θ 0) := by
    intro θ
    simp [balancedPayment]
    ring
  change ∫ θ, M.balancedPayment 1 (update θ 1 s) ∂E.prior = _
  simp_rw [h]
  rw [integral_sub (integrable_const _) (M.integrable_interimPayment_eval 0)]
  rw [integral_const, M.integral_interimPayment_eval 0]
  simp

/-- Every interim utility of agent `0` rises by the expected sum of the payments; those of
agent `1` are unchanged.

Proof sketch.  For both mechanisms `interimUtility i t s` is
`interim E.μ (fun θ => E.value i (M.alloc θ) t) i s - interim E.μ (payment i) i s`: unfold
`Mechanism.interimUtility`, `Mechanism.utility` and use `interim_sub`, with the value part
integrable as in `Mechanism.integrable_utility_update` (bounded and measurable,
`E.integrable_comp_update_of_abs_le_on_typeBox`) and the payment parts by
`M.integrable_payment_update i s hs` and `M.integrable_balancedPayment_update i s`.  Then
`fin_cases i` with `interim_balancedPayment_zero`, `interim_balancedPayment_one`
(`interimPayment` unfolds by `rfl`) and `ring`. -/
theorem interimUtility_exAnteBalanced (i : Fin 2) (t : ℝ) {s : ℝ} (hs : s ∈ E.typeSet i) :
    M.exAnteBalanced.interimUtility i t s =
      M.interimUtility i t s + (if i = 0 then ∑ j, M.expectedPayment j else 0) := by
  have hu : M.exAnteBalanced.utility i t =
      fun θ => (M.utility i t θ + M.payment i θ) - M.balancedPayment i θ := by
    funext θ
    simp only [utility, alloc_exAnteBalanced]
    change _ - M.balancedPayment i θ = _
    ring
  have hsplit : M.exAnteBalanced.interimUtility i t s =
      M.interimUtility i t s + M.interimPayment i s - interim E.μ (M.balancedPayment i) i s := by
    rw [interimUtility, hu,
      interim_sub E.μ (f := fun θ => M.utility i t θ + M.payment i θ)
        ((M.integrable_utility_update i t hs).add (M.integrable_payment_update i s hs))
        (M.integrable_balancedPayment_update i s),
      interim_add E.μ (M.integrable_utility_update i t hs) (M.integrable_payment_update i s hs)]
    rfl
  rw [hsplit]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, interim_balancedPayment_zero, ite_true]
    ring
  · simp only [Fin.mk_one, Fin.isValue, interim_balancedPayment_one, one_ne_zero, ite_false]
    ring

variable {M}

theorem exAnteBalanced_isBIC (h : M.IsBIC) : M.exAnteBalanced.IsBIC := by
  intro i t ht s hs
  have h1 := M.interimUtility_exAnteBalanced i t hs
  have h2 := M.interimUtility_exAnteBalanced i t ht
  have h3 : M.interimUtility i t s ≤ M.interimUtility i t t := h i t ht s hs
  show M.exAnteBalanced.interimUtility i t s ≤ M.exAnteBalanced.interimUtility i t t
  rw [h1, h2]
  linarith

theorem exAnteBalanced_isIR (h : M.IsIR) (he : 0 ≤ ∑ i, M.expectedPayment i) :
    M.exAnteBalanced.IsIR := by
  intro i t ht
  have h2 := M.interimUtility_exAnteBalanced i t ht
  have h3 : 0 ≤ M.interimUtility i t t := h i t ht
  show 0 ≤ M.exAnteBalanced.interimUtility i t t
  rw [h2]
  split_ifs <;> linarith

variable (M) in
theorem exAnteBalanced_isBudgetBalanced : M.exAnteBalanced.IsBudgetBalanced := by
  intro θ _
  show ∑ i, M.balancedPayment i θ = 0
  simp [Fin.sum_univ_two, balancedPayment]

/-- **Headline.**  For two agents, a Bayesian incentive compatible and interim individually
rational mechanism whose expected payments sum to a nonnegative number can be replaced by a
Bayesian incentive compatible, interim individually rational, ex post budget balanced mechanism
with the same allocation rule. -/
theorem exists_isBIC_isIR_isBudgetBalanced_of_sum_expectedPayment_nonneg (hBIC : M.IsBIC)
    (hIR : M.IsIR) (he : 0 ≤ ∑ i, M.expectedPayment i) :
    ∃ M' : Mechanism E, M'.alloc = M.alloc ∧ M'.IsBIC ∧ M'.IsIR ∧ M'.IsBudgetBalanced :=
  ⟨M.exAnteBalanced, rfl, exAnteBalanced_isBIC hBIC, exAnteBalanced_isIR hIR he,
    M.exAnteBalanced_isBudgetBalanced⟩

/-- Sanity check: the balanced payments of the two agents are opposite at every profile. -/
example (θ : Fin 2 → ℝ) : M.balancedPayment 1 θ = -M.balancedPayment 0 θ := by
  simp [balancedPayment]

end Mechanism

end Auctions
