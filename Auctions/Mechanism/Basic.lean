/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Value

/-!
# Direct mechanisms: incentive compatibility, individual rationality, budget balance

A direct mechanism for an environment `E` (`Auctions.Mechanism E`) asks every agent for a type
and then chooses the alternative `alloc θ` and charges agent `i` the payment `payment i θ`.

## Integrability of payments

Payments are required to be measurable, integrable for the prior, and integrable for the prior
when agent `i`'s own report is frozen at any type of the interval
(`Mechanism.integrable_payment_update`).  These are exactly the conditions under which the
ex ante expected payment and the interim expected payment *at every type* are honest integrals
rather than the junk value `0` of the Bochner integral.  Payments that are bounded on the type
box satisfy both (`Mechanism.ofBounded`), so this is more general than assuming boundedness.

## Main definitions

* `Mechanism.utility`: ex post utility `value - payment` of an agent with true type `t` when
  the profile `θ` is reported.
* `Mechanism.interimUtility M i t s`: interim expected utility of agent `i` with true type `t`
  who reports `s` while the others report truthfully.
* `Mechanism.truthfulUtility M i t = M.interimUtility i t t`.
* `Mechanism.IsBIC`: Bayesian incentive compatibility, at every type and every report in the
  interval (not almost every).
* `Mechanism.IsIR`: interim individual rationality, at every type in the interval.
* `Mechanism.IsDSIC`: dominant-strategy incentive compatibility on the type box.
* `Mechanism.IsEfficient`, `Mechanism.IsBudgetBalanced` (ex post, on the type box).
* `Mechanism.expectedPayment`: ex ante expected payment of an agent.
* `Mechanism.ofBounded`, `Mechanism.addPayment`: constructors.
-/

open MeasureTheory Function Set

namespace Auctions

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A]

/-- A direct mechanism for the environment `E`: an allocation rule and a payment rule, with the
measurability and integrability needed for interim expected utilities to be well defined at
every type.  `payment i θ` is the amount agent `i` pays when the profile `θ` is reported. -/
structure Mechanism (E : Environment ι A) where
  /-- The allocation rule: the alternative chosen at each reported profile. -/
  alloc : (ι → ℝ) → A
  /-- The payment rule: `payment i θ` is what agent `i` pays at the reported profile `θ`. -/
  payment : ι → (ι → ℝ) → ℝ
  /-- The allocation rule is measurable. -/
  measurable_alloc : Measurable alloc
  /-- Each agent's payment is measurable. -/
  measurable_payment : ∀ i, Measurable (payment i)
  /-- Each agent's payment is integrable for the prior. -/
  integrable_payment : ∀ i, Integrable (payment i) E.prior
  /-- Each agent's payment is integrable for the prior when the agent's own report is frozen at
  a type of the interval. -/
  integrable_payment_update :
    ∀ i, ∀ s ∈ E.typeSet i, Integrable (fun θ => payment i (update θ i s)) E.prior

namespace Mechanism

variable {E : Environment ι A} (M : Mechanism E)

/-- Ex post utility of agent `i` with true type `t` when the profile `θ` is reported. -/
def utility (i : ι) (t : ℝ) (θ : ι → ℝ) : ℝ :=
  E.value i (M.alloc θ) t - M.payment i θ

/-- Interim expected utility of agent `i` with true type `t` who reports `s`, the other agents
reporting truthfully. -/
noncomputable def interimUtility (i : ι) (t s : ℝ) : ℝ :=
  interim E.μ (M.utility i t) i s

/-- Interim expected utility of agent `i` of type `t` under truthful reporting. -/
noncomputable def truthfulUtility (i : ι) (t : ℝ) : ℝ :=
  M.interimUtility i t t

/-- Ex ante expected payment of agent `i`. -/
noncomputable def expectedPayment (i : ι) : ℝ :=
  ∫ θ, M.payment i θ ∂E.prior

/-- The mechanism is efficient: its allocation rule maximizes welfare on the type box. -/
def IsEfficient : Prop :=
  E.IsEfficient M.alloc

/-- Bayesian incentive compatibility: for every agent, every true type `t` and every report `s`
in the type interval, truthful reporting is at least as good as reporting `s`. -/
def IsBIC : Prop :=
  ∀ i, ∀ t ∈ E.typeSet i, ∀ s ∈ E.typeSet i, M.interimUtility i t s ≤ M.truthfulUtility i t

/-- Interim individual rationality: every type of every agent expects at least the outside
option, which is worth `0`. -/
def IsIR : Prop :=
  ∀ i, ∀ t ∈ E.typeSet i, 0 ≤ M.truthfulUtility i t

/-- Dominant-strategy incentive compatibility: at every profile of the type box, no agent gains
by reporting another type of the interval. -/
def IsDSIC : Prop :=
  ∀ i, ∀ θ ∈ E.typeBox, ∀ s ∈ E.typeSet i,
    M.utility i (θ i) (update θ i s) ≤ M.utility i (θ i) θ

/-- Ex post budget balance: payments sum to zero at every profile of the type box. -/
def IsBudgetBalanced : Prop :=
  ∀ θ ∈ E.typeBox, ∑ i, M.payment i θ = 0

theorem interimUtility_def (i : ι) (t s : ℝ) :
    M.interimUtility i t s =
      ∫ θ, (E.value i (M.alloc (update θ i s)) t - M.payment i (update θ i s)) ∂E.prior :=
  rfl

/-- Truthful interim utility is the interim expectation of the ex post utility at the realized
own type. -/
theorem truthfulUtility_eq_interim (i : ι) (t : ℝ) :
    M.truthfulUtility i t = interim E.μ (fun θ => M.utility i (θ i) θ) i t := by
  refine interim_congr E.μ fun θ => ?_
  simp

/-- The ex post utility with one's own report frozen at a type of the interval is integrable.

Proof sketch. The value part is measurable and bounded by `E.bounded_q i`, `E.bounded_c i`
(`MeasureTheory.Integrable.of_bound`); the payment part is `M.integrable_payment_update`;
`MeasureTheory.Integrable.sub`. -/
theorem integrable_utility_update (i : ι) (t : ℝ) {s : ℝ} (hs : s ∈ E.typeSet i) :
    Integrable (fun θ => M.utility i t (update θ i s)) E.prior := by
  obtain ⟨Bq, hBq⟩ := E.bounded_q i
  obtain ⟨Bc, hBc⟩ := E.bounded_c i
  have hmeas : Measurable fun θ => E.value i (M.alloc θ) t :=
    (((E.measurable_q i).comp M.measurable_alloc).mul_const t).add
      ((E.measurable_c i).comp M.measurable_alloc)
  have hbd : ∀ θ ∈ E.typeBox, |E.value i (M.alloc θ) t| ≤ Bq * |t| + Bc := by
    intro θ _
    rw [Environment.value_def]
    calc |E.q i (M.alloc θ) * t + E.c i (M.alloc θ)|
        ≤ |E.q i (M.alloc θ) * t| + |E.c i (M.alloc θ)| := abs_add_le _ _
      _ ≤ Bq * |t| + Bc := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right (hBq _) (abs_nonneg t)) (hBc _)
  exact (E.integrable_comp_update_of_abs_le_on_typeBox hmeas hbd hs).sub
    (M.integrable_payment_update i s hs)

/-- The value at the realized own type along the allocation rule is integrable. -/
theorem integrable_value_self (i : ι) :
    Integrable (fun θ => E.value i (M.alloc θ) (θ i)) E.prior := by
  obtain ⟨B, hB⟩ := E.exists_abs_value_le i
  exact E.integrable_of_abs_le_on_typeBox (E.measurable_value_comp M.measurable_alloc i)
    fun θ hθ => hB _ _ (Environment.mem_typeBox.1 hθ i)

/-- The ex post utility at the realized own type is integrable.

Proof sketch. `Environment.integrable_of_abs_le_on_typeBox` with
`Environment.measurable_value_comp` and `Environment.exists_abs_value_le` for the value part,
`M.integrable_payment` for the payment part. -/
theorem integrable_utility_self (i : ι) :
    Integrable (fun θ => M.utility i (θ i) θ) E.prior :=
  (integrable_value_self M i).sub (M.integrable_payment i)

/-- Interim utility is affine in the true type, with slope the interim slope at the report.

Proof sketch. Unfold to integrals; the difference of the two integrands is
`E.q i (M.alloc (update θ i s)) * (t - t')` by `Environment.value_sub_value`.  Use
`MeasureTheory.integral_sub` (with `integrable_utility_update`) and
`MeasureTheory.integral_mul_const`. -/
theorem interimUtility_eq_add (i : ι) (t t' : ℝ) {s : ℝ} (hs : s ∈ E.typeSet i) :
    M.interimUtility i t s =
      M.interimUtility i t' s + E.interimSlope M.alloc i s * (t - t') := by
  obtain ⟨Bq, hBq⟩ := E.bounded_q i
  have hq : Integrable (fun θ => E.q i (M.alloc (update θ i s)) * (t - t')) E.prior :=
    (E.integrable_comp_update_of_abs_le_on_typeBox
      ((E.measurable_q i).comp M.measurable_alloc) (fun θ _ => hBq (M.alloc θ)) hs).mul_const _
  have h : M.utility i t = fun θ => M.utility i t' θ + E.q i (M.alloc θ) * (t - t') := by
    funext θ
    simp only [utility, Environment.value_def]
    ring
  rw [interimUtility, h, interim_add E.μ (f := M.utility i t')
    (g := fun θ => E.q i (M.alloc θ) * (t - t')) (M.integrable_utility_update i t' hs) hq,
    interim_mul_const]
  rfl

/-- Ex ante, truthful utility is expected value minus expected payment.

Proof sketch. By `truthfulUtility_eq_interim` and the tower property `integral_interim`
(with `integrable_utility_self`), the left side is `∫ θ, M.utility i (θ i) θ ∂E.prior`; split
with `MeasureTheory.integral_sub`. -/
theorem integral_truthfulUtility (i : ι) :
    ∫ t, M.truthfulUtility i t ∂E.μ i =
      ∫ θ, E.value i (M.alloc θ) (θ i) ∂E.prior - M.expectedPayment i := by
  have h : (fun t => M.truthfulUtility i t) = interim E.μ (fun θ => M.utility i (θ i) θ) i :=
    funext (M.truthfulUtility_eq_interim i)
  rw [h, integral_interim E.μ (M.integrable_utility_self i) i, expectedPayment,
    ← integral_sub (integrable_value_self M i) (M.integrable_payment i)]
  rfl

variable {M} in
/-- A dominant-strategy incentive compatible mechanism is Bayesian incentive compatible.

Proof sketch. Fix `t s ∈ E.typeSet i`.  For `θ` with `update θ i t ∈ E.typeBox` (almost every
`θ` by `Environment.ae_update_mem_typeBox`), apply `IsDSIC` at the profile `update θ i t` and
the report `s`, using `Function.update_idem` and `Function.update_self`.  Integrate with
`interim_mono` and `integrable_utility_update`. -/
theorem IsDSIC.isBIC (h : M.IsDSIC) : M.IsBIC := by
  intro i t ht s hs
  refine integral_mono_ae (M.integrable_utility_update i t hs)
    (M.integrable_utility_update i t ht) ((E.ae_update_mem_typeBox ht).mono fun θ hθ => ?_)
  have key := h i (update θ i t) hθ s hs
  rwa [update_idem, update_self] at key

variable {M} in
/-- A budget balanced mechanism collects zero in expectation.

Proof sketch. `∑ i, ∫ θ, M.payment i θ ∂E.prior = ∫ θ, ∑ i, M.payment i θ ∂E.prior` by
`MeasureTheory.integral_finsetSum` and `M.integrable_payment`; the integrand vanishes almost
everywhere by `Environment.ae_mem_typeBox` (`MeasureTheory.integral_eq_zero_of_ae`). -/
theorem IsBudgetBalanced.sum_expectedPayment (h : M.IsBudgetBalanced) :
    ∑ i, M.expectedPayment i = 0 := by
  simp only [expectedPayment]
  rw [← integral_finsetSum _ fun i _ => M.integrable_payment i]
  exact integral_eq_zero_of_ae (E.ae_mem_typeBox.mono fun θ hθ => h θ hθ)

/-- A mechanism whose payments are bounded on the type box. -/
noncomputable def ofBounded (alloc : (ι → ℝ) → A) (payment : ι → (ι → ℝ) → ℝ)
    (halloc : Measurable alloc) (hpayment : ∀ i, Measurable (payment i))
    (hbound : ∀ i, ∃ B, ∀ θ ∈ E.typeBox, |payment i θ| ≤ B) : Mechanism E where
  alloc := alloc
  payment := payment
  measurable_alloc := halloc
  measurable_payment := hpayment
  integrable_payment i :=
    (hbound i).elim fun _ hB => E.integrable_of_abs_le_on_typeBox (hpayment i) hB
  integrable_payment_update i _ hs :=
    (hbound i).elim fun _ hB =>
      E.integrable_comp_update_of_abs_le_on_typeBox (hpayment i) hB hs

/-- The mechanism with the same allocation rule and every payment of agent `i` raised by the
constant `d i`. -/
noncomputable def addPayment (d : ι → ℝ) : Mechanism E where
  alloc := M.alloc
  payment i θ := M.payment i θ + d i
  measurable_alloc := M.measurable_alloc
  measurable_payment i := (M.measurable_payment i).add_const (d i)
  integrable_payment i := (M.integrable_payment i).add (integrable_const (d i))
  integrable_payment_update i s hs :=
    (M.integrable_payment_update i s hs).add (integrable_const (d i))

@[simp]
theorem alloc_addPayment (d : ι → ℝ) : (M.addPayment d).alloc = M.alloc :=
  rfl

@[simp]
theorem payment_addPayment (d : ι → ℝ) (i : ι) (θ : ι → ℝ) :
    (M.addPayment d).payment i θ = M.payment i θ + d i :=
  rfl

theorem isEfficient_addPayment (d : ι → ℝ) : (M.addPayment d).IsEfficient ↔ M.IsEfficient :=
  Iff.rfl

/-- Raising agent `i`'s payment by a constant lowers the interim utility by that constant.

Proof sketch. Unfold; the integrand is `M.utility i t (update θ i s) - d i`;
`MeasureTheory.integral_sub` with `integrable_utility_update`, then
`MeasureTheory.integral_const` and `measure_univ` for the probability measure `E.prior`. -/
theorem interimUtility_addPayment (d : ι → ℝ) (i : ι) (t : ℝ) {s : ℝ} (hs : s ∈ E.typeSet i) :
    (M.addPayment d).interimUtility i t s = M.interimUtility i t s - d i := by
  have h : (M.addPayment d).utility i t = fun θ => M.utility i t θ - d i := by
    funext θ
    simp only [utility, alloc_addPayment, payment_addPayment]
    ring
  rw [interimUtility, h, interim_sub E.μ (f := M.utility i t) (g := fun _ => d i)
    (M.integrable_utility_update i t hs) (integrable_const (d i)), interim_const]
  rfl

theorem truthfulUtility_addPayment (d : ι → ℝ) (i : ι) {t : ℝ} (ht : t ∈ E.typeSet i) :
    (M.addPayment d).truthfulUtility i t = M.truthfulUtility i t - d i :=
  M.interimUtility_addPayment d i t ht

variable {M} in
/-- Constant shifts of the payments do not affect Bayesian incentive compatibility. -/
theorem IsBIC.addPayment (h : M.IsBIC) (d : ι → ℝ) : (M.addPayment d).IsBIC := by
  intro i t ht s hs
  rw [M.truthfulUtility_addPayment d i ht, M.interimUtility_addPayment d i t hs]
  exact sub_le_sub_right (h i t ht s hs) _

variable {M} in
/-- Constant shifts that sum to zero preserve budget balance.

Proof sketch. `Finset.sum_add_distrib`, then `h θ hθ` and `hd`. -/
theorem IsBudgetBalanced.addPayment (h : M.IsBudgetBalanced) {d : ι → ℝ} (hd : ∑ i, d i = 0) :
    (M.addPayment d).IsBudgetBalanced := by
  intro θ hθ
  simp only [payment_addPayment, Finset.sum_add_distrib, h θ hθ, hd, add_zero]

/-- Sanity check: Bayesian incentive compatibility unfolds to the textbook inequality between
integrals. -/
example : M.IsBIC ↔ ∀ i, ∀ t ∈ Icc (E.lo i) (E.hi i), ∀ s ∈ Icc (E.lo i) (E.hi i),
    ∫ θ, (E.value i (M.alloc (update θ i s)) t - M.payment i (update θ i s)) ∂Measure.pi E.μ
      ≤ ∫ θ, (E.value i (M.alloc (update θ i t)) t - M.payment i (update θ i t)) ∂Measure.pi E.μ :=
  Iff.rfl

/-- Sanity check: budget balance of a shifted mechanism unfolds as intended. -/
example (d : ι → ℝ) : (M.addPayment d).IsBudgetBalanced ↔
    ∀ θ ∈ E.typeBox, ∑ i, (M.payment i θ + d i) = 0 :=
  Iff.rfl

end Mechanism

end Auctions
