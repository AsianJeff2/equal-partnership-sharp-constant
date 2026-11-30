/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Envelope
import Auctions.Probability.VirtualMoments

/-!
# Provision of a public good with continuous types

Agents `i : ι` have independent values `θ i` for a public good; the value of agent `i` has the
law of `F i : ValueDistribution` on `[(F i).lo, (F i).hi]`.  The good is provided with
probability `ρ θ ∈ [0, 1]` and agent `i` pays `t i θ`, so the agent's utility is
`θ i * ρ θ - t i θ`.  This is the setting of Mailath and Postlewaite, *Asymmetric information
bargaining problems with many agents* (1990, Sections 2-3), with two differences.  Their values
and taxes are nonnegative and taxes are collected only on provision, while here values may be
negative and payments are arbitrary.  Their densities need only be positive, while here they
are continuous and positive, so discontinuous densities are not covered.  Rob, *Pollution
claim settlements under private information* (1989), studies the profit-maximizing settlement
mechanism of a firm that must compensate residents for pollution; formally his setting
corresponds to values `-x i`, payments equal to minus the compensations and the cost `-n * r`;
that translation and what it gives for his theorems are in
`Auctions.PublicGood.Settlement.Basic` and the modules after it.  The identically distributed
case is the constant family `fun _ : Fin n => F`.

The setting is an instance of the library's `Environment`: an alternative is a provision
probability `x : unitInterval`, worth `x * t` to an agent of type `t`.  So a *provision rule* is
a function `ρ : (ι → ℝ) → unitInterval`, a mechanism is a `Mechanism (PublicGood.env F)` with
`alloc` the provision rule and `payment i θ` the amount agent `i` pays, and incentive
compatibility and interim individual rationality are `Mechanism.IsBIC` and `Mechanism.IsIR`.

A `Mechanism` carries the library's regularity conditions, which the theorems on public goods
therefore assume: the provision rule and the payments are measurable, and each payment is
integrable for the prior, also with the agent's own report frozen at any type of its interval,
so that interim expected payments exist.  Payments need not be bounded, and they may be
collected whether or not the good is provided; a mechanism that charges only when the good is
provided is a special case.

The cost of the good is not part of the environment: it is borne by the designer and enters
through the budget constraint `PublicGood.CoversCost M C`, which says that expected payments
cover the expected cost `C * E[ρ]`.  (The library's `Mechanism.IsBudgetBalanced`, payments
summing to zero, is a different notion and is not used here.)

## Main definitions

* `PublicGood.env F`: the environment.
* `PublicGood.provisionProb F ρ`: the ex ante probability `E[ρ θ]` that the good is provided.
* `PublicGood.virtualSurplus F ρ`: the expected virtual surplus `E[ρ θ * ∑ i, ψ i (θ i)]`, with
  `ψ i = (F i).virtualValue 1` the virtual value `v - (1 - F v) / f v`.
* `PublicGood.CoversCost M C`: ex ante budget balance when the good costs `C`.

## Main statements

* `provisionProb_nonneg`, `provisionProb_le_one`, `interimSlope_nonneg`, `interimSlope_le_one`:
  probabilities are in `[0, 1]`.
* `integrable_coe_mul`, `integrable_coe_mul_apply`: a provision rule times a measurable weight
  that is bounded on the type box is integrable for the prior.
* `coversCost_of_forall_le`: covering the cost at every profile implies covering it ex ante.
-/

open MeasureTheory Function Set

namespace Auctions

namespace PublicGood

variable {ι : Type*} (F : ι → ValueDistribution)

/-- The public-good environment: agent `i` has a value with distribution `F i`, and an
alternative is a probability of providing the good. -/
noncomputable def env : Environment ι unitInterval where
  lo i := (F i).lo
  hi i := (F i).hi
  μ i := (F i).law
  isProbabilityMeasure_μ i := (F i).isProbabilityMeasure_law
  μ_Icc i := (F i).law_Icc
  q _ x := x
  c _ _ := 0
  measurable_q _ := measurable_subtype_coe
  measurable_c _ := measurable_const
  bounded_q _ := ⟨1, fun x => by rw [abs_of_nonneg x.2.1]; exact x.2.2⟩
  bounded_c _ := ⟨0, fun _ => by simp⟩

@[simp] theorem env_lo (i : ι) : (env F).lo i = (F i).lo := rfl
@[simp] theorem env_hi (i : ι) : (env F).hi i = (F i).hi := rfl
@[simp] theorem env_μ (i : ι) : (env F).μ i = (F i).law := rfl
@[simp] theorem env_q (i : ι) (x : unitInterval) : (env F).q i x = x := rfl
@[simp] theorem env_c (i : ι) (x : unitInterval) : (env F).c i x = 0 := rfl

theorem typeSet_eq (i : ι) : (env F).typeSet i = Icc (F i).lo (F i).hi := rfl

/-- A profile is in the type box when every value is in its interval. -/
theorem mem_typeBox_iff {θ : ι → ℝ} :
    θ ∈ (env F).typeBox ↔ ∀ i, θ i ∈ Icc (F i).lo (F i).hi :=
  Environment.mem_typeBox

/-- Providing the good with probability `x` is worth `x * t` to an agent of value `t`. -/
@[simp]
theorem value_eq (i : ι) (x : unitInterval) (t : ℝ) : (env F).value i x t = x * t := by
  simp [Environment.value]

section Fintype

variable [Fintype ι]

/-- Values are independent: the prior is the product of the laws. -/
theorem prior_eq : (env F).prior = Measure.pi fun i => (F i).law := rfl

/-- The welfare of providing the good with probability `x` is `x` times the sum of the
values. -/
theorem welfare_eq (x : unitInterval) (θ : ι → ℝ) :
    (env F).welfare x θ = x * ∑ i, θ i := by
  simp [Environment.welfare, Finset.mul_sum]

/-- The ex ante probability that the good is provided under the provision rule `ρ`. -/
noncomputable def provisionProb (ρ : (ι → ℝ) → unitInterval) : ℝ :=
  ∫ θ, (ρ θ : ℝ) ∂(env F).prior

/-- The expected virtual surplus of the provision rule `ρ`: the expectation of `ρ θ` times
the sum of the virtual values `v - (1 - F v) / f v` of the agents. -/
noncomputable def virtualSurplus (ρ : (ι → ℝ) → unitInterval) : ℝ :=
  ∫ θ, (ρ θ : ℝ) * ∑ i, (F i).virtualValue 1 (θ i) ∂(env F).prior

theorem provisionProb_def (ρ : (ι → ℝ) → unitInterval) :
    provisionProb F ρ = ∫ θ, (ρ θ : ℝ) ∂(env F).prior :=
  rfl

theorem virtualSurplus_def (ρ : (ι → ℝ) → unitInterval) :
    virtualSurplus F ρ = ∫ θ, (ρ θ : ℝ) * ∑ i, (F i).virtualValue 1 (θ i) ∂(env F).prior :=
  rfl

variable (ρ : (ι → ℝ) → unitInterval)

/-- No measurability is needed. -/
theorem provisionProb_nonneg : 0 ≤ provisionProb F ρ :=
  integral_nonneg fun θ => (ρ θ).2.1

/-- The provision probability is at most one.  No measurability is needed.

Proof sketch. `le_abs_self`, `Real.norm_eq_abs` and `norm_integral_le_of_norm_le_const` with
the bound `1` (`abs_of_nonneg (ρ θ).2.1`, `(ρ θ).2.2`); the prior is a probability measure
(`probReal_univ`, `one_mul`). -/
theorem provisionProb_le_one : provisionProb F ρ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := (env F).prior) (C := 1)
    (f := fun θ => (ρ θ : ℝ))
    (Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ρ θ).2.1]; exact (ρ θ).2.2)
  rw [probReal_univ, one_mul, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

@[simp]
theorem provisionProb_const (x : unitInterval) : provisionProb F (fun _ => x) = x := by
  simp [provisionProb]

variable {ρ}

omit [Fintype ι] in
theorem measurable_coe_comp (hρ : Measurable ρ) : Measurable fun θ => (ρ θ : ℝ) :=
  measurable_subtype_coe.comp hρ

/-- A measurable provision rule is integrable for the prior.

Proof sketch. `Environment.integrable_of_abs_le_on_typeBox` with `measurable_coe_comp hρ` and
the bound `1`: `abs_of_nonneg (ρ θ).2.1`, `(ρ θ).2.2`. -/
theorem integrable_coe (hρ : Measurable ρ) : Integrable (fun θ => (ρ θ : ℝ)) (env F).prior :=
  (env F).integrable_of_abs_le_on_typeBox (measurable_coe_comp hρ) (B := 1) fun θ _ => by
    rw [abs_of_nonneg (ρ θ).2.1]; exact (ρ θ).2.2

/-- A measurable provision rule times a measurable weight that is bounded on the type box is
integrable for the prior.

Proof sketch. `Environment.integrable_of_abs_le_on_typeBox` with
`(measurable_coe_comp hρ).mul hg` and the bound `B`: `abs_mul`, `abs_of_nonneg (ρ θ).2.1`,
`mul_le_of_le_one_left (abs_nonneg _) (ρ θ).2.2`, then `hB θ hθ`. -/
theorem integrable_coe_mul (hρ : Measurable ρ) {g : (ι → ℝ) → ℝ} (hg : Measurable g) {B : ℝ}
    (hB : ∀ θ ∈ (env F).typeBox, |g θ| ≤ B) :
    Integrable (fun θ => (ρ θ : ℝ) * g θ) (env F).prior :=
  (env F).integrable_of_abs_le_on_typeBox ((measurable_coe_comp hρ).mul hg) fun θ hθ => by
    rw [abs_mul, abs_of_nonneg (ρ θ).2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ρ θ).2.2).trans (hB θ hθ)

/-- A measurable provision rule times a measurable function of agent `i`'s value that is
bounded on the agent's interval is integrable for the prior.

Proof sketch. `integrable_coe_mul F hρ (hh.comp (measurable_pi_apply i))` with the bound `B`:
a profile of the type box has `θ i ∈ Icc (F i).lo (F i).hi` (`mem_typeBox_iff`). -/
theorem integrable_coe_mul_apply (hρ : Measurable ρ) (i : ι) {h : ℝ → ℝ} (hh : Measurable h)
    {B : ℝ} (hB : ∀ t ∈ Icc (F i).lo (F i).hi, |h t| ≤ B) :
    Integrable (fun θ => (ρ θ : ℝ) * h (θ i)) (env F).prior :=
  integrable_coe_mul F hρ (hh.comp (measurable_pi_apply i)) fun _ hθ =>
    hB _ ((mem_typeBox_iff F).mp hθ i)

variable [DecidableEq ι]

variable (ρ) in
/-- The interim slope of the environment is the interim provision probability: the probability
that the good is provided when agent `i` reports `s` and the others report truthfully. -/
theorem interimSlope_eq (i : ι) (s : ℝ) :
    (env F).interimSlope ρ i s = interim (env F).μ (fun θ => (ρ θ : ℝ)) i s :=
  rfl

variable (ρ) in
/-- No measurability is needed. -/
theorem interimSlope_nonneg (i : ι) (s : ℝ) : 0 ≤ (env F).interimSlope ρ i s :=
  integral_nonneg fun _ => (ρ _).2.1

variable (ρ) in
/-- An interim provision probability is at most one.  No measurability is needed.

Proof sketch. As `provisionProb_le_one`, after `interimSlope_eq` and `interim_def`. -/
theorem interimSlope_le_one (i : ι) (s : ℝ) : (env F).interimSlope ρ i s ≤ 1 := by
  rw [interimSlope_eq, interim_def]
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi (env F).μ) (C := 1)
    (f := fun θ => (ρ (update θ i s) : ℝ))
    (Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ρ _).2.1]; exact (ρ _).2.2)
  rw [probReal_univ, one_mul, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

variable {F}

variable (M : Mechanism (env F))

/-- An agent of value `t` gets `t` times the provision probability, minus the payment. -/
theorem utility_eq (i : ι) (t : ℝ) (θ : ι → ℝ) :
    M.utility i t θ = M.alloc θ * t - M.payment i θ := by
  simp [Mechanism.utility]

/-- **Ex ante budget balance** when the good costs `C`: the expected payments cover the
expected cost, the cost being incurred with the probability `ρ θ` that the good is provided.
It is implied by covering the cost at every profile (`coversCost_of_forall_le`). -/
def CoversCost (C : ℝ) : Prop :=
  C * provisionProb F M.alloc ≤ ∑ i, M.expectedPayment i

theorem coversCost_iff {C : ℝ} :
    CoversCost M C ↔ C * provisionProb F M.alloc ≤ ∑ i, M.expectedPayment i :=
  Iff.rfl

variable {M} in
/-- A mechanism that covers a cost covers every smaller cost.

Proof sketch. `mul_le_mul_of_nonneg_right hC (provisionProb_nonneg F M.alloc)` and
`le_trans`. -/
theorem CoversCost.mono {C C' : ℝ} (h : CoversCost M C) (hC : C' ≤ C) : CoversCost M C' :=
  (mul_le_mul_of_nonneg_right hC (provisionProb_nonneg F M.alloc)).trans h

/-- Payments that cover the realized expected cost `C * ρ θ` at every profile of the type box
cover the cost ex ante.

Proof sketch. Unfold `CoversCost`, `provisionProb` and `Mechanism.expectedPayment`; rewrite
with `integral_const_mul` and `integral_finsetSum` (`M.integrable_payment`), both from right to
left, and use `integral_mono_ae` (`(integrable_coe F M.measurable_alloc).const_mul C`,
`integrable_finsetSum`) with `(env F).ae_mem_typeBox`. -/
theorem coversCost_of_forall_le {C : ℝ}
    (h : ∀ θ ∈ (env F).typeBox, C * (M.alloc θ : ℝ) ≤ ∑ i, M.payment i θ) : CoversCost M C := by
  rw [coversCost_iff, provisionProb_def]
  simp only [Mechanism.expectedPayment]
  rw [← integral_const_mul, ← integral_finsetSum _ fun i _ => M.integrable_payment i]
  exact integral_mono_ae ((integrable_coe F M.measurable_alloc).const_mul C)
    (integrable_finsetSum _ fun i _ => M.integrable_payment i)
    ((env F).ae_mem_typeBox.mono fun θ hθ => by simpa using h θ hθ)

end Fintype

end PublicGood

end Auctions
