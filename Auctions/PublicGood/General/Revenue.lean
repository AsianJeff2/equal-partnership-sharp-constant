/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Envelope
import Auctions.Mechanism.OwnType
import Auctions.PublicGood.General.HazardLaw

/-!
# A public good with hazard-law values: the environment and the revenue identity

This file repeats the setting of `Auctions.PublicGood.Basic` and the revenue identity of
`Auctions.PublicGood.Revenue` for values whose laws are hazard laws (`Auctions.HazardLaw`)
instead of value distributions with continuous densities.  Agent `i` has the value `θ i` with
law `(H i).law` on `[(H i).lo, (H i).hi]`; the values are independent; the good is provided
with probability `ρ θ` and agent `i` pays `t i θ`.  The virtual value of agent `i` is
`ψ i v = v - h i v`, with `h i = (H i).hazard`; for a law with a density it is
`v - (1 - F v) / f v`, but the density may be discontinuous
(`Auctions.LowerBoundedDensity`).

Under an incentive compatible mechanism `M` the expected payment of agent `i` is
`E[t i] = E[ρ θ * ψ i (θ i)] - U i (lo i)` (`General.expectedPayment_eq`), so expected payments
plus the utilities of the lowest types add up to the expected virtual surplus
(`General.sum_expectedPayment_add`).  The proof is the one of `Auctions.PublicGood.Revenue`: the
envelope formula of the library gives the ex ante utility as
`U i (lo i) + ∫ Q i (s) P(θ i ≥ s) ds`, the defining property of the hazard term turns the
integral into `E[Q i (θ i) * h i (θ i)]`, and conditioning on the own value turns that into
`E[ρ θ * h i (θ i)]`.  Since the hazard term is only square integrable, integrability comes
from `Environment.integrable_q_mul_apply` rather than from boundedness.

## Main definitions

* `PublicGood.General.env H`: the environment.
* `PublicGood.General.provisionProb H ρ`: the probability `E[ρ θ]` that the good is provided.
* `PublicGood.General.virtualSurplus H ρ`: the expected virtual surplus
  `E[ρ θ * ∑ i, ψ i (θ i)]`.
* `PublicGood.General.CoversCost M C`: expected payments cover the expected cost `C * E[ρ]`.

## Main statements

* `PublicGood.General.expectedPayment_eq`, `PublicGood.General.sum_expectedPayment_add`: the
  revenue identity.
* `PublicGood.General.sum_expectedPayment_le_virtualSurplus`: an incentive compatible,
  individually rational mechanism collects at most the expected virtual surplus.
-/

open MeasureTheory Function Set

namespace Auctions

namespace PublicGood

namespace General

variable {ι : Type*} (H : ι → HazardLaw)

/-- The public-good environment: agent `i` has a value with law `(H i).law`, and an
alternative is a probability of providing the good. -/
noncomputable def env : Environment ι unitInterval where
  lo i := (H i).lo
  hi i := (H i).hi
  μ i := (H i).law
  isProbabilityMeasure_μ i := (H i).isProbabilityMeasure_law
  μ_Icc i := (H i).law_Icc
  q _ x := x
  c _ _ := 0
  measurable_q _ := measurable_subtype_coe
  measurable_c _ := measurable_const
  bounded_q _ := ⟨1, fun x => by rw [abs_of_nonneg x.2.1]; exact x.2.2⟩
  bounded_c _ := ⟨0, fun _ => by simp⟩

/-- The lowest type of agent `i` is `(H i).lo`. -/
@[simp] theorem env_lo (i : ι) : (env H).lo i = (H i).lo := rfl
/-- The highest type of agent `i` is `(H i).hi`. -/
@[simp] theorem env_hi (i : ι) : (env H).hi i = (H i).hi := rfl
/-- The type law of agent `i` is `(H i).law`. -/
@[simp] theorem env_μ (i : ι) : (env H).μ i = (H i).law := rfl
/-- The slope of the value of the alternative `x` is `x`. -/
@[simp] theorem env_q (i : ι) (x : unitInterval) : (env H).q i x = x := rfl
/-- The value of every alternative has no type-independent part. -/
@[simp] theorem env_c (i : ι) (x : unitInterval) : (env H).c i x = 0 := rfl

/-- A profile is in the type box when every value is in its interval. -/
theorem mem_typeBox_iff {θ : ι → ℝ} :
    θ ∈ (env H).typeBox ↔ ∀ i, θ i ∈ Icc (H i).lo (H i).hi :=
  Environment.mem_typeBox

/-- Providing the good with probability `x` is worth `x * t` to an agent of value `t`. -/
@[simp]
theorem value_eq (i : ι) (x : unitInterval) (t : ℝ) : (env H).value i x t = x * t := by
  simp [Environment.value]

section Fintype

variable [Fintype ι]

/-- Values are independent: the prior is the product of the laws. -/
theorem prior_eq : (env H).prior = Measure.pi fun i => (H i).law := rfl

/-- The ex ante probability that the good is provided under the provision rule `ρ`. -/
noncomputable def provisionProb (ρ : (ι → ℝ) → unitInterval) : ℝ :=
  ∫ θ, (ρ θ : ℝ) ∂(env H).prior

/-- The expected virtual surplus of the provision rule `ρ`: the expectation of `ρ θ` times
the sum of the virtual values `v - h v` of the agents. -/
noncomputable def virtualSurplus (ρ : (ι → ℝ) → unitInterval) : ℝ :=
  ∫ θ, (ρ θ : ℝ) * ∑ i, (H i).virtualValue (θ i) ∂(env H).prior

/-- The provision probability unfolds to its definition. -/
theorem provisionProb_def (ρ : (ι → ℝ) → unitInterval) :
    provisionProb H ρ = ∫ θ, (ρ θ : ℝ) ∂(env H).prior :=
  rfl

/-- The expected virtual surplus unfolds to its definition. -/
theorem virtualSurplus_def (ρ : (ι → ℝ) → unitInterval) :
    virtualSurplus H ρ = ∫ θ, (ρ θ : ℝ) * ∑ i, (H i).virtualValue (θ i) ∂(env H).prior :=
  rfl

/-- No measurability is needed. -/
theorem provisionProb_nonneg (ρ : (ι → ℝ) → unitInterval) : 0 ≤ provisionProb H ρ :=
  integral_nonneg fun θ => (ρ θ).2.1

variable {H}

/-- A measurable provision rule is integrable for the prior. -/
theorem integrable_coe {ρ : (ι → ℝ) → unitInterval} (hρ : Measurable ρ) :
    Integrable (fun θ => (ρ θ : ℝ)) (env H).prior :=
  (env H).integrable_of_abs_le_on_typeBox (measurable_subtype_coe.comp hρ) (B := 1)
    fun θ _ => by rw [abs_of_nonneg (ρ θ).2.1]; exact (ρ θ).2.2

/-- A measurable provision rule times an integrable function of agent `i`'s value is
integrable for the prior. -/
theorem integrable_coe_mul_apply {ρ : (ι → ℝ) → unitInterval}
    (hρ : Measurable ρ) (i : ι) {g : ℝ → ℝ} (hg : Integrable g (H i).law) :
    Integrable (fun θ => (ρ θ : ℝ) * g (θ i)) (env H).prior :=
  (env H).integrable_q_mul_apply hρ i hg

variable [DecidableEq ι] (M : Mechanism (env H))

/-- **Ex ante budget balance** when the good costs `C`: the expected payments cover the
expected cost `C * E[ρ]`. -/
def CoversCost (C : ℝ) : Prop :=
  C * provisionProb H M.alloc ≤ ∑ i, M.expectedPayment i

/-- The budget constraint unfolds to its definition. -/
theorem coversCost_iff {C : ℝ} :
    CoversCost M C ↔ C * provisionProb H M.alloc ≤ ∑ i, M.expectedPayment i :=
  Iff.rfl

section Revenue

variable {ρ : (ι → ℝ) → unitInterval}

/-- An interim provision probability lies in `[0, 1]`.  No measurability is needed. -/
theorem abs_interimSlope_le_one (ρ : (ι → ℝ) → unitInterval) (i : ι) (s : ℝ) :
    |(env H).interimSlope ρ i s| ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi (env H).μ) (C := 1)
    (f := fun θ => (ρ (update θ i s) : ℝ))
    (Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ρ _).2.1]; exact (ρ _).2.2)
  rw [probReal_univ, one_mul, Real.norm_eq_abs] at h
  exact h

/-- The expected information rent of agent `i`: the integral of the interim provision
probability against the survival function is the expectation of the provision probability
times the hazard term of the agent's value. -/
theorem integral_interimSlope_mul_survival (hρ : Measurable ρ) (i : ι) :
    ∫ s in (H i).lo..(H i).hi, (env H).interimSlope ρ i s * (H i).law.real (Ici s) =
      ∫ θ, (ρ θ : ℝ) * (H i).hazard (θ i) ∂(env H).prior := by
  rw [(H i).integral_mul_survival _ ((env H).measurable_interimSlope hρ i)
    ⟨1, abs_interimSlope_le_one ρ i⟩]
  exact ((env H).integral_q_mul_apply hρ i (H i).integrable_hazard).symm

omit [DecidableEq ι] in
/-- The expected virtual value of agent `i` weighted by the provision probability is the
expected value minus the expected information rent. -/
theorem integral_coe_mul_virtualValue (hρ : Measurable ρ) (i : ι) :
    ∫ θ, (ρ θ : ℝ) * (H i).virtualValue (θ i) ∂(env H).prior =
      ∫ θ, (ρ θ : ℝ) * θ i ∂(env H).prior -
        ∫ θ, (ρ θ : ℝ) * (H i).hazard (θ i) ∂(env H).prior := by
  rw [← integral_sub (integrable_coe_mul_apply hρ i (H i).integrable_id)
    (integrable_coe_mul_apply hρ i (H i).integrable_hazard)]
  simp only [HazardLaw.virtualValue_def, mul_sub]

omit [DecidableEq ι] in
/-- The expected virtual surplus is the sum over the agents of the expected virtual values
weighted by the provision probability. -/
theorem sum_integral_coe_mul_virtualValue (hρ : Measurable ρ) :
    ∑ i, ∫ θ, (ρ θ : ℝ) * (H i).virtualValue (θ i) ∂(env H).prior = virtualSurplus H ρ := by
  rw [virtualSurplus_def, ← integral_finsetSum _ fun i _ =>
    integrable_coe_mul_apply hρ i (H i).integrable_virtualValue]
  simp only [Finset.mul_sum]

/-- The ex ante utility of agent `i` is the expected value of the good to the agent minus the
expected payment. -/
theorem integral_truthfulUtility_eq (i : ι) :
    ∫ t, M.truthfulUtility i t ∂(H i).law =
      ∫ θ, (M.alloc θ : ℝ) * θ i ∂(env H).prior - M.expectedPayment i := by
  have := M.integral_truthfulUtility i
  simp only [value_eq] at this
  exact this

variable {M}

/-- The ex ante expected utility of agent `i` under an incentive compatible mechanism is the
utility of the lowest type plus the expected information rent. -/
theorem integral_truthfulUtility_eq_lo (h : M.IsBIC) (i : ι) :
    ∫ t, M.truthfulUtility i t ∂(H i).law =
      M.truthfulUtility i (H i).lo +
        ∫ θ, (M.alloc θ : ℝ) * (H i).hazard (θ i) ∂(env H).prior := by
  have := h.integral_truthfulUtility_eq_lo i
  simp only [env_lo, env_hi, env_μ] at this
  rw [this, integral_interimSlope_mul_survival M.measurable_alloc i]

/-- **The revenue identity, agent by agent.**  Under an incentive compatible mechanism the
expected payment of agent `i` is the expected virtual value of the agent weighted by the
provision probability, minus the interim utility of the agent's lowest type. -/
theorem expectedPayment_eq (h : M.IsBIC) (i : ι) :
    M.expectedPayment i =
      ∫ θ, (M.alloc θ : ℝ) * (H i).virtualValue (θ i) ∂(env H).prior -
        M.truthfulUtility i (H i).lo := by
  have h1 := integral_truthfulUtility_eq M i
  have h2 := integral_truthfulUtility_eq_lo h i
  have h3 := integral_coe_mul_virtualValue (H := H) M.measurable_alloc i
  linarith

/-- **The revenue identity.**  Under an incentive compatible mechanism, expected payments plus
the interim utilities of the lowest types add up to the expected virtual surplus. -/
theorem sum_expectedPayment_add (h : M.IsBIC) :
    ∑ i, M.expectedPayment i + ∑ i, M.truthfulUtility i (H i).lo =
      virtualSurplus H M.alloc := by
  rw [Finset.sum_congr rfl fun i _ => expectedPayment_eq h i, Finset.sum_sub_distrib,
    sub_add_cancel, sum_integral_coe_mul_virtualValue M.measurable_alloc]

/-- Expected payments are at most the expected virtual surplus when the lowest types have
nonnegative interim utility. -/
theorem sum_expectedPayment_le_virtualSurplus_of_nonneg (h : M.IsBIC)
    (hlo : ∀ i, 0 ≤ M.truthfulUtility i (H i).lo) :
    ∑ i, M.expectedPayment i ≤ virtualSurplus H M.alloc := by
  have h1 := sum_expectedPayment_add h
  have h2 : 0 ≤ ∑ i, M.truthfulUtility i (H i).lo := Finset.sum_nonneg fun i _ => hlo i
  linarith

/-- An incentive compatible, individually rational mechanism for a public good with
hazard-law values collects at most the expected virtual surplus of its provision rule:
`E[∑ i, t i] ≤ E[ρ θ * ∑ i, ψ i (θ i)]`. -/
theorem sum_expectedPayment_le_virtualSurplus (h : M.IsBIC) (hIR : M.IsIR) :
    ∑ i, M.expectedPayment i ≤ virtualSurplus H M.alloc :=
  sum_expectedPayment_le_virtualSurplus_of_nonneg h fun i =>
    hIR i _ ((env H).lo_mem_typeSet i)

end Revenue

end Fintype

end General

end PublicGood

end Auctions
