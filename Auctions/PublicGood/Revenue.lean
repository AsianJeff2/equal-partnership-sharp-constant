/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.OwnType
import Auctions.PublicGood.Basic

/-!
# The revenue identity for a public good

Let `M` be an incentive compatible mechanism for the public-good environment
`PublicGood.env F`, with provision rule `ρ = M.alloc`, and write
`ψ i v = v - (1 - F i v) / f i v` for the virtual value of agent `i`
(`(F i).virtualValue 1`).  Then the expected payment of agent `i` is

`E[t i] = E[ρ θ * ψ i (θ i)] - U i (lo i)`,

where `U i (lo i)` is the interim expected utility of the lowest type
(`expectedPayment_eq`).  Summing over the agents,
`∑ i, E[t i] + ∑ i, U i (lo i) = virtualSurplus F ρ` (`sum_expectedPayment_add`), so an
incentive compatible and individually rational mechanism collects at most the expected virtual
surplus (`sum_expectedPayment_le_virtualSurplus`), with equality when the lowest types get zero
(`sum_expectedPayment_eq_virtualSurplus`).

The proof has no derivatives and no almost-everywhere statements.  The library's envelope
formula at every type (`Mechanism.IsBIC.integral_truthfulUtility_eq_lo`) gives the ex ante
utility as `U i (lo i) + ∫ Q i (s) (1 - F i (s)) ds`, with `Q i` the interim provision
probability; the density turns the integral into an expectation of the hazard term
(`ValueDistribution.integral_mul_one_sub_cdf`), and conditioning on the own type
(`Environment.integral_q_mul_apply`) turns that into an expectation over profiles.  Only
individual rationality of the lowest types is used.
-/

open MeasureTheory Function Set

namespace Auctions

namespace PublicGood

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → ValueDistribution}

section Rule

variable {ρ : (ι → ℝ) → unitInterval}

/-- The expected information rent of agent `i`: the integral of the interim provision
probability against the survival function is the expectation of the provision probability
times the hazard term of the agent's value.

Proof sketch. `(F i).integral_mul_one_sub_cdf` turns the left side into
`∫ s, (env F).interimSlope ρ i s * (F i).upperHazard s ∂(F i).law`, and
`((env F).integral_q_mul_apply hρ i (F i).integrable_upperHazard).symm` finishes (`env_q` and
`env_μ` hold by `rfl`). -/
theorem integral_interimSlope_mul_survival (hρ : Measurable ρ) (i : ι) :
    ∫ s in (F i).lo..(F i).hi, (env F).interimSlope ρ i s * (1 - (F i).cdf s) =
      ∫ θ, (ρ θ : ℝ) * (F i).upperHazard (θ i) ∂(env F).prior := by
  rw [(F i).integral_mul_one_sub_cdf]
  exact ((env F).integral_q_mul_apply hρ i (F i).integrable_upperHazard).symm

omit [DecidableEq ι] in
/-- The expected virtual value of agent `i` weighted by the provision probability is the
expected value minus the expected information rent.

Proof sketch. `integral_sub` from right to left, with `integrable_coe_mul_apply F hρ i`
applied to `measurable_id` (bound `max |(F i).lo| |(F i).hi|`, `abs_le_max_abs_abs`) and to
`(F i).continuous_upperHazard.measurable` (bound of `(F i).exists_abs_upperHazard_le`); the
integrands agree by `ValueDistribution.virtualValue_def`, `one_mul` and `mul_sub`. -/
theorem integral_coe_mul_virtualValue (hρ : Measurable ρ) (i : ι) :
    ∫ θ, (ρ θ : ℝ) * (F i).virtualValue 1 (θ i) ∂(env F).prior =
      ∫ θ, (ρ θ : ℝ) * θ i ∂(env F).prior -
        ∫ θ, (ρ θ : ℝ) * (F i).upperHazard (θ i) ∂(env F).prior := by
  obtain ⟨B, hB⟩ := (F i).exists_abs_upperHazard_le
  rw [← integral_sub
    (integrable_coe_mul_apply F hρ i (h := fun t => t) measurable_id fun t ht => abs_le_max_abs_abs ht.1 ht.2)
    (integrable_coe_mul_apply F hρ i (F i).continuous_upperHazard.measurable fun t _ => hB t)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [ValueDistribution.virtualValue_def, one_mul, mul_sub]

omit [DecidableEq ι] in
/-- The virtual surplus is the sum over the agents of the expected virtual values weighted by
the provision probability.

Proof sketch. Unfold `virtualSurplus`, rewrite the integrand with `Finset.mul_sum`, and use
`integral_finsetSum` with `integrable_coe_mul_apply F hρ i ((F i).measurable_virtualValue 1)`
and the bound of `(F i).exists_abs_virtualValue_le 1`. -/
theorem sum_integral_coe_mul_virtualValue (hρ : Measurable ρ) :
    ∑ i, ∫ θ, (ρ θ : ℝ) * (F i).virtualValue 1 (θ i) ∂(env F).prior = virtualSurplus F ρ := by
  rw [virtualSurplus_def]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum]
  intro i _
  obtain ⟨B, hB⟩ := (F i).exists_abs_virtualValue_le 1
  exact integrable_coe_mul_apply F hρ i ((F i).measurable_virtualValue 1) hB

end Rule

variable (M : Mechanism (env F))

/-- The ex ante expected utility of agent `i` is the expected value of the good to the agent
minus the expected payment.

Proof sketch. `M.integral_truthfulUtility i`, with `value_eq` under the integral
(`simp only [value_eq]`, or `rfl` after `show`). -/
theorem integral_truthfulUtility_eq (i : ι) :
    ∫ t, M.truthfulUtility i t ∂(F i).law =
      ∫ θ, (M.alloc θ : ℝ) * θ i ∂(env F).prior - M.expectedPayment i := by
  have := M.integral_truthfulUtility i
  simp only [value_eq] at this
  exact this

variable {M}

/-- The ex ante expected utility of agent `i` under an incentive compatible mechanism is the
utility of the lowest type plus the expected information rent.

Proof sketch. `h.integral_truthfulUtility_eq_lo i` gives
`U (lo) + ∫ s in lo..hi, (env F).interimSlope M.alloc i s * ((env F).μ i).real (Ici s)` (the
endpoints and the law are those of `F i` by `rfl`).  Rewrite the integrand with
`(F i).law_real_Ici` (`intervalIntegral.integral_congr`, or `simp only` after `show`), then
`integral_interimSlope_mul_survival M.measurable_alloc i`. -/
theorem integral_truthfulUtility_eq_lo (h : M.IsBIC) (i : ι) :
    ∫ t, M.truthfulUtility i t ∂(F i).law =
      M.truthfulUtility i (F i).lo +
        ∫ θ, (M.alloc θ : ℝ) * (F i).upperHazard (θ i) ∂(env F).prior := by
  have := h.integral_truthfulUtility_eq_lo i
  simp only [env_lo, env_hi, env_μ, (F i).law_real_Ici] at this
  rw [this, integral_interimSlope_mul_survival M.measurable_alloc i]

/-- **The revenue identity, agent by agent.**  Under an incentive compatible mechanism the
expected payment of agent `i` is the expected virtual value of the agent weighted by the
provision probability, minus the interim utility of the agent's lowest type.

Proof sketch. `integral_truthfulUtility_eq M i`, `integral_truthfulUtility_eq_lo h i` and
`integral_coe_mul_virtualValue M.measurable_alloc i`; `linarith`. -/
theorem expectedPayment_eq (h : M.IsBIC) (i : ι) :
    M.expectedPayment i =
      ∫ θ, (M.alloc θ : ℝ) * (F i).virtualValue 1 (θ i) ∂(env F).prior -
        M.truthfulUtility i (F i).lo := by
  have h1 := integral_truthfulUtility_eq M i
  have h2 := integral_truthfulUtility_eq_lo h i
  have h3 := integral_coe_mul_virtualValue (F := F) M.measurable_alloc i
  linarith

/-- **The revenue identity.**  Under an incentive compatible mechanism, expected payments plus
the interim utilities of the lowest types add up to the expected virtual surplus.

Proof sketch. Rewrite each payment with `expectedPayment_eq h` (`Finset.sum_congr`), then
`Finset.sum_sub_distrib`, `sub_add_cancel` and
`sum_integral_coe_mul_virtualValue M.measurable_alloc`. -/
theorem sum_expectedPayment_add (h : M.IsBIC) :
    ∑ i, M.expectedPayment i + ∑ i, M.truthfulUtility i (F i).lo =
      virtualSurplus F M.alloc := by
  rw [Finset.sum_congr rfl fun i _ => expectedPayment_eq h i, Finset.sum_sub_distrib,
    sub_add_cancel, sum_integral_coe_mul_virtualValue M.measurable_alloc]

/-- Expected payments are at most the expected virtual surplus when the lowest types have
nonnegative interim utility. -/
theorem sum_expectedPayment_le_virtualSurplus_of_nonneg (h : M.IsBIC)
    (hlo : ∀ i, 0 ≤ M.truthfulUtility i (F i).lo) :
    ∑ i, M.expectedPayment i ≤ virtualSurplus F M.alloc := by
  have h1 := sum_expectedPayment_add h
  have h2 : 0 ≤ ∑ i, M.truthfulUtility i (F i).lo := Finset.sum_nonneg fun i _ => hlo i
  linarith

/-- **Headline.** An incentive compatible, individually rational mechanism for a public good
collects at most the expected virtual surplus of its provision rule:
`E[∑ i, t i] ≤ E[ρ θ * ∑ i, ψ i (θ i)]`. -/
theorem sum_expectedPayment_le_virtualSurplus (h : M.IsBIC) (hIR : M.IsIR) :
    ∑ i, M.expectedPayment i ≤ virtualSurplus F M.alloc :=
  sum_expectedPayment_le_virtualSurplus_of_nonneg h fun i =>
    hIR i _ ((env F).lo_mem_typeSet i)

/-- Expected payments equal the expected virtual surplus when the lowest types have zero
interim utility. -/
theorem sum_expectedPayment_eq_virtualSurplus (h : M.IsBIC)
    (hlo : ∀ i, M.truthfulUtility i (F i).lo = 0) :
    ∑ i, M.expectedPayment i = virtualSurplus F M.alloc := by
  rw [← sum_expectedPayment_add h, Finset.sum_eq_zero fun i _ => hlo i, add_zero]

end PublicGood

end Auctions
