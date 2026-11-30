/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.SecondMoment
import Auctions.PublicGood.Basic

/-!
# The centred sum of virtual values

The virtual value `ψ i` of agent `i` has mean `(F i).lo`
(`ValueDistribution.integral_virtualValue_one`).  So the sum of the virtual values splits as

`∑ i, ψ i (θ i) = ∑ i, (F i).lo + Z θ`,  `Z θ = ∑ i, (ψ i (θ i) - (F i).lo)`,

where `Z = PublicGood.centredVirtualSum F` is a sum of independent variables with mean zero.
Its second moment is therefore the sum of the variances of the virtual values
(`integral_sq_centredVirtualSum`), and the expected virtual surplus of a provision rule `ρ` is

`virtualSurplus F ρ = (∑ i, (F i).lo) * provisionProb F ρ + E[ρ θ * Z θ]`

(`virtualSurplus_eq_add`): each agent contributes the lowest value for sure, and whatever else
is collected is a covariance of the provision rule with `Z`, which the Cauchy-Schwarz
inequality bounds by `sqrt (E[ρ] * ∑ i, Var[ψ i])`
(`sq_integral_coe_mul_centredVirtualSum_le`).
-/

open MeasureTheory Function Set
open scoped ProbabilityTheory

namespace Auctions

namespace PublicGood

variable {ι : Type*} [Fintype ι] (F : ι → ValueDistribution)

/-- The sum over the agents of the virtual values `v - (1 - F v) / f v`, each centred at its
mean, the lowest value of the agent. -/
noncomputable def centredVirtualSum (θ : ι → ℝ) : ℝ :=
  ∑ i, ((F i).virtualValue 1 (θ i) - (F i).lo)

theorem centredVirtualSum_def (θ : ι → ℝ) :
    centredVirtualSum F θ = ∑ i, ((F i).virtualValue 1 (θ i) - (F i).lo) :=
  rfl

/-- The sum of the virtual values is the sum of the lowest values plus the centred sum. -/
theorem sum_virtualValue_eq (θ : ι → ℝ) :
    ∑ i, (F i).virtualValue 1 (θ i) = ∑ i, (F i).lo + centredVirtualSum F θ := by
  simp [centredVirtualSum, Finset.sum_sub_distrib]

theorem measurable_centredVirtualSum : Measurable (centredVirtualSum F) :=
  Finset.measurable_sum _ fun i _ =>
    (((F i).measurable_virtualValue 1).comp (measurable_pi_apply i)).sub measurable_const

/-- The centred sum of virtual values is bounded on the type box.

Proof sketch. `choose B hB using fun i => (F i).exists_abs_virtualValue_le 1` and take
`∑ i, (B i + |(F i).lo|)`.  For `θ` in the type box (`mem_typeBox_iff`):
`Finset.abs_sum_le_sum_abs`, `Finset.sum_le_sum`, `abs_sub` (the triangle inequality for a
difference) and `hB i (θ i) (hθ i)`. -/
theorem exists_abs_centredVirtualSum_le :
    ∃ B, ∀ θ ∈ (env F).typeBox, |centredVirtualSum F θ| ≤ B := by
  choose B hB using fun i => (F i).exists_abs_virtualValue_le 1
  refine ⟨∑ i, (B i + |(F i).lo|), fun θ hθ => ?_⟩
  rw [mem_typeBox_iff] at hθ
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (abs_sub _ _).trans (by linarith [hB i (θ i) (hθ i)])

/-- The square of the centred sum is integrable for the prior.

Proof sketch. `Environment.integrable_of_abs_le_on_typeBox` with
`(measurable_centredVirtualSum F).pow_const 2` and the bound `B ^ 2`, `B` from
`exists_abs_centredVirtualSum_le`: `abs_pow` and `pow_le_pow_left₀ (abs_nonneg _)`. -/
theorem integrable_sq_centredVirtualSum :
    Integrable (fun θ => centredVirtualSum F θ ^ 2) (env F).prior := by
  obtain ⟨B, hB⟩ := exists_abs_centredVirtualSum_le F
  refine Environment.integrable_of_abs_le_on_typeBox _
    ((measurable_centredVirtualSum F).pow_const 2) (B := B ^ 2) fun θ hθ => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB θ hθ) 2

/-- A measurable provision rule times the centred sum is integrable for the prior. -/
theorem integrable_coe_mul_centredVirtualSum {ρ : (ι → ℝ) → unitInterval} (hρ : Measurable ρ) :
    Integrable (fun θ => (ρ θ : ℝ) * centredVirtualSum F θ) (env F).prior := by
  obtain ⟨B, hB⟩ := exists_abs_centredVirtualSum_le F
  exact integrable_coe_mul F hρ (measurable_centredVirtualSum F) hB

/-- **The second moment of the centred sum** is the sum of the variances of the virtual
values: the values are independent and each centred virtual value has mean zero.

Proof sketch. The prior is `Measure.pi fun i => (F i).law` (`prior_eq`, `rfl`).  Apply
`MeasureTheory.integral_sq_sum_comp_eval_pi` to `X i v = (F i).virtualValue 1 v - (F i).lo`
with `(F i).memLp_virtualValue_one_sub_lo` and `(F i).integral_virtualValue_one_sub_lo`, then
`Finset.sum_congr` with `(F i).variance_virtualValue_one`. -/
theorem integral_sq_centredVirtualSum :
    ∫ θ, centredVirtualSum F θ ^ 2 ∂(env F).prior =
      ∑ i, Var[(F i).virtualValue 1; (F i).law] := by
  rw [prior_eq]
  have h := MeasureTheory.integral_sq_sum_comp_eval_pi (μ := fun i => (F i).law)
    (X := fun i v => (F i).virtualValue 1 v - (F i).lo)
    (fun i => (F i).memLp_virtualValue_one_sub_lo) (fun i => (F i).integral_virtualValue_one_sub_lo)
  simp only [centredVirtualSum_def]
  rw [h]
  exact Finset.sum_congr rfl fun i _ => ((F i).variance_virtualValue_one).symm

variable {ρ : (ι → ℝ) → unitInterval}

/-- **The virtual surplus, centred.**  Each agent contributes the lowest value whenever the
good is provided; the rest is the expectation of the provision rule times the centred sum.

Proof sketch. Unfold `virtualSurplus` and `provisionProb`; rewrite the integrand with
`sum_virtualValue_eq` and `mul_add`, split with `integral_add`
(`(integrable_coe F hρ).mul_const _`, `integrable_coe_mul_centredVirtualSum F hρ`), and pull
the constant out with `integral_mul_const` and `mul_comm`. -/
theorem virtualSurplus_eq_add (hρ : Measurable ρ) :
    virtualSurplus F ρ =
      (∑ i, (F i).lo) * provisionProb F ρ +
        ∫ θ, (ρ θ : ℝ) * centredVirtualSum F θ ∂(env F).prior := by
  have hint : ∀ θ, (ρ θ : ℝ) * ∑ i, (F i).virtualValue 1 (θ i) =
      (ρ θ : ℝ) * (∑ i, (F i).lo) + (ρ θ : ℝ) * centredVirtualSum F θ := fun θ => by
    rw [sum_virtualValue_eq, mul_add]
  rw [virtualSurplus_def, provisionProb_def]
  simp_rw [hint]
  rw [integral_add ((integrable_coe F hρ).mul_const _) (integrable_coe_mul_centredVirtualSum F hρ),
    integral_mul_const, mul_comm]

/-- **The Cauchy-Schwarz bound on what a provision rule collects above the lowest values**:
`E[ρ θ * Z θ] ^ 2 ≤ E[ρ] * ∑ i, Var[ψ i]`.

Proof sketch. `MeasureTheory.sq_integral_mul_le_integral_mul_integral_sq` with the weight
`fun θ => (ρ θ : ℝ)` (`(ρ θ).2.1`, `(ρ θ).2.2`, `integrable_coe F hρ`,
`integrable_sq_centredVirtualSum F`, `integrable_coe_mul_centredVirtualSum F hρ`), then
`integral_sq_centredVirtualSum`; `provisionProb` unfolds by `rfl`. -/
theorem sq_integral_coe_mul_centredVirtualSum_le (hρ : Measurable ρ) :
    (∫ θ, (ρ θ : ℝ) * centredVirtualSum F θ ∂(env F).prior) ^ 2 ≤
      provisionProb F ρ * ∑ i, Var[(F i).virtualValue 1; (F i).law] := by
  rw [← integral_sq_centredVirtualSum F, provisionProb_def]
  exact MeasureTheory.sq_integral_mul_le_integral_mul_integral_sq (fun θ => (ρ θ).2.1)
    (fun θ => (ρ θ).2.2) (integrable_coe F hρ) (integrable_sq_centredVirtualSum F)
    (integrable_coe_mul_centredVirtualSum F hρ)

end PublicGood

end Auctions
