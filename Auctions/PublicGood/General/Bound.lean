/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.SecondMoment
import Auctions.PublicGood.General.Revenue

/-!
# The free-rider bound for hazard-law values

This file repeats `Auctions.PublicGood.Centred` and `Auctions.PublicGood.Bound` for values whose
laws are hazard laws (`Auctions.HazardLaw`), for example laws with a measurable density that is
bounded below by a positive constant but need not be continuous
(`Auctions.LowerBoundedDensity`).

Let a public good cost `C`, with `C` larger than the sum `∑ i, (H i).lo` of the lowest values.
Every incentive compatible and individually rational mechanism whose expected payments cover
the expected cost provides the good with probability at most

`(∑ i, Var[ψ i]) / (C - ∑ i, (H i).lo) ^ 2`,

where `ψ i v = v - h i v` is the virtual value of agent `i` (`General.provisionProb_le`).  With
`n ≥ 1` agents whose values have the same law and a cost of `c > lo` per agent, the bound is
`Var[ψ] / (n * (c - lo) ^ 2)` (`General.provisionProb_le_perCapita`).

The proof is the one of `Auctions.PublicGood.Bound`.  The virtual value has mean `lo`
(`HazardLaw.integral_virtualValue`), so the sum of the virtual values is
`∑ i, (H i).lo + Z θ`, with `Z` a sum of independent square integrable variables with mean zero
(`General.centredVirtualSum`), whose second moment is the sum of the variances
(`General.integral_sq_centredVirtualSum`).  The budget constraint and the revenue identity give
`D * P ≤ E[ρ θ * Z θ]` with `D = C - ∑ i, (H i).lo`, and
`MeasureTheory.integral_le_integral_sq_div_sq` gives `P ≤ E[Z ^ 2] / D ^ 2`.  The only change
is that the virtual values are square integrable rather than bounded.
-/

open MeasureTheory Function Set
open scoped ProbabilityTheory

namespace Auctions

namespace PublicGood

namespace General

section Centred

variable {ι : Type*} [Fintype ι] (H : ι → HazardLaw)

/-- The sum over the agents of the virtual values, each centred at its mean, the lowest value
of the agent. -/
noncomputable def centredVirtualSum (θ : ι → ℝ) : ℝ :=
  ∑ i, ((H i).virtualValue (θ i) - (H i).lo)

/-- The centred sum unfolds to its definition. -/
theorem centredVirtualSum_def (θ : ι → ℝ) :
    centredVirtualSum H θ = ∑ i, ((H i).virtualValue (θ i) - (H i).lo) :=
  rfl

/-- The sum of the virtual values is the sum of the lowest values plus the centred sum. -/
theorem sum_virtualValue_eq (θ : ι → ℝ) :
    ∑ i, (H i).virtualValue (θ i) = ∑ i, (H i).lo + centredVirtualSum H θ := by
  simp [centredVirtualSum, Finset.sum_sub_distrib]

/-- The centred sum of virtual values is square integrable for the prior. -/
theorem memLp_centredVirtualSum : MemLp (centredVirtualSum H) 2 (env H).prior :=
  memLp_sum_comp_eval_pi (μ := fun i => (H i).law)
    (X := fun i v => (H i).virtualValue v - (H i).lo) fun i => (H i).memLp_virtualValue_sub_lo

/-- The square of the centred sum is integrable for the prior. -/
theorem integrable_sq_centredVirtualSum :
    Integrable (fun θ => centredVirtualSum H θ ^ 2) (env H).prior :=
  (memLp_centredVirtualSum H).integrable_sq

/-- A measurable provision rule times the centred sum is integrable for the prior. -/
theorem integrable_coe_mul_centredVirtualSum {ρ : (ι → ℝ) → unitInterval} (hρ : Measurable ρ) :
    Integrable (fun θ => (ρ θ : ℝ) * centredVirtualSum H θ) (env H).prior :=
  ((memLp_centredVirtualSum H).integrable one_le_two).bdd_mul
    (measurable_subtype_coe.comp hρ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ρ θ).2.1]; exact (ρ θ).2.2)

/-- **The second moment of the centred sum** is the sum of the variances of the virtual
values: the values are independent and each centred virtual value has mean zero. -/
theorem integral_sq_centredVirtualSum :
    ∫ θ, centredVirtualSum H θ ^ 2 ∂(env H).prior = ∑ i, Var[(H i).virtualValue; (H i).law] := by
  rw [prior_eq]
  have h := MeasureTheory.integral_sq_sum_comp_eval_pi (μ := fun i => (H i).law)
    (X := fun i v => (H i).virtualValue v - (H i).lo)
    (fun i => (H i).memLp_virtualValue_sub_lo) (fun i => (H i).integral_virtualValue_sub_lo)
  simp only [centredVirtualSum_def]
  rw [h]
  exact Finset.sum_congr rfl fun i _ => ((H i).variance_virtualValue).symm

variable {H}

/-- The expected virtual surplus of a measurable provision rule is the sum of the lowest values
times the provision probability, plus the expectation of the rule times the centred sum. -/
theorem virtualSurplus_eq_add {ρ : (ι → ℝ) → unitInterval} (hρ : Measurable ρ) :
    virtualSurplus H ρ =
      (∑ i, (H i).lo) * provisionProb H ρ +
        ∫ θ, (ρ θ : ℝ) * centredVirtualSum H θ ∂(env H).prior := by
  have hint : ∀ θ, (ρ θ : ℝ) * ∑ i, (H i).virtualValue (θ i) =
      (ρ θ : ℝ) * (∑ i, (H i).lo) + (ρ θ : ℝ) * centredVirtualSum H θ := fun θ => by
    rw [sum_virtualValue_eq, mul_add]
  rw [virtualSurplus_def, provisionProb_def]
  simp_rw [hint]
  rw [integral_add ((integrable_coe hρ).mul_const _)
    (integrable_coe_mul_centredVirtualSum H hρ), integral_mul_const, mul_comm]

end Centred

section Bound

variable {ι : Type*} [Fintype ι] {H : ι → HazardLaw} {ρ : (ι → ℝ) → unitInterval} {C : ℝ}

/-- If the expected virtual surplus covers the expected cost, then the cost in excess of the
lowest values is covered by the expectation of the provision rule times the centred sum. -/
theorem sub_mul_provisionProb_le (hρ : Measurable ρ)
    (h : C * provisionProb H ρ ≤ virtualSurplus H ρ) :
    (C - ∑ i, (H i).lo) * provisionProb H ρ ≤
      ∫ θ, (ρ θ : ℝ) * centredVirtualSum H θ ∂(env H).prior := by
  have h1 := virtualSurplus_eq_add (H := H) hρ
  rw [sub_mul]
  linarith

/-- **The bound for a provision rule.**  A measurable provision rule whose expected virtual
surplus covers the expected cost `C * P`, with `C` larger than the sum of the lowest values,
has provision probability at most `(∑ i, Var[ψ i]) / (C - ∑ i, (H i).lo) ^ 2`. -/
theorem provisionProb_le_of_le_virtualSurplus (hρ : Measurable ρ) (hC : ∑ i, (H i).lo < C)
    (h : C * provisionProb H ρ ≤ virtualSurplus H ρ) :
    provisionProb H ρ ≤
      (∑ i, Var[(H i).virtualValue; (H i).law]) / (C - ∑ i, (H i).lo) ^ 2 := by
  have hD : 0 < C - ∑ i, (H i).lo := sub_pos.2 hC
  have key := MeasureTheory.integral_le_integral_sq_div_sq (μ := (env H).prior)
    (ρ := fun θ => (ρ θ : ℝ)) (Z := centredVirtualSum H) hD (fun θ => (ρ θ).2.1)
    (fun θ => (ρ θ).2.2) (integrable_coe hρ) (integrable_sq_centredVirtualSum H)
    (integrable_coe_mul_centredVirtualSum H hρ) (sub_mul_provisionProb_le hρ h)
  rw [integral_sq_centredVirtualSum H] at key
  exact key

variable [DecidableEq ι] {M : Mechanism (env H)}

/-- The bound, using individual rationality of the lowest types only. -/
theorem provisionProb_le_of_nonneg (hBIC : M.IsBIC)
    (hlo : ∀ i, 0 ≤ M.truthfulUtility i (H i).lo) (hcost : CoversCost M C)
    (hC : ∑ i, (H i).lo < C) :
    provisionProb H M.alloc ≤
      (∑ i, Var[(H i).virtualValue; (H i).law]) / (C - ∑ i, (H i).lo) ^ 2 :=
  provisionProb_le_of_le_virtualSurplus M.measurable_alloc hC
    (hcost.trans (sum_expectedPayment_le_virtualSurplus_of_nonneg hBIC hlo))

/-- **Headline.** The free-rider bound for a public good of cost `C`, for hazard-law values.
Let the values be independent with laws `(H i).law` on `[(H i).lo, (H i).hi]` and hazard terms
`h i` (`Auctions.HazardLaw`; for instance laws with a measurable density bounded below by a
positive constant, `Auctions.LowerBoundedDensity`, not necessarily continuous).  If `C` exceeds
the sum of the lowest values, every incentive compatible, individually rational mechanism whose
expected payments cover the expected cost provides the good with probability at most
`(∑ i, Var[ψ i]) / (C - ∑ i, (H i).lo) ^ 2`, where `ψ i v = v - h i v`. -/
theorem provisionProb_le (hBIC : M.IsBIC) (hIR : M.IsIR) (hcost : CoversCost M C)
    (hC : ∑ i, (H i).lo < C) :
    provisionProb H M.alloc ≤
      (∑ i, Var[(H i).virtualValue; (H i).law]) / (C - ∑ i, (H i).lo) ^ 2 :=
  provisionProb_le_of_nonneg hBIC (fun i => hIR i _ ((env H).lo_mem_typeSet i)) hcost hC

/-- The free-rider bound for hazard-law values in terms of the number of agents.  If the
virtual value of every agent has variance at most `V` and the cost exceeds the sum of the
lowest values by at least `δ > 0` per agent, then every incentive compatible, individually
rational mechanism whose expected payments cover the expected cost provides the good with
probability at most `V / (card ι * δ ^ 2)`. -/
theorem provisionProb_le_of_variance_le [Nonempty ι] {V δ : ℝ} (hBIC : M.IsBIC)
    (hIR : M.IsIR) (hcost : CoversCost M C)
    (hV : ∀ i, Var[(H i).virtualValue; (H i).law] ≤ V) (hδ : 0 < δ)
    (hgap : Fintype.card ι * δ ≤ C - ∑ i, (H i).lo) :
    provisionProb H M.alloc ≤ V / (Fintype.card ι * δ ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hD : 0 < C - ∑ i, (H i).lo := lt_of_lt_of_le (mul_pos hN hδ) hgap
  have hS0 : 0 ≤ ∑ i, Var[(H i).virtualValue; (H i).law] :=
    Finset.sum_nonneg fun i _ => ProbabilityTheory.variance_nonneg _ _
  have hSV : ∑ i, Var[(H i).virtualValue; (H i).law] ≤ Fintype.card ι * V := by
    have := Finset.sum_le_card_nsmul Finset.univ _ V fun i _ => hV i
    simpa [nsmul_eq_mul] using this
  have hsq : (Fintype.card ι * δ) ^ 2 ≤ (C - ∑ i, (H i).lo) ^ 2 :=
    pow_le_pow_left₀ (mul_pos hN hδ).le hgap 2
  calc provisionProb H M.alloc
      ≤ (∑ i, Var[(H i).virtualValue; (H i).law]) / (C - ∑ i, (H i).lo) ^ 2 :=
        provisionProb_le hBIC hIR hcost (sub_pos.1 hD)
    _ ≤ (∑ i, Var[(H i).virtualValue; (H i).law]) / (Fintype.card ι * δ) ^ 2 :=
        div_le_div_of_nonneg_left hS0 (by positivity) hsq
    _ ≤ Fintype.card ι * V / (Fintype.card ι * δ) ^ 2 :=
        div_le_div_of_nonneg_right hSV (by positivity)
    _ = V / (Fintype.card ι * δ ^ 2) := by
        field_simp

end Bound

section Iid

variable {n : ℕ} {H : HazardLaw} {M : Mechanism (env fun _ : Fin n => H)} {C c : ℝ}

/-- The free-rider bound for `n` agents whose values have the same hazard law and a good of
cost `C > n * H.lo`.  No assumption on `n`. -/
theorem provisionProb_le_iid (hBIC : M.IsBIC) (hIR : M.IsIR) (hcost : CoversCost M C)
    (hC : n * H.lo < C) :
    provisionProb (fun _ : Fin n => H) M.alloc ≤
      n * Var[H.virtualValue; H.law] / (C - n * H.lo) ^ 2 := by
  have h := provisionProb_le hBIC hIR hcost (C := C) (by simpa using hC)
  simpa using h

/-- **Headline.** The free-rider bound with a per-capita cost, for hazard-law values.  With
`n ≥ 1` agents whose values are independent with the same hazard law `H` (for instance a law
with a measurable density bounded below by a positive constant, not necessarily continuous),
and a public good that costs `c > H.lo` per agent, every incentive compatible, individually
rational mechanism whose expected payments cover the expected cost provides the good with
probability at most `Var[ψ] / (n * (c - H.lo) ^ 2)`, where `ψ v = v - h v`. -/
theorem provisionProb_le_perCapita (hBIC : M.IsBIC) (hIR : M.IsIR) (hn : 0 < n)
    (hc : H.lo < c) (hcost : CoversCost M (n * c)) :
    provisionProb (fun _ : Fin n => H) M.alloc ≤
      Var[H.virtualValue; H.law] / (n * (c - H.lo) ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := provisionProb_le_iid hBIC hIR hcost (mul_lt_mul_of_pos_left hc hn')
  refine h.trans_eq ?_
  have hc' : c - H.lo ≠ 0 := (sub_pos.2 hc).ne'
  rw [← mul_sub, mul_pow]
  field_simp

end Iid

end General

end PublicGood

end Auctions
