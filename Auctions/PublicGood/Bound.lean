/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.PublicGood.Centred
import Auctions.PublicGood.Revenue

/-!
# The free-rider bound on the provision of a public good

Let a public good cost `C`, with `C` larger than the sum `∑ i, (F i).lo` of the lowest values
of the agents.  Every incentive compatible and individually rational mechanism whose expected
payments cover the expected cost provides the good with probability at most

`(∑ i, Var[ψ i]) / (C - ∑ i, (F i).lo) ^ 2`,

where `ψ i` is the virtual value of agent `i` (`provisionProb_le`).  With `n` agents whose
values have the same distribution `F` and a cost of `c` per agent, `c > F.lo`, the bound is
`Var[ψ] / (n * (c - F.lo) ^ 2)` (`provisionProb_le_perCapita`): it is of order `1 / n`, whatever
the mechanism.  This is a quantitative form of the first part of Theorem 2 of Mailath and
Postlewaite (1990, p. 357), which states no rate; their Appendix 1 (p. 363) gives the rate
`n ^ (-1/4)` under other hypotheses (no densities, values in a common bounded interval, a gap
over quantiles).  The rate `1 / n` comes from the second-moment argument below.  The
distributions may differ: if the variances are at most `V` and
the cost exceeds the sum of the lowest values by `δ` per agent, the bound is
`V / (card ι * δ ^ 2)` (`provisionProb_le_of_variance_le`).

Proof.  By the revenue identity, the budget constraint gives `C * P ≤ virtualSurplus F ρ`,
with `P` the provision probability.  Centring the virtual values at their means turns this
into `D * P ≤ E[ρ θ * Z θ]` with `D = C - ∑ i, (F i).lo > 0` and `Z` the centred sum.
Pointwise `2 * D * ρ * Z ≤ D ^ 2 * ρ + Z ^ 2` because `ρ ^ 2 ≤ ρ`, so
`2 * D ^ 2 * P ≤ D ^ 2 * P + E[Z ^ 2]`, and `E[Z ^ 2] = ∑ i, Var[ψ i]` by independence.

The hypothesis on the cost cannot be dropped
(`exists_isBIC_isIR_coversCost_provisionProb_eq_one`), and the per-capita bound needs `0 < n`:
with no agents and no cost the good can be provided for free.
-/

open MeasureTheory Function Set
open scoped ProbabilityTheory

namespace Auctions

namespace PublicGood

section General

variable {ι : Type*} [Fintype ι] {F : ι → ValueDistribution} {ρ : (ι → ℝ) → unitInterval}
  {C : ℝ}

/-- If the expected virtual surplus covers the expected cost, then the cost in excess of the
lowest values is covered by the expectation of the provision rule times the centred sum. -/
theorem sub_mul_provisionProb_le (hρ : Measurable ρ)
    (h : C * provisionProb F ρ ≤ virtualSurplus F ρ) :
    (C - ∑ i, (F i).lo) * provisionProb F ρ ≤
      ∫ θ, (ρ θ : ℝ) * centredVirtualSum F θ ∂(env F).prior := by
  have h1 := virtualSurplus_eq_add F hρ
  rw [sub_mul]
  linarith

/-- **The bound for a provision rule.**  A measurable provision rule whose expected virtual
surplus covers the expected cost `C * P`, with `C` larger than the sum of the lowest values,
has provision probability at most `(∑ i, Var[ψ i]) / (C - ∑ i, (F i).lo) ^ 2`.

Proof sketch. `MeasureTheory.integral_le_integral_sq_div_sq` with `D = C - ∑ i, (F i).lo`
(`sub_pos.2 hC`), the weight `fun θ => (ρ θ : ℝ)` (`(ρ θ).2.1`, `(ρ θ).2.2`,
`integrable_coe F hρ`), `Z = centredVirtualSum F` (`integrable_sq_centredVirtualSum F`,
`integrable_coe_mul_centredVirtualSum F hρ`) and `sub_mul_provisionProb_le hρ h`; then rewrite
the second moment with `integral_sq_centredVirtualSum F`. -/
theorem provisionProb_le_of_le_virtualSurplus (hρ : Measurable ρ) (hC : ∑ i, (F i).lo < C)
    (h : C * provisionProb F ρ ≤ virtualSurplus F ρ) :
    provisionProb F ρ ≤
      (∑ i, Var[(F i).virtualValue 1; (F i).law]) / (C - ∑ i, (F i).lo) ^ 2 := by
  have hD : 0 < C - ∑ i, (F i).lo := sub_pos.2 hC
  have key := MeasureTheory.integral_le_integral_sq_div_sq (μ := (env F).prior)
    (ρ := fun θ => (ρ θ : ℝ)) (Z := centredVirtualSum F) hD (fun θ => (ρ θ).2.1)
    (fun θ => (ρ θ).2.2) (integrable_coe F hρ) (integrable_sq_centredVirtualSum F)
    (integrable_coe_mul_centredVirtualSum F hρ) (sub_mul_provisionProb_le hρ h)
  rw [integral_sq_centredVirtualSum F] at key
  exact key

variable [DecidableEq ι] {M : Mechanism (env F)}

/-- The bound, using individual rationality of the lowest types only. -/
theorem provisionProb_le_of_nonneg (hBIC : M.IsBIC)
    (hlo : ∀ i, 0 ≤ M.truthfulUtility i (F i).lo) (hcost : CoversCost M C)
    (hC : ∑ i, (F i).lo < C) :
    provisionProb F M.alloc ≤
      (∑ i, Var[(F i).virtualValue 1; (F i).law]) / (C - ∑ i, (F i).lo) ^ 2 :=
  provisionProb_le_of_le_virtualSurplus M.measurable_alloc hC
    (hcost.trans (sum_expectedPayment_le_virtualSurplus_of_nonneg hBIC hlo))

/-- **Headline.** The free-rider bound for a public good of cost `C`.  If `C` exceeds the sum
of the lowest values, every incentive compatible, individually rational mechanism whose
expected payments cover the expected cost provides the good with probability at most
`(∑ i, Var[ψ i]) / (C - ∑ i, (F i).lo) ^ 2`, where `ψ i v = v - (1 - F i v) / f i v`. -/
theorem provisionProb_le (hBIC : M.IsBIC) (hIR : M.IsIR) (hcost : CoversCost M C)
    (hC : ∑ i, (F i).lo < C) :
    provisionProb F M.alloc ≤
      (∑ i, Var[(F i).virtualValue 1; (F i).law]) / (C - ∑ i, (F i).lo) ^ 2 :=
  provisionProb_le_of_nonneg hBIC (fun i => hIR i _ ((env F).lo_mem_typeSet i)) hcost hC

/-- The free-rider bound for agents with different distributions, in terms of the number of
agents.  If the virtual value of every agent has variance at most `V` and the cost exceeds the
sum of the lowest values by at least `δ > 0` per agent, then every incentive compatible,
individually rational mechanism whose expected payments cover the expected cost provides the
good with probability at most `V / (card ι * δ ^ 2)`.

Proof sketch. Write `N = Fintype.card ι > 0` (`Fintype.card_pos`) and
`D = C - ∑ i, (F i).lo ≥ N * δ > 0`.  By `provisionProb_le` (with `sub_pos.1`), the left side
is at most `(∑ i, Var[ψ i]) / D ^ 2`.  The sum is nonnegative (`Finset.sum_nonneg`,
`ProbabilityTheory.variance_nonneg`) and at most `N * V` (`Finset.sum_le_card_nsmul`,
`nsmul_eq_mul`), and `(N * δ) ^ 2 ≤ D ^ 2` (`pow_le_pow_left₀`), so
`div_le_div_of_nonneg_left` and `div_le_div_of_nonneg_right` give the bound
`N * V / (N * δ) ^ 2`, which equals `V / (N * δ ^ 2)` (`field_simp`). -/
theorem provisionProb_le_of_variance_le [Nonempty ι] {V δ : ℝ} (hBIC : M.IsBIC)
    (hIR : M.IsIR) (hcost : CoversCost M C)
    (hV : ∀ i, Var[(F i).virtualValue 1; (F i).law] ≤ V) (hδ : 0 < δ)
    (hgap : Fintype.card ι * δ ≤ C - ∑ i, (F i).lo) :
    provisionProb F M.alloc ≤ V / (Fintype.card ι * δ ^ 2) := by
  have hN : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hD : 0 < C - ∑ i, (F i).lo := lt_of_lt_of_le (mul_pos hN hδ) hgap
  have hS0 : 0 ≤ ∑ i, Var[(F i).virtualValue 1; (F i).law] :=
    Finset.sum_nonneg fun i _ => ProbabilityTheory.variance_nonneg _ _
  have hSV : ∑ i, Var[(F i).virtualValue 1; (F i).law] ≤ Fintype.card ι * V := by
    have := Finset.sum_le_card_nsmul Finset.univ _ V fun i _ => hV i
    simpa [nsmul_eq_mul] using this
  have hsq : (Fintype.card ι * δ) ^ 2 ≤ (C - ∑ i, (F i).lo) ^ 2 :=
    pow_le_pow_left₀ (mul_pos hN hδ).le hgap 2
  calc provisionProb F M.alloc
      ≤ (∑ i, Var[(F i).virtualValue 1; (F i).law]) / (C - ∑ i, (F i).lo) ^ 2 :=
        provisionProb_le hBIC hIR hcost (sub_pos.1 hD)
    _ ≤ (∑ i, Var[(F i).virtualValue 1; (F i).law]) / (Fintype.card ι * δ) ^ 2 :=
        div_le_div_of_nonneg_left hS0 (by positivity) hsq
    _ ≤ Fintype.card ι * V / (Fintype.card ι * δ) ^ 2 :=
        div_le_div_of_nonneg_right hSV (by positivity)
    _ = V / (Fintype.card ι * δ ^ 2) := by
        field_simp

end General

section Iid

variable {n : ℕ} {F : ValueDistribution} {M : Mechanism (env fun _ : Fin n => F)} {C c : ℝ}

/-- The free-rider bound for `n` agents with identically distributed values and a good of
cost `C > n * F.lo`.  No assumption on `n`.

Proof sketch. `provisionProb_le hBIC hIR hcost` for the constant family; both sums are sums of
a constant over `Fin n`: `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`,
`nsmul_eq_mul` (`simp` closes the rewriting; the hypothesis `hC` is rewritten the same
way). -/
theorem provisionProb_le_iid (hBIC : M.IsBIC) (hIR : M.IsIR) (hcost : CoversCost M C)
    (hC : n * F.lo < C) :
    provisionProb (fun _ : Fin n => F) M.alloc ≤
      n * Var[F.virtualValue 1; F.law] / (C - n * F.lo) ^ 2 := by
  have h := provisionProb_le hBIC hIR hcost (C := C) (by simpa using hC)
  simpa using h

/-- **Headline.** The free-rider bound with a per-capita cost.  With `n ≥ 1` agents whose
values have the distribution `F`, and a public good that costs `c > F.lo` per agent, every
incentive compatible, individually rational mechanism whose expected payments cover the
expected cost provides the good with probability at most `Var[ψ] / (n * (c - F.lo) ^ 2)`.

The hypothesis `0 < n` is needed: with no agents the constraints are vacuous, while the right
side is `0` by the convention `x / 0 = 0`.

Proof sketch. `provisionProb_le_iid hBIC hIR hcost` with `C = n * c`; the hypothesis is
`mul_lt_mul_of_pos_left hc (Nat.cast_pos.2 hn)`.  Then
`n * V / (n * c - n * F.lo) ^ 2 = V / (n * (c - F.lo) ^ 2)`: `← mul_sub`, `mul_pow` and
`field_simp` with `(Nat.cast_pos.2 hn).ne'` and `(sub_pos.2 hc).ne'` (`le_of_le_of_eq`). -/
theorem provisionProb_le_perCapita (hBIC : M.IsBIC) (hIR : M.IsIR) (hn : 0 < n)
    (hc : F.lo < c) (hcost : CoversCost M (n * c)) :
    provisionProb (fun _ : Fin n => F) M.alloc ≤
      Var[F.virtualValue 1; F.law] / (n * (c - F.lo) ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := provisionProb_le_iid hBIC hIR hcost (mul_lt_mul_of_pos_left hc hn')
  refine h.trans_eq ?_
  have hc' : c - F.lo ≠ 0 := (sub_pos.2 hc).ne'
  rw [← mul_sub, mul_pow]
  field_simp

end Iid

end PublicGood

end Auctions
