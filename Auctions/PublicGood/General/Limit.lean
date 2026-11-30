/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.PublicGood.General.Bound
import Auctions.PublicGood.General.LowerBoundedLaw

/-!
# The free-rider theorem for hazard-law values, densities bounded below, and laws with atoms

This file repeats `Auctions.PublicGood.Limit` and the limit theorems of
`Auctions.PublicGood.MailathPostlewaite` for values whose laws are hazard laws
(`Auctions.HazardLaw`): laws with a measurable density that is bounded below by a positive
constant on its interval (`Auctions.LowerBoundedDensity`), and more generally laws that dominate
a positive multiple of Lebesgue measure on their interval (`Auctions.LowerBoundedLaw`), which
may have atoms.  The densities need not be continuous, as in Theorem 2 of Mailath and
Postlewaite, *Asymmetric information bargaining problems with many agents* (1990, p. 357).

## Main definitions

* `General.maxProvisionProb H C`: the supremum of the provision probability over the incentive
  compatible, individually rational mechanisms whose expected payments cover the cost `C`.

## Main statements

* `General.tendsto_provisionProb_zero_of_variance_le`: if the variances of the virtual values
  are at most `V` and, for large `n`, the cost `C n` exceeds the sum of the lowest values by at
  least `n * δ` with `δ > 0`, the provision probability of every sequence of incentive
  compatible, individually rational mechanisms that cover the cost tends to zero; the same for
  the supremum, `General.tendsto_maxProvisionProb_zero_of_variance_le`.
* `General.tendsto_provisionProb_zero`: the identically distributed case with a cost `c > lo`
  per agent.
* `General.tendsto_maxProvisionProb_zero_of_le_pdf`: the supremum tends to zero for densities
  bounded below by a common `κ > 0`, not necessarily continuous, and a cost that exceeds the
  sum of the lowest values by at least `n * ε`.
* `General.tendsto_maxProvisionProb_zero_of_smul_volume_le`: the same for laws that dominate
  `κ` times Lebesgue measure on their intervals, atoms allowed.
-/

open MeasureTheory Filter Topology Set
open scoped ProbabilityTheory NNReal

namespace Auctions

namespace PublicGood

namespace General

section Heterogeneous

variable {H : ∀ n : ℕ, Fin n → HazardLaw} {M : ∀ n : ℕ, Mechanism (env (H n))}
  {C : ℕ → ℝ} {V δ : ℝ}

/-- The provision probability tends to zero along a sequence of economies in which, for large
`n`, the mechanism is incentive compatible, individually rational and covers the cost `C n`,
the variances of the virtual values are at most `V`, and the cost exceeds the sum of the
lowest values by at least `n * δ`. -/
theorem tendsto_provisionProb_zero_of_variance_le_of_eventually (hδ : 0 < δ)
    (h : ∀ᶠ n : ℕ in atTop, (M n).IsBIC ∧ (M n).IsIR ∧ CoversCost (M n) (C n))
    (hV : ∀ᶠ n : ℕ in atTop, ∀ i, Var[(H n i).virtualValue; (H n i).law] ≤ V)
    (hgap : ∀ᶠ n : ℕ in atTop, n * δ ≤ C n - ∑ i, (H n i).lo) :
    Tendsto (fun n : ℕ => provisionProb (H n) (M n).alloc) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => provisionProb_nonneg _ _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (V / δ ^ 2))
  filter_upwards [h, hV, hgap, eventually_gt_atTop 0] with n ⟨hBIC, hIR, hcost⟩ hVn hgapn hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb := provisionProb_le_of_variance_le hBIC hIR hcost hVn hδ
    (by rwa [Fintype.card_fin])
  rwa [Fintype.card_fin, ← div_div, div_right_comm] at hb

/-- The free-rider theorem for hazard-law values with different laws.  For each `n` let the
values of the `n` agents be independent with hazard laws `H n i` whose virtual values have
variance at most `V`, and let the public good cost `C n`, where for large `n` the cost exceeds
the sum of the lowest values by at least `n * δ`, with `δ > 0`.  For any sequence of incentive
compatible, individually rational mechanisms whose expected payments cover the expected cost,
the probability that the good is provided tends to zero as `n` tends to infinity. -/
theorem tendsto_provisionProb_zero_of_variance_le (hδ : 0 < δ) (hBIC : ∀ n, (M n).IsBIC)
    (hIR : ∀ n, (M n).IsIR) (hcost : ∀ n, CoversCost (M n) (C n))
    (hV : ∀ n i, Var[(H n i).virtualValue; (H n i).law] ≤ V)
    (hgap : ∀ᶠ n : ℕ in atTop, n * δ ≤ C n - ∑ i, (H n i).lo) :
    Tendsto (fun n : ℕ => provisionProb (H n) (M n).alloc) atTop (𝓝 0) :=
  tendsto_provisionProb_zero_of_variance_le_of_eventually hδ
    (Eventually.of_forall fun n => ⟨hBIC n, hIR n, hcost n⟩) (Eventually.of_forall hV) hgap

end Heterogeneous

section Iid

variable {H : HazardLaw} {c : ℝ} {M : ∀ n : ℕ, Mechanism (env fun _ : Fin n => H)}

/-- **Headline.** The free-rider theorem for identically distributed hazard-law values.  Let
the values of the agents be independent with the same hazard law `H` (for instance a law with
a measurable density bounded below by a positive constant, not necessarily continuous), and
let a public good cost `c > H.lo` per agent.  For any sequence of incentive compatible,
individually rational mechanisms, one for each number `n` of agents, whose expected payments
cover the expected cost `n * c`, the probability that the good is provided tends to zero as
`n` tends to infinity. -/
theorem tendsto_provisionProb_zero (hc : H.lo < c) (hBIC : ∀ n, (M n).IsBIC)
    (hIR : ∀ n, (M n).IsIR) (hcost : ∀ n : ℕ, CoversCost (M n) (n * c)) :
    Tendsto (fun n : ℕ => provisionProb (fun _ : Fin n => H) (M n).alloc) atTop (𝓝 0) :=
  tendsto_provisionProb_zero_of_variance_le (H := fun _ _ => H) (C := fun n => n * c)
    (sub_pos.2 hc) hBIC hIR hcost (fun _ _ => le_rfl)
    (Eventually.of_forall fun n => by simp [mul_sub])

end Iid

section Max

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (H : ι → HazardLaw) (C : ℝ)

/-- The provision probabilities that can be achieved when the good costs `C` and the values
have the hazard laws `H i`: those of the incentive compatible, individually rational mechanisms
whose expected payments cover the expected cost. -/
def feasibleProvisionProbs : Set ℝ :=
  {p | ∃ M : Mechanism (env H), M.IsBIC ∧ M.IsIR ∧ CoversCost M C ∧ provisionProb H M.alloc = p}

/-- The maximum probability that the public good is provided when it costs `C` and the values
have the hazard laws `H i`: the supremum of the provision probability over the incentive
compatible, individually rational mechanisms whose expected payments cover the expected cost
(the analogue of `r(n)` in Theorem 2 of Mailath and Postlewaite, over a class of mechanisms
that contains theirs, as for `Auctions.PublicGood.maxProvisionProb`).  The supremum of the
empty set of reals is `0` by convention; the statements below do not need the set to be
nonempty. -/
noncomputable def maxProvisionProb : ℝ :=
  sSup (feasibleProvisionProbs H C)

variable {H C}

/-- The maximum provision probability is nonnegative. -/
theorem maxProvisionProb_nonneg : 0 ≤ maxProvisionProb H C :=
  Real.sSup_nonneg (by rintro _ ⟨M, -, -, -, rfl⟩; exact provisionProb_nonneg _ _)

/-- A nonnegative bound valid for every feasible mechanism bounds the maximum provision
probability. -/
theorem maxProvisionProb_le {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ M : Mechanism (env H), M.IsBIC → M.IsIR → CoversCost M C →
      provisionProb H M.alloc ≤ b) :
    maxProvisionProb H C ≤ b :=
  Real.sSup_le (by rintro _ ⟨M, hBIC, hIR, hcost, rfl⟩; exact h M hBIC hIR hcost) hb

/-- The provision probability of a feasible mechanism is at most the maximum. -/
theorem le_maxProvisionProb {M : Mechanism (env H)} (hBIC : M.IsBIC) (hIR : M.IsIR)
    (hcost : CoversCost M C) : provisionProb H M.alloc ≤ maxProvisionProb H C := by
  refine le_csSup ⟨1, ?_⟩ ⟨M, hBIC, hIR, hcost, rfl⟩
  rintro _ ⟨M', -, -, -, rfl⟩
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun θ => (M'.alloc θ).2.1)
    (integrable_const 1) (Filter.Eventually.of_forall fun θ => (M'.alloc θ).2.2)).trans_eq
    (by simp)

/-- If the variances of the virtual values are at most `V` and the cost exceeds the sum of the
lowest values by at least `card ι * δ`, `δ > 0`, the maximum provision probability is at most
`V / (card ι * δ ^ 2)`. -/
theorem maxProvisionProb_le_of_variance_le [Nonempty ι] {V δ : ℝ}
    (hV : ∀ i, Var[(H i).virtualValue; (H i).law] ≤ V) (hδ : 0 < δ)
    (hgap : Fintype.card ι * δ ≤ C - ∑ i, (H i).lo) :
    maxProvisionProb H C ≤ V / (Fintype.card ι * δ ^ 2) := by
  have hV0 : 0 ≤ V := (ProbabilityTheory.variance_nonneg _ _).trans (hV (Classical.arbitrary ι))
  exact maxProvisionProb_le (by positivity) fun _ hBIC hIR hcost =>
    provisionProb_le_of_variance_le hBIC hIR hcost hV hδ hgap

end Max

section MaxLimit

variable {H : ∀ n : ℕ, Fin n → HazardLaw} {C : ℕ → ℝ} {V δ : ℝ}

/-- The maximum provision probability tends to zero when the variances of the virtual values
are at most `V` and, for large `n`, the cost exceeds the sum of the lowest values by at least
`n * δ`, `δ > 0`. -/
theorem tendsto_maxProvisionProb_zero_of_variance_le (hδ : 0 < δ)
    (hV : ∀ n i, Var[(H n i).virtualValue; (H n i).law] ≤ V)
    (hgap : ∀ᶠ n : ℕ in atTop, n * δ ≤ C n - ∑ i, (H n i).lo) :
    Tendsto (fun n : ℕ => maxProvisionProb (H n) (C n)) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => maxProvisionProb_nonneg)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (V / δ ^ 2))
  filter_upwards [hgap, eventually_gt_atTop 0] with n hgapn hn
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hb := maxProvisionProb_le_of_variance_le (hV n) hδ (by rwa [Fintype.card_fin])
  rwa [Fintype.card_fin, ← div_div, div_right_comm] at hb

end MaxLimit

section Density

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {F : ι → LowerBoundedDensity} {C κ ε : ℝ}

/-- The bound on the provision probability when the densities, not necessarily continuous, are
at least `κ > 0` on their intervals and the cost exceeds the sum of the lowest values by at
least `card ι * ε`, `ε > 0`: every incentive compatible, individually rational mechanism that
covers the cost provides the good with probability at most `1 / κ ^ 2 / (card ι * ε ^ 2)`. -/
theorem provisionProb_le_of_le_pdf [Nonempty ι]
    {M : Mechanism (env fun i => (F i).toHazardLaw)} (hBIC : M.IsBIC) (hIR : M.IsIR)
    (hcost : CoversCost M C) (hκ : 0 < κ)
    (hpdf : ∀ i, ∀ v ∈ Icc (F i).lo (F i).hi, κ ≤ (F i).pdf v) (hε : 0 < ε)
    (hgap : Fintype.card ι * ε ≤ C - ∑ i, (F i).lo) :
    provisionProb (fun i => (F i).toHazardLaw) M.alloc ≤ 1 / κ ^ 2 / (Fintype.card ι * ε ^ 2) :=
  provisionProb_le_of_variance_le hBIC hIR hcost
    (fun i => (F i).variance_virtualValue_le hκ (hpdf i)) hε hgap

end Density

section DensityLimit

variable {F : ∀ n : ℕ, Fin n → LowerBoundedDensity} {C : ℕ → ℝ} {κ ε : ℝ}

/-- **Headline.** Theorem 2 of Mailath and Postlewaite (1990, p. 357), first part, for
densities that are bounded below but not necessarily continuous.  For each `n` let the `n`
agents have independent values with measurable densities `(F n i).pdf` on their intervals, all
at least `κ > 0` there (condition (ii) of the printed theorem), and let the public good cost
`C n`, where for large `n` the cost exceeds the sum of the lowest values by at least `n * ε`,
`ε > 0`.  Then the maximum probability that the public good is provided, the supremum over the
incentive compatible, interim individually rational mechanisms whose expected payments cover
the expected cost, converges to zero as `n` goes to infinity.

The densities need not be continuous or bounded above, and conditions (i) (a strictly
increasing virtual value) and (iii) (values below a common bound) of the printed theorem are
not assumed. -/
theorem tendsto_maxProvisionProb_zero_of_le_pdf (hκ : 0 < κ)
    (hpdf : ∀ n i, ∀ v ∈ Icc (F n i).lo (F n i).hi, κ ≤ (F n i).pdf v) (hε : 0 < ε)
    (hgap : ∀ᶠ n : ℕ in atTop, n * ε ≤ C n - ∑ i, (F n i).lo) :
    Tendsto (fun n : ℕ => maxProvisionProb (fun i => (F n i).toHazardLaw) (C n)) atTop (𝓝 0) :=
  tendsto_maxProvisionProb_zero_of_variance_le (H := fun n i => (F n i).toHazardLaw) hε
    (fun n i => (F n i).variance_virtualValue_le hκ (hpdf n i)) hgap

/-- The provision probability of every sequence of incentive compatible, individually rational
mechanisms that cover the cost tends to zero, for densities bounded below by a common `κ > 0`
(not necessarily continuous) and a cost that eventually exceeds the sum of the lowest values
by at least `n * ε`, `ε > 0`. -/
theorem tendsto_provisionProb_zero_of_le_pdf
    {M : ∀ n : ℕ, Mechanism (env fun i => (F n i).toHazardLaw)} (hκ : 0 < κ)
    (hpdf : ∀ n i, ∀ v ∈ Icc (F n i).lo (F n i).hi, κ ≤ (F n i).pdf v) (hε : 0 < ε)
    (hBIC : ∀ n, (M n).IsBIC) (hIR : ∀ n, (M n).IsIR) (hcost : ∀ n, CoversCost (M n) (C n))
    (hgap : ∀ᶠ n : ℕ in atTop, n * ε ≤ C n - ∑ i, (F n i).lo) :
    Tendsto (fun n : ℕ => provisionProb (fun i => (F n i).toHazardLaw) (M n).alloc) atTop
      (𝓝 0) :=
  tendsto_provisionProb_zero_of_variance_le (H := fun n i => (F n i).toHazardLaw) hε hBIC hIR
    hcost (fun n i => (F n i).variance_virtualValue_le hκ (hpdf n i)) hgap

end DensityLimit

section LawLimit

variable {F : ∀ n : ℕ, Fin n → LowerBoundedLaw} {C : ℕ → ℝ} {κ : ℝ≥0} {ε : ℝ}

/-- **Headline.** The free-rider theorem for value laws that dominate a multiple of Lebesgue
measure, atoms allowed.  For each `n` let the `n` agents have independent values whose laws
`(F n i).law` are probability measures on the intervals `[(F n i).lo, (F n i).hi]` that give
every set at least `κ` times its Lebesgue measure inside the interval, for one `κ > 0` (the laws
may have atoms or singular parts), and let the public good cost `C n`, where for large `n` the
cost exceeds the sum of the lowest values by at least `n * ε`, `ε > 0`.  Then the maximum
probability that the public good is provided, the supremum over the incentive compatible,
interim individually rational mechanisms whose expected payments cover the expected cost,
converges to zero as `n` goes to infinity.  The virtual value of agent `i` is `v - h v`, with
`h` the Radon-Nikodym derivative of `P(v ≥ s) ds` on the interval with respect to the law. -/
theorem tendsto_maxProvisionProb_zero_of_smul_volume_le (hκ : 0 < κ)
    (hle : ∀ n i, κ • volume.restrict (Icc (F n i).lo (F n i).hi) ≤ (F n i).law) (hε : 0 < ε)
    (hgap : ∀ᶠ n : ℕ in atTop, n * ε ≤ C n - ∑ i, (F n i).lo) :
    Tendsto (fun n : ℕ => maxProvisionProb (fun i => (F n i).toHazardLaw) (C n)) atTop (𝓝 0) :=
  tendsto_maxProvisionProb_zero_of_variance_le (H := fun n i => (F n i).toHazardLaw) hε
    (fun n i => (F n i).variance_virtualValue_le hκ (hle n i)) hgap

end LawLimit

end General

end PublicGood

end Auctions
