/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.TwoLot

/-!
# Exchanging the two partners

Exchanging the names of the two partners turns the dissolution problem with shares `r`, `1 - r`
and distributions `D₀`, `D₁` (`TwoPartner.env r D₀ D₁`) into the problem with shares `1 - r`, `r`
and distributions `D₁`, `D₀` (`TwoPartner.env (1 - r) D₁ D₀`).  A mechanism of the first problem
becomes a mechanism of the second (`TwoPartner.relabel`): the new partner `0` (the old partner
`1`) ends with the share `1 - x`, and the payments are exchanged.  Utilities, interim utilities
and gains are preserved, so the two problems have the same feasible gains and the same second
best.  With `TwoPartner.secondBest_one`, the problem with `r = 0` (partner `1` owns the asset) is
bilateral trade with seller `D₁` and buyer `D₀`.

## Main definitions

* `TwoPartner.relabel`: a dissolution mechanism with the partners exchanged.

## Main statements

* `TwoPartner.feasibleGains_relabel`, `TwoPartner.secondBest_relabel`,
  `TwoPartner.firstBest_relabel`: the exchanged problem has the same feasible gains, second best
  and first best.
* `TwoPartner.secondBest_zero`: `secondBest 0 D₀ D₁ = BilateralTrade.secondBest D₁ D₀`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace TwoPartner

variable {r : ℝ} {D₀ D₁ : ValueDistribution}

theorem mem_typeSet_relabel {i : Fin 2} {s : ℝ} (hs : s ∈ (env (1 - r) D₁ D₀).typeSet i) :
    s ∈ (env r D₀ D₁).typeSet (σ i) := by
  fin_cases i <;> exact hs

section Relabel

variable (N : Mechanism (env r D₀ D₁))

/-- A dissolution mechanism with the two partners exchanged: at the reported profile `θ` of the
exchanged problem, run `N` at `swapProfile θ`; the new partner `0` (the old partner `1`) ends with
the share `1 - x`, and the new partner `j` pays what the old partner `σ j` pays. -/
noncomputable def relabel : Mechanism (env (1 - r) D₁ D₀) where
  alloc θ := unitInterval.symm (N.alloc (swapProfile θ))
  payment j θ := N.payment (σ j) (swapProfile θ)
  measurable_alloc :=
    unitInterval.continuous_symm.measurable.comp (N.measurable_alloc.comp swapProfile.measurable)
  measurable_payment j := (N.measurable_payment (σ j)).comp swapProfile.measurable
  integrable_payment j := integrable_comp_swapProfile D₁ D₀ (N.integrable_payment (σ j))
  integrable_payment_update j s hs := by
    simp only [swapProfile_update]
    exact integrable_comp_swapProfile D₁ D₀ (f := fun θ => N.payment (σ j) (update θ (σ j) s))
      (N.integrable_payment_update (σ j) s (mem_typeSet_relabel hs))

/-- Ex post utilities are preserved by exchanging the partners. -/
theorem utility_relabel (j : Fin 2) (t : ℝ) (θ : Fin 2 → ℝ) :
    (relabel N).utility j t θ = N.utility (σ j) t (swapProfile θ) := by
  fin_cases j <;>
    simp [Mechanism.utility, Environment.value_def, relabel, σ, unitInterval.coe_symm_eq]

/-- Interim utilities are preserved by exchanging the partners. -/
theorem interimUtility_relabel (j : Fin 2) (t s : ℝ) :
    (relabel N).interimUtility j t s = N.interimUtility (σ j) t s := by
  simp only [Mechanism.interimUtility, interim_def, utility_relabel, swapProfile_update]
  exact integral_swapProfile D₁ D₀ (fun θ => N.utility (σ j) t (update θ (σ j) s))

theorem isBIC_relabel (h : N.IsBIC) : (relabel N).IsBIC := by
  intro j t ht s hs
  simp only [Mechanism.truthfulUtility, interimUtility_relabel]
  exact h (σ j) t (mem_typeSet_relabel ht) s (mem_typeSet_relabel hs)

theorem isIR_relabel (h : N.IsIR) : (relabel N).IsIR := by
  intro j t ht
  simp only [Mechanism.truthfulUtility, interimUtility_relabel]
  exact h (σ j) t (mem_typeSet_relabel ht)

theorem isBudgetBalanced_relabel (h : N.IsBudgetBalanced) : (relabel N).IsBudgetBalanced := by
  intro θ hθ
  have h' := h (swapProfile θ) ((swapProfile_mem_typeBox_iff D₁ D₀).2 hθ)
  rw [Fin.sum_univ_two] at h'
  simp only [Fin.sum_univ_two, relabel, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
  linarith

/-- Gains are preserved by exchanging the partners. -/
theorem gains_relabel : gains (1 - r) D₁ D₀ (relabel N).alloc = gains r D₀ D₁ N.alloc := by
  have h := integral_swapProfile D₁ D₀
    (fun θ => ((N.alloc θ : ℝ) - r) * θ 0 + ((1 - (N.alloc θ : ℝ)) - (1 - r)) * θ 1)
  unfold gains
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [relabel, unitInterval.coe_symm_eq, swapProfile_zero, swapProfile_one]
  ring

end Relabel

theorem feasibleGains_subset_relabel : feasibleGains r D₀ D₁ ⊆ feasibleGains (1 - r) D₁ D₀ := by
  rintro _ ⟨N, hBIC, hIR, hBB, rfl⟩
  exact ⟨relabel N, isBIC_relabel N hBIC, isIR_relabel N hIR, isBudgetBalanced_relabel N hBB,
    gains_relabel N⟩

variable (r D₀ D₁)

/-- Exchanging the partners does not change the feasible gains. -/
theorem feasibleGains_relabel : feasibleGains (1 - r) D₁ D₀ = feasibleGains r D₀ D₁ := by
  refine Subset.antisymm ?_ feasibleGains_subset_relabel
  have h := feasibleGains_subset_relabel (r := 1 - r) (D₀ := D₁) (D₁ := D₀)
  rwa [sub_sub_cancel] at h

/-- **Headline.**  Exchanging the partners does not change the second best: the problem with
shares `1 - r`, `r` and distributions `D₁`, `D₀` has the same second-best gains as the problem
with shares `r`, `1 - r` and distributions `D₀`, `D₁`. -/
theorem secondBest_relabel : secondBest (1 - r) D₁ D₀ = secondBest r D₀ D₁ := by
  rw [secondBest, secondBest, feasibleGains_relabel]

/-- Exchanging the partners does not change the first best. -/
theorem firstBest_relabel : firstBest (1 - r) D₁ D₀ = firstBest r D₀ D₁ := by
  rw [firstBest_eq, firstBest_eq]
  ring

/-- **Headline.**  With `r = 0` (partner `1` owns the whole asset) the second-best gains of
dissolving the partnership are the second-best gains from trade with seller `D₁` and buyer
`D₀`. -/
theorem secondBest_zero : secondBest 0 D₀ D₁ = BilateralTrade.secondBest D₁ D₀ := by
  have h := secondBest_relabel 1 D₁ D₀
  rw [sub_self] at h
  rw [h, secondBest_one]

end TwoPartner

end Auctions
