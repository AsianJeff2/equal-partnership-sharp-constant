/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Prior
import Auctions.Partnership.TwoLot

/-!
# Exchanging the two partners, for arbitrary value laws

The dissolution problem with shares `r`, `1 - r` and laws `L₀`, `L₁` is the problem with shares
`1 - r`, `r` and laws `L₁`, `L₀` with the names of the partners exchanged.  A mechanism for one
is turned into a mechanism for the other by running it at the swapped profile; each partner
keeps his share, his final share and his payments, so interim utilities and gains are unchanged.
The construction is that of `Auctions.Partnership.Relabel`.

## Main definitions

* `LawTwoPartner.relabel N`: the mechanism `N` with the partners exchanged.

## Main statements

* `LawTwoPartner.feasibleGains_relabel`, `LawTwoPartner.secondBest_relabel`,
  `LawTwoPartner.firstBest_relabel`: the feasible gains, the second best and the first best are
  unchanged, for every real `r`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

open TwoPartner (σ swapProfile swapProfile_zero swapProfile_one swapProfile_update)

variable {r : ℝ} {L₀ L₁ : ValueLaw}

theorem mem_typeSet_relabel {i : Fin 2} {s : ℝ} (hs : s ∈ (env (1 - r) L₁ L₀).typeSet i) :
    s ∈ (env r L₀ L₁).typeSet (σ i) := by
  fin_cases i <;> exact hs

section Relabel

variable (N : Mechanism (env r L₀ L₁))

/-- A dissolution mechanism with the two partners exchanged: at the reported profile `θ` of the
exchanged problem, run `N` at `swapProfile θ`; the new partner `0` (the old partner `1`) ends with
the share `1 - x`, and the new partner `j` pays what the old partner `σ j` pays. -/
noncomputable def relabel : Mechanism (env (1 - r) L₁ L₀) where
  alloc θ := unitInterval.symm (N.alloc (swapProfile θ))
  payment j θ := N.payment (σ j) (swapProfile θ)
  measurable_alloc :=
    unitInterval.continuous_symm.measurable.comp (N.measurable_alloc.comp swapProfile.measurable)
  measurable_payment j := (N.measurable_payment (σ j)).comp swapProfile.measurable
  integrable_payment j := integrable_comp_swapProfile L₁ L₀ (N.integrable_payment (σ j))
  integrable_payment_update j s hs := by
    simp only [swapProfile_update]
    exact integrable_comp_swapProfile L₁ L₀ (f := fun θ => N.payment (σ j) (update θ (σ j) s))
      (N.integrable_payment_update (σ j) s (mem_typeSet_relabel hs))

/-- Ex post utilities are preserved by exchanging the partners.

Proof sketch.  Port of `TwoPartner.utility_relabel`: `fin_cases j` and
`simp [Mechanism.utility, Environment.value_def, relabel, σ, unitInterval.coe_symm_eq]`
(with `env_q_zero`, `env_q_one`, `env_c`); finish with `ring` if needed. -/
theorem utility_relabel (j : Fin 2) (t : ℝ) (θ : Fin 2 → ℝ) :
    (relabel N).utility j t θ = N.utility (σ j) t (swapProfile θ) := by
  fin_cases j <;>
    simp [Mechanism.utility, Environment.value_def, relabel, σ, unitInterval.coe_symm_eq]

/-- Interim utilities are preserved by exchanging the partners.

Proof sketch.  Port of `TwoPartner.interimUtility_relabel`:
`simp only [Mechanism.interimUtility, interim_def, utility_relabel, swapProfile_update]`, then
`integral_swapProfile L₁ L₀ (fun θ => N.utility (σ j) t (update θ (σ j) s))` (the priors of the
environments are `prior L₁ L₀` and `prior L₀ L₁` by `rfl`). -/
theorem interimUtility_relabel (j : Fin 2) (t s : ℝ) :
    (relabel N).interimUtility j t s = N.interimUtility (σ j) t s := by
  simp only [Mechanism.interimUtility, interim_def, utility_relabel, swapProfile_update]
  exact integral_swapProfile L₁ L₀ (fun θ => N.utility (σ j) t (update θ (σ j) s))

theorem isBIC_relabel (h : N.IsBIC) : (relabel N).IsBIC := by
  intro j t ht s hs
  simp only [Mechanism.truthfulUtility, interimUtility_relabel]
  exact h (σ j) t (mem_typeSet_relabel ht) s (mem_typeSet_relabel hs)

theorem isIR_relabel (h : N.IsIR) : (relabel N).IsIR := by
  intro j t ht
  simp only [Mechanism.truthfulUtility, interimUtility_relabel]
  exact h (σ j) t (mem_typeSet_relabel ht)

/-- Budget balance is preserved by exchanging the partners.

Proof sketch.  Port of `TwoPartner.isBudgetBalanced_relabel`.  `intro θ hθ`; apply `h` at
`swapProfile θ`, which is in the type box by `swapProfile_mem_typeBox_iff`; with
`Fin.sum_univ_two`, `Equiv.swap_apply_left`, `Equiv.swap_apply_right` the two sums have the same
two terms in the opposite order (`linarith`). -/
theorem isBudgetBalanced_relabel (h : N.IsBudgetBalanced) : (relabel N).IsBudgetBalanced := by
  intro θ hθ
  have h' := h (swapProfile θ) ((swapProfile_mem_typeBox_iff L₁ L₀ (1 - r) r).2 hθ)
  rw [Fin.sum_univ_two] at h'
  simp only [Fin.sum_univ_two, relabel, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
  linarith

/-- Gains are preserved by exchanging the partners.

Proof sketch.  Port of `TwoPartner.gains_relabel`.  Apply `integral_swapProfile L₁ L₀` to
`fun θ => ((N.alloc θ : ℝ) - r) * θ 0 + ((1 - (N.alloc θ : ℝ)) - (1 - r)) * θ 1`; unfold
`gains` and compare the integrands with `integral_congr_ae`: by `unitInterval.coe_symm_eq`,
`swapProfile_zero`, `swapProfile_one` they differ by `ring`. -/
theorem gains_relabel : gains (1 - r) L₁ L₀ (relabel N).alloc = gains r L₀ L₁ N.alloc := by
  have h := integral_swapProfile L₁ L₀
    (fun θ => ((N.alloc θ : ℝ) - r) * θ 0 + ((1 - (N.alloc θ : ℝ)) - (1 - r)) * θ 1)
  unfold gains
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [relabel, unitInterval.coe_symm_eq, swapProfile_zero, swapProfile_one]
  ring

end Relabel

theorem feasibleGains_subset_relabel : feasibleGains r L₀ L₁ ⊆ feasibleGains (1 - r) L₁ L₀ := by
  rintro _ ⟨N, hBIC, hIR, hBB, rfl⟩
  exact ⟨relabel N, isBIC_relabel N hBIC, isIR_relabel N hIR, isBudgetBalanced_relabel N hBB,
    gains_relabel N⟩

variable (r L₀ L₁)

/-- Exchanging the partners does not change the feasible gains. -/
theorem feasibleGains_relabel : feasibleGains (1 - r) L₁ L₀ = feasibleGains r L₀ L₁ := by
  refine Subset.antisymm ?_ feasibleGains_subset_relabel
  have h := feasibleGains_subset_relabel (r := 1 - r) (L₀ := L₁) (L₁ := L₀)
  rwa [sub_sub_cancel] at h

/-- **Headline.**  Exchanging the partners does not change the second best: for arbitrary value
laws, the problem with shares `1 - r`, `r` and laws `L₁`, `L₀` has the same second-best gains as
the problem with shares `r`, `1 - r` and laws `L₀`, `L₁`. -/
theorem secondBest_relabel : secondBest (1 - r) L₁ L₀ = secondBest r L₀ L₁ := by
  rw [secondBest, secondBest, feasibleGains_relabel]

/-- Exchanging the partners does not change the first best.

Proof sketch.  Port of `TwoPartner.firstBest_relabel`.  Unfold `firstBest`; apply
`integral_swapProfile L₁ L₀` to the integrand at `(r, L₀, L₁)` and compare integrands with
`integral_congr_ae`: `max (θ 1) (θ 0) - (r * θ 1 + (1 - r) * θ 0)` against
`max (θ 0) (θ 1) - ((1 - r) * θ 0 + (1 - (1 - r)) * θ 1)` (`max_comm`, `ring`). -/
theorem firstBest_relabel : firstBest (1 - r) L₁ L₀ = firstBest r L₀ L₁ := by
  have h := integral_swapProfile L₁ L₀
    (fun θ => max (θ 0) (θ 1) - (r * θ 0 + (1 - r) * θ 1))
  unfold firstBest
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [swapProfile_zero, swapProfile_one]
  rw [max_comm]
  ring

/-- Sanity check: exchanging the partners twice returns the final share. -/
example (N : Mechanism (env r L₀ L₁)) (θ : Fin 2 → ℝ) :
    ((relabel (relabel N)).alloc θ : ℝ) = N.alloc θ := by
  simp [relabel]
  congr 2
  ext i
  fin_cases i <;> rfl

end LawTwoPartner

end Auctions
