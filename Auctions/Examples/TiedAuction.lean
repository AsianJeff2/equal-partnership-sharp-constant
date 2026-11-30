/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.SingleObject
import Auctions.Mechanism.Ties

/-!
# A single-object auction in which the bidders tie with probability one

Two bidders compete for one object.  Reports lie in `[0, 1]`, and each bidder's value is `1`
with probability one (a point mass, so the type laws have no densities).  The efficient
alternatives tie almost surely, and the two tie-breaking rules `TiedAuction.favorFirst` and
`TiedAuction.favorSecond` are both efficient.  This file sets the example up: the prior is the
point mass at the profile `(1, 1)`, both rules are measurable and efficient, and each bidder's
expected value under each rule is computed.  The payments and the conclusions are in
`Auctions.Examples.TiedAuctionPayments`.

## Main definitions

* `TiedAuction.env`: the environment.
* `TiedAuction.favorFirst`, `TiedAuction.favorSecond`: the highest report wins, ties going to
  bidder `0`, respectively to bidder `1`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace TiedAuction

/-- Two bidders, one object, reports in `[0, 1]`, each value equal to `1` with probability
one. -/
noncomputable def env : Environment (Fin 2) (Fin 2) :=
  Environment.singleObject (fun _ => 0) (fun _ => 1) (fun _ => Measure.dirac 1)
    fun _ => Measure.dirac_apply_of_mem (right_mem_Icc.2 zero_le_one)

/-- The highest report wins; ties go to bidder `0`. -/
noncomputable def favorFirst (θ : Fin 2 → ℝ) : Fin 2 :=
  if θ 1 ≤ θ 0 then 0 else 1

/-- The highest report wins; ties go to bidder `1`. -/
noncomputable def favorSecond (θ : Fin 2 → ℝ) : Fin 2 :=
  if θ 0 ≤ θ 1 then 1 else 0

@[simp]
theorem env_value (i x : Fin 2) (t : ℝ) : env.value i x t = if x = i then t else 0 :=
  Environment.singleObject_value _ _ _ _ i x t

@[simp]
theorem env_welfare (x : Fin 2) (θ : Fin 2 → ℝ) : env.welfare x θ = θ x :=
  Environment.singleObject_welfare _ _ _ _ x θ

theorem mem_typeSet_env {i : Fin 2} {t : ℝ} : t ∈ env.typeSet i ↔ t ∈ Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- At the profile `(1, 1)` the first rule gives the object to bidder `0`. -/
@[simp]
theorem favorFirst_one : favorFirst (fun _ => 1) = 0 := by
  simp [favorFirst]

/-- At the profile `(1, 1)` the second rule gives the object to bidder `1`. -/
@[simp]
theorem favorSecond_one : favorSecond (fun _ => 1) = 1 := by
  simp [favorSecond]

/-- The prior is the point mass at the profile `(1, 1)`.

Proof sketch. `env.prior = Measure.pi fun _ => Measure.dirac 1` by `rfl`.  The singleton
`{fun _ => 1}` is `Set.pi univ fun _ => {1}` (`Set.univ_pi_singleton`), of measure
`∏ i, dirac 1 {1} = 1` (`Measure.pi_pi`, `Measure.dirac_apply_of_mem`,
`Finset.prod_const_one`), so its complement is null: `mem_ae_iff_prob_eq_one` with `measurableSet_singleton`. -/
theorem ae_prior_eq : ∀ᵐ θ ∂env.prior, θ = fun _ => 1 := by
  have h : env.prior = Measure.dirac (fun _ => (1 : ℝ)) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Fin.prod_univ_two]
    change _ = Measure.dirac (1 : ℝ) (s 0) * Measure.dirac (1 : ℝ) (s 1)
    simp only [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Measure.dirac_apply' _ (hs _),
      Set.indicator, Set.mem_univ_pi, Fin.forall_fin_two, Pi.one_apply]
    by_cases h0 : (1 : ℝ) ∈ s 0 <;> by_cases h1 : (1 : ℝ) ∈ s 1 <;> simp [h0, h1]
  rw [h, ae_dirac_eq]
  exact Filter.eventually_pure.2 rfl

/-- Expectations for the prior are values at the profile `(1, 1)`; no measurability is needed.

Proof sketch. `integral_congr_ae` with `ae_prior_eq` (`f θ = f fun _ => 1` almost surely),
then `integral_const` and `probReal_univ`. -/
theorem integral_prior (f : (Fin 2 → ℝ) → ℝ) : ∫ θ, f θ ∂env.prior = f fun _ => 1 := by
  rw [integral_congr_ae (ae_prior_eq.mono fun θ hθ => congrArg f hθ)]
  simp

/-- Proof sketch. `Measurable.ite (measurableSet_le (measurable_pi_apply 1)
(measurable_pi_apply 0)) measurable_const measurable_const`. -/
theorem measurable_favorFirst : Measurable favorFirst := by
  unfold favorFirst
  exact Measurable.ite (measurableSet_le (measurable_pi_apply 1) (measurable_pi_apply 0))
    measurable_const measurable_const

/-- Proof sketch. As `measurable_favorFirst`. -/
theorem measurable_favorSecond : Measurable favorSecond := by
  unfold favorSecond
  exact Measurable.ite (measurableSet_le (measurable_pi_apply 0) (measurable_pi_apply 1))
    measurable_const measurable_const

/-- Proof sketch. `Environment.isEfficient_singleObject_iff`; for `x : Fin 2`
(`Fin.forall_fin_two`) unfold `favorFirst`, `split_ifs`, `linarith`. -/
theorem isEfficient_favorFirst : env.IsEfficient favorFirst := by
  refine (Environment.isEfficient_singleObject_iff _ _ _ _).2 fun θ _ x => ?_
  unfold favorFirst
  fin_cases x <;> split_ifs <;> simp_all; linarith

/-- Proof sketch. As `isEfficient_favorFirst`. -/
theorem isEfficient_favorSecond : env.IsEfficient favorSecond := by
  refine (Environment.isEfficient_singleObject_iff _ _ _ _).2 fun θ _ x => ?_
  unfold favorSecond
  fin_cases x <;> split_ifs <;> simp_all; linarith

/-- Under the rule that favors bidder `0`, bidder `0` gets the object and expects the value
`1`, and bidder `1` expects `0`.

Proof sketch. `integral_prior`, `env_value`, `favorFirst_one`; then `fin_cases i <;> simp`. -/
theorem integral_value_favorFirst (i : Fin 2) :
    ∫ θ, env.value i (favorFirst θ) (θ i) ∂env.prior = if i = 0 then 1 else 0 := by
  rw [integral_prior, env_value, favorFirst_one]
  fin_cases i <;> simp

/-- Under the rule that favors bidder `1`, bidder `1` expects the value `1` and bidder `0`
expects `0`.

Proof sketch. As `integral_value_favorFirst`, with `favorSecond_one`. -/
theorem integral_value_favorSecond (i : Fin 2) :
    ∫ θ, env.value i (favorSecond θ) (θ i) ∂env.prior = if i = 1 then 1 else 0 := by
  rw [integral_prior, env_value, favorSecond_one]
  fin_cases i <;> simp

end TiedAuction

end Auctions
