/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Ties

/-!
# An environment in which every alternative is efficient

`Environment.favorite lo hi μ hμ` has one alternative for each agent.  Agent `i` of type `t`
values alternative `x` at `t + 1` if `x = i` (the agent's favorite alternative) and at `t`
otherwise.  Every alternative has the same welfare `∑ i, θ i + 1`, so every allocation rule is
efficient, for arbitrary type laws (with or without densities).  The generalized VCG mechanism
of the constant rule `x` charges agent `i` the expected amount `lo i + 1` if `x = i` and `lo i`
otherwise (`Environment.expectedPayment_generalizedVCG_favorite`).  Hence, as soon as there are
two agents, the efficient mechanism that collects the most from one agent is not the one that
collects the most from another, and no mechanism maximizes every agent's expected payment
(`Environment.not_exists_forall_expectedPayment_le_favorite`).

In the notation of Krishna and Perry, where a type is a vector of values, one for each
alternative, the types of agent `i` form the segment `{t • 1 + e_i | t ∈ [lo i, hi i]}`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Environment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι]
  [DiscreteMeasurableSpace ι] (lo hi : ι → ℝ) (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  (hμ : ∀ i, μ i (Icc (lo i) (hi i)) = 1)

/-- The environment with one alternative per agent in which agent `i` of type `t` values
alternative `x` at `t + 1` if `x = i` and at `t` otherwise. -/
def favorite : Environment ι ι where
  lo := lo
  hi := hi
  μ := μ
  isProbabilityMeasure_μ := inferInstance
  μ_Icc := hμ
  q _ _ := 1
  c i x := if x = i then 1 else 0
  measurable_q _ := measurable_const
  measurable_c _ := Measurable.of_discrete
  bounded_q _ := ⟨1, fun _ => by simp⟩
  bounded_c _ := ⟨1, fun x => by split_ifs <;> simp⟩

omit [Fintype ι] in
@[simp]
theorem favorite_value (i x : ι) (t : ℝ) :
    (favorite lo hi μ hμ).value i x t = t + if x = i then 1 else 0 := by
  simp [value, favorite]

@[simp]
theorem favorite_prior : (favorite lo hi μ hμ).prior = Measure.pi μ :=
  rfl

/-- Every alternative has welfare `∑ i, θ i + 1`.

Proof sketch. `welfare`, `favorite_value`, `Finset.sum_add_distrib`, `Finset.sum_ite_eq`. -/
@[simp]
theorem favorite_welfare (x : ι) (θ : ι → ℝ) :
    (favorite lo hi μ hμ).welfare x θ = ∑ i, θ i + 1 := by
  simp [welfare, Finset.sum_add_distrib]

/-- Every allocation rule is efficient.

Proof sketch. Both sides of the defining inequality are `∑ i, θ i + 1` by
`favorite_welfare`. -/
theorem isEfficient_favorite (k : (ι → ℝ) → ι) : (favorite lo hi μ hμ).IsEfficient k := by
  intro _ _ _
  simp

/-- Maximal welfare is `∑ i, θ i + 1`.

Proof sketch. `maxWelfare` is the supremum over the nonempty type `ι` of the constant
`∑ i, θ i + 1` (`favorite_welfare`, `ciSup_const`). -/
theorem favorite_maxWelfare [Nonempty ι] (θ : ι → ℝ) :
    (favorite lo hi μ hμ).maxWelfare θ = ∑ i, θ i + 1 := by
  simp [maxWelfare]

/-- The coordinate `θ ↦ θ i` is integrable for the prior: it is bounded on the type box. -/
theorem integrable_eval_favorite (i : ι) :
    Integrable (fun θ : ι → ℝ => θ i) (favorite lo hi μ hμ).prior :=
  (favorite lo hi μ hμ).integrable_of_abs_le_on_typeBox (measurable_pi_apply i)
    (B := max |lo i| |hi i|) fun _ hθ => abs_le_max_abs_abs (hθ i trivial).1 (hθ i trivial).2

/-- Interim welfare of agent `i` at the type `s`: expected maximal welfare with the agent's
mean type replaced by `s`.

Proof sketch. `interimWelfare`, `interim_def`, and pointwise
`maxWelfare (update θ i s) = maxWelfare θ + (s - θ i)` (`favorite_maxWelfare` and
`Finset.sum_update_of_mem`, or `Finset.add_sum_erase` twice).  Integrate with `integral_add`,
`integral_sub`, `integral_const`: `maxWelfare` is integrable (`integrable_maxWelfare`), and
`θ ↦ θ i` is measurable and bounded on the type box (`integrable_of_abs_le_on_typeBox`) with
integral `∫ t, t ∂μ i` (`integral_eval_prior`, `measurable_id`). -/
theorem favorite_interimWelfare [Nonempty ι] (i : ι) (s : ℝ) :
    (favorite lo hi μ hμ).interimWelfare i s =
      s - ∫ t, t ∂μ i + (favorite lo hi μ hμ).expectedMaxWelfare := by
  have hsum : ∀ θ : ι → ℝ, ∑ j, update θ i s j = ∑ j, θ j + (s - θ i) := fun θ => by
    rw [Finset.sum_update_of_mem (Finset.mem_univ i),
      Finset.sum_eq_sum_sdiff_singleton_add (Finset.mem_univ i) θ]
    ring
  have hint : Integrable (fun θ : ι → ℝ => θ i) (favorite lo hi μ hμ).prior :=
    integrable_eval_favorite lo hi μ hμ i
  show ∫ θ, (favorite lo hi μ hμ).maxWelfare (update θ i s) ∂Measure.pi μ = _
  simp only [favorite_maxWelfare, hsum]
  have hW : Integrable (fun θ : ι → ℝ => ∑ j, θ j + 1) (Measure.pi μ) :=
    (favorite lo hi μ hμ).integrable_maxWelfare.congr
      (ae_of_all _ fun θ => favorite_maxWelfare lo hi μ hμ θ)
  have h1 : (fun θ : ι → ℝ => ∑ j, θ j + (s - θ i) + 1) =
      fun θ => (∑ j, θ j + 1 + s) - θ i := by
    funext θ; ring
  have hA : Integrable (fun θ : ι → ℝ => ∑ j, θ j + 1 + s) (Measure.pi μ) :=
    hW.add (integrable_const s)
  rw [h1, integral_sub hA hint, integral_add hW (integrable_const s)]
  have h2 := (favorite lo hi μ hμ).integral_eval_prior i (h := fun t => t) measurable_id
  change ∫ θ, θ i ∂Measure.pi μ = ∫ t, t ∂μ i at h2
  rw [h2, expectedMaxWelfare]
  simp only [favorite_maxWelfare, favorite_prior, integral_const, probReal_univ, one_smul]
  ring

/-- The least interim welfare of agent `i` is attained at the lowest type.

Proof sketch. `le_antisymm`: `minInterimWelfare_le` at `lo_mem_typeSet` and
`le_minInterimWelfare`, both with `favorite_interimWelfare` and `lo i ≤ t` on the interval. -/
theorem favorite_minInterimWelfare [Nonempty ι] (i : ι) :
    (favorite lo hi μ hμ).minInterimWelfare i =
      lo i - ∫ t, t ∂μ i + (favorite lo hi μ hμ).expectedMaxWelfare := by
  refine le_antisymm ?_ (le_minInterimWelfare fun t ht => ?_)
  · have := (favorite lo hi μ hμ).minInterimWelfare_le ((favorite lo hi μ hμ).lo_mem_typeSet i)
    rwa [favorite_interimWelfare] at this
  · rw [favorite_interimWelfare]
    have : lo i ≤ t := ht.1
    linarith

/-- The expected value of agent `i` under the constant rule `x` is the mean type, plus `1` if
`x` is the agent's favorite alternative.

Proof sketch. `favorite_value`; `integral_add` (`θ ↦ θ i` is integrable as in
`favorite_interimWelfare`, constants are integrable), `integral_eval_prior`,
`integral_const` with `probReal_univ`. -/
theorem integral_value_favorite_const (x i : ι) :
    ∫ θ, (favorite lo hi μ hμ).value i x (θ i) ∂(favorite lo hi μ hμ).prior =
      ∫ t, t ∂μ i + if x = i then 1 else 0 := by
  simp only [favorite_value]
  rw [integral_add (integrable_eval_favorite lo hi μ hμ i) (integrable_const _),
    (favorite lo hi μ hμ).integral_eval_prior i (h := fun t => t) measurable_id]
  simp [favorite]

/-- **Headline.**  In the generalized VCG mechanism of the constant rule `x`, agent `i`
expects to pay the lowest type `lo i`, plus `1` if `x` is the agent's favorite alternative.

Proof sketch. `expectedPayment_generalizedVCG` (the constant rule is efficient by
`isEfficient_favorite`), `favorite_minInterimWelfare`, `integral_value_favorite_const`,
`ring`. -/
theorem expectedPayment_generalizedVCG_favorite [Nonempty ι] (x i : ι) :
    ((favorite lo hi μ hμ).generalizedVCG (fun _ => x) measurable_const).expectedPayment i =
      lo i + if x = i then 1 else 0 := by
  rw [expectedPayment_generalizedVCG _ (isEfficient_favorite lo hi μ hμ _),
    favorite_minInterimWelfare, integral_value_favorite_const]
  ring

/-- **Headline.**  With at least two agents, no efficient, Bayesian incentive compatible and
interim individually rational mechanism for `Environment.favorite` collects from every agent
at least as much as every other such mechanism, whatever the type laws.

Proof sketch. Take `i ≠ j` (`exists_pair_ne`) and apply
`not_exists_forall_expectedPayment_le_of_integral_lt` to the constant rules `i` and `j`
(`measurable_const`, `isEfficient_favorite`) and the agent `i`; the strict inequality is
`integral_value_favorite_const` with `if_pos rfl` and `if_neg`. -/
theorem not_exists_forall_expectedPayment_le_favorite [Nontrivial ι] :
    ¬ ∃ V : Mechanism (favorite lo hi μ hμ), V.IsEfficient ∧ V.IsBIC ∧ V.IsIR ∧
      ∀ M : Mechanism (favorite lo hi μ hμ), M.IsEfficient → M.IsBIC → M.IsIR →
        ∀ j, M.expectedPayment j ≤ V.expectedPayment j := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  refine not_exists_forall_expectedPayment_le_of_integral_lt _ (k := fun _ => i) (k' := fun _ => j)
    measurable_const measurable_const (isEfficient_favorite lo hi μ hμ _)
    (isEfficient_favorite lo hi μ hμ _) (i := i) ?_
  rw [integral_value_favorite_const, integral_value_favorite_const, ite_eq_left rfl, ite_eq_right hij.symm]
  linarith

end Environment

end Auctions
