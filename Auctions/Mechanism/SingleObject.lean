/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.KrishnaPerry

/-!
# Allocating a single object

The environment in which one indivisible object is given to one of the agents: the alternatives
are the agents, and agent `i` of type `t` values the alternative `x` at `t` if `x = i` and at
`0` otherwise.

When the type distributions have no atoms, two agents almost surely have different types, so
the efficient alternative (give the object to the agent with the highest type) is almost surely
unique.  Hence Proposition 5.5 of Krishna's *Auction Theory* holds agent by agent: the
generalized VCG mechanism maximizes the expected payment of each agent among all efficient,
Bayesian incentive compatible and interim individually rational mechanisms.

## Main definitions

* `Environment.singleObject lo hi μ hμ`: the single-object environment with type intervals
  `[lo i, hi i]` and type laws `μ i`.

## Main statements

* `Environment.hasUniqueEfficientValue_singleObject`: with atomless type laws, ties among
  efficient alternatives almost surely do not affect any agent's value.
* `Environment.singleObject_generalizedVCG_maximizes_expectedPayment`: the agent-by-agent form
  of Proposition 5.5 for a single object and atomless type laws.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Environment

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  (lo hi : ι → ℝ) (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
  (hμ : ∀ i, μ i (Icc (lo i) (hi i)) = 1)

/-- The single-object environment: the alternative `x : ι` gives the object to agent `x`, who
values it at the own type; the other agents get nothing. -/
def singleObject : Environment ι ι where
  lo := lo
  hi := hi
  μ := μ
  isProbabilityMeasure_μ := inferInstance
  μ_Icc := hμ
  q i x := if x = i then 1 else 0
  c _ _ := 0
  measurable_q _ := Measurable.of_discrete
  measurable_c _ := measurable_const
  bounded_q _ := ⟨1, fun x => by split_ifs <;> simp⟩
  bounded_c _ := ⟨0, fun _ => by simp⟩

omit [Fintype ι] in
@[simp]
theorem singleObject_value (i x : ι) (t : ℝ) :
    (singleObject lo hi μ hμ).value i x t = if x = i then t else 0 := by
  simp [value, singleObject]

@[simp]
theorem singleObject_welfare (x : ι) (θ : ι → ℝ) :
    (singleObject lo hi μ hμ).welfare x θ = θ x := by
  simp [welfare]

@[simp]
theorem singleObject_prior : (singleObject lo hi μ hμ).prior = Measure.pi μ :=
  rfl

/-- An allocation rule for a single object is efficient if and only if it gives the object to
an agent with the highest type, at every profile of the type box. -/
theorem isEfficient_singleObject_iff {k : (ι → ℝ) → ι} :
    (singleObject lo hi μ hμ).IsEfficient k ↔
      ∀ θ : ι → ℝ, (∀ i, θ i ∈ Icc (lo i) (hi i)) → ∀ x, θ x ≤ θ (k θ) := by
  simp only [IsEfficient, mem_typeBox, singleObject_welfare]
  rfl

/-- With atomless type laws, the agent who receives the object in an efficient allocation is
almost surely unique, so ties do not affect any agent's value. -/
theorem hasUniqueEfficientValue_singleObject [∀ i, NoAtoms (μ i)] (i : ι) :
    (singleObject lo hi μ hμ).HasUniqueEfficientValue i := by
  refine hasUniqueEfficientValue_of_ae_unique ?_ i
  rw [singleObject_prior]
  filter_upwards [ae_injective_pi μ] with θ hθ x y hx hy
  rw [singleObject_welfare] at hx hy
  exact hθ (hx.trans hy.symm)

/-- **Headline** (Krishna, Proposition 5.5, single object, atomless type distributions).  For
the allocation of a single object among agents whose type distributions have no atoms, the
generalized VCG mechanism of a measurable efficient allocation rule `k` is efficient, Bayesian
incentive compatible and interim individually rational, and it maximizes the expected payment
of each agent among all mechanisms with these three properties. -/
theorem singleObject_generalizedVCG_maximizes_expectedPayment [∀ i, NoAtoms (μ i)]
    {k : (ι → ℝ) → ι} (hk : Measurable k) (hkeff : (singleObject lo hi μ hμ).IsEfficient k) :
    (((singleObject lo hi μ hμ).generalizedVCG k hk).IsEfficient ∧
        ((singleObject lo hi μ hμ).generalizedVCG k hk).IsBIC ∧
        ((singleObject lo hi μ hμ).generalizedVCG k hk).IsIR) ∧
      ∀ M : Mechanism (singleObject lo hi μ hμ), M.IsEfficient → M.IsBIC → M.IsIR →
        ∀ i, M.expectedPayment i ≤
          ((singleObject lo hi μ hμ).generalizedVCG k hk).expectedPayment i :=
  generalizedVCG_maximizes_expectedPayment_of_hasUniqueEfficientValue hk hkeff
    (hasUniqueEfficientValue_singleObject lo hi μ hμ)

end Environment

end Auctions
