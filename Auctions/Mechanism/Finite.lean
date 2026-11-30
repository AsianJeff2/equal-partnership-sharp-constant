/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.Argmax
import Auctions.Mechanism.KrishnaPerry

/-!
# Finitely many alternatives

When the set of alternatives is finite and nonempty (the setting of Krishna's textbook), a
measurable efficient allocation rule always exists, by a measurable choice of a maximizer among
finitely many measurable functions.  The Krishna–Perry theorems then hold without any
hypothesis on allocation rules.

## Main statements

* `Environment.exists_measurable_isEfficient`: existence of a measurable efficient rule.
* `Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_of_finite`: with at least two
  agents, an efficient, Bayesian incentive compatible, interim individually rational, ex post
  budget balanced mechanism exists if and only if the VCG surplus is nonnegative.
* `Environment.exists_mechanism_maximizing_expectedPayment`: some efficient, Bayesian incentive
  compatible, interim individually rational mechanism maximizes total expected payments among
  all such mechanisms, and its total expected payment is the VCG surplus; it also collects at
  least as much from every agent whose expected value is not larger than in that mechanism.
* `Environment.exists_mechanism_maximizing_expectedPayment_of_hasUniqueEfficientValue`: when
  ties among efficient alternatives almost surely do not affect the agents' values, it
  maximizes the expected payment of each agent.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Environment

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A] (E : Environment ι A)
  [Finite A] [Nonempty A]

omit [DecidableEq ι] in
/-- With finitely many alternatives there is a measurable allocation rule that maximizes
welfare at every type profile, in particular an efficient one.

Proof sketch. `exists_measurable_argmax` applied to `f x θ = E.welfare x θ`; each `f x` is
measurable by `measurable_welfare_comp measurable_const`.  The resulting rule maximizes welfare
at every `θ`, hence on the type box. -/
theorem exists_measurable_isEfficient : ∃ k : (ι → ℝ) → A, Measurable k ∧ E.IsEfficient k := by
  obtain ⟨k, hk, hmax⟩ := exists_measurable_argmax (f := fun x θ => E.welfare x θ)
    fun _ => E.measurable_welfare_comp measurable_const
  exact ⟨k, hk, fun θ _ x => hmax θ x⟩

/-- **Headline** (Krishna, Proposition 5.6, finite alternatives).  With at least two agents and
a finite nonempty set of alternatives, an efficient, Bayesian incentive compatible, interim
individually rational and ex post budget balanced mechanism exists if and only if the VCG
surplus is nonnegative. -/
theorem exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_of_finite [Nontrivial ι] :
    (∃ M : Mechanism E, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced) ↔
      0 ≤ E.vcgSurplus := by
  rw [E.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus]
  exact and_iff_right E.exists_measurable_isEfficient

/-- **Headline** (Krishna, Proposition 5.5, finite alternatives).  With a finite nonempty set
of alternatives there is an efficient, Bayesian incentive compatible, interim individually
rational mechanism (a generalized VCG mechanism) whose total expected payment is the VCG
surplus.  No mechanism with these three properties collects more in expectation, in total or
from any agent whose expected value is not larger than in the generalized VCG mechanism. -/
theorem exists_mechanism_maximizing_expectedPayment :
    ∃ V : Mechanism E, (V.IsEfficient ∧ V.IsBIC ∧ V.IsIR) ∧
      ∑ i, V.expectedPayment i = E.vcgSurplus ∧
      ∀ M : Mechanism E, M.IsEfficient → M.IsBIC → M.IsIR →
        (∑ i, M.expectedPayment i ≤ ∑ i, V.expectedPayment i) ∧
          ∀ i, (∫ θ, E.value i (M.alloc θ) (θ i) ∂E.prior
              ≤ ∫ θ, E.value i (V.alloc θ) (θ i) ∂E.prior) →
            M.expectedPayment i ≤ V.expectedPayment i := by
  obtain ⟨k, hk, hkeff⟩ := E.exists_measurable_isEfficient
  obtain ⟨h, hmax⟩ := generalizedVCG_maximizes_expectedPayment hk hkeff
  exact ⟨E.generalizedVCG k hk, h, sum_expectedPayment_generalizedVCG hk hkeff, hmax⟩

/-- **Headline** (Krishna, Proposition 5.5, finite alternatives, as stated in the sources).
With a finite nonempty set of alternatives, if ties among efficient alternatives almost surely
do not affect any agent's value, there is an efficient, Bayesian incentive compatible, interim
individually rational mechanism (a generalized VCG mechanism) that maximizes the expected
payment of each agent among all mechanisms with these three properties. -/
theorem exists_mechanism_maximizing_expectedPayment_of_hasUniqueEfficientValue
    (h : ∀ i, E.HasUniqueEfficientValue i) :
    ∃ V : Mechanism E, (V.IsEfficient ∧ V.IsBIC ∧ V.IsIR) ∧
      ∀ M : Mechanism E, M.IsEfficient → M.IsBIC → M.IsIR →
        ∀ i, M.expectedPayment i ≤ V.expectedPayment i := by
  obtain ⟨k, hk, hkeff⟩ := E.exists_measurable_isEfficient
  exact ⟨E.generalizedVCG k hk,
    generalizedVCG_maximizes_expectedPayment_of_hasUniqueEfficientValue hk hkeff h⟩

end Environment

end Auctions
