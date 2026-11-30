/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Envelope

/-!
# Weighting an allocation by a function of the own type

In an `Environment`, let `k` be an allocation rule and `h` a function of agent `i`'s own type.
Conditioning on that type (the tower property `MeasureTheory.integral_interim`) turns the
ex ante expectation of the slope `E.q i (k θ)` weighted by `h (θ i)` into a one-dimensional
integral of the interim slope:

`∫ θ, E.q i (k θ) * h (θ i) ∂E.prior = ∫ s, E.interimSlope k i s * h s ∂E.μ i`.

With `h` a hazard term this is the step that turns an expected information rent
`∫ Q(s) (1 - F(s)) ds` into an expectation over type profiles, for any number of agents.

## Main statements

* `Environment.interim_q_mul_apply`: at a fixed own type `s`, the weight `h s` leaves the
  interim expectation.
* `Environment.integrable_q_mul_apply`, `Environment.integral_q_mul_apply`: integrability and
  the identity above, for `h` integrable for the law of the own type.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Environment

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A] (E : Environment ι A)
  {k : (ι → ℝ) → A} {h : ℝ → ℝ}

/-- At a fixed own type `s`, a weight that depends only on the own type leaves the interim
expectation.  No measurability or integrability is needed.

Proof sketch. `interim_congr` replaces `h (update θ i s i)` by `h s` (`Function.update_self`),
then `interim_mul_const`; the result is `interimSlope` by definition. -/
theorem interim_q_mul_apply (k : (ι → ℝ) → A) (i : ι) (h : ℝ → ℝ) (s : ℝ) :
    interim E.μ (fun θ => E.q i (k θ) * h (θ i)) i s = E.interimSlope k i s * h s := by
  rw [interim_congr E.μ (g := fun θ => E.q i (k θ) * h s) fun θ => by rw [update_self]]
  exact interim_mul_const E.μ _ _ i s

omit [DecidableEq ι] in
/-- The slope of an allocation rule weighted by an integrable function of the own type is
integrable for the prior.

Proof sketch. `θ ↦ h (θ i)` is integrable for `E.prior = Measure.pi E.μ` by
`(measurePreserving_eval E.μ i).integrable_comp_of_integrable hh`.  Multiply by the bounded
measurable factor `θ ↦ E.q i (k θ)` with `Integrable.bdd_mul`:
`((E.measurable_q i).comp hk).aestronglyMeasurable` and the bound of `E.bounded_q i`
(`Real.norm_eq_abs`). -/
theorem integrable_q_mul_apply (hk : Measurable k) (i : ι) (hh : Integrable h (E.μ i)) :
    Integrable (fun θ => E.q i (k θ) * h (θ i)) E.prior := by
  obtain ⟨B, hB⟩ := E.bounded_q i
  have hh' : Integrable (fun θ : ι → ℝ => h (θ i)) E.prior :=
    (measurePreserving_eval E.μ i).integrable_comp_of_integrable hh
  exact hh'.bdd_mul ((E.measurable_q i).comp hk).aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ => by simpa [Real.norm_eq_abs] using hB (k θ))

/-- **Conditioning on the own type.**  The expectation of agent `i`'s slope weighted by a
function of the agent's own type is the integral of the interim slope against that function.

Proof sketch. `integral_interim E.μ (E.integrable_q_mul_apply hk i hh) i` gives
`∫ s, interim E.μ (fun θ => E.q i (k θ) * h (θ i)) i s ∂E.μ i = ∫ θ, _ ∂Measure.pi E.μ`
(`prior` is `Measure.pi E.μ` by `rfl`); rewrite the integrand with `interim_q_mul_apply`
(`funext` or `integral_congr_ae` with `Filter.Eventually.of_forall`). -/
theorem integral_q_mul_apply (hk : Measurable k) (i : ι) (hh : Integrable h (E.μ i)) :
    ∫ θ, E.q i (k θ) * h (θ i) ∂E.prior = ∫ s, E.interimSlope k i s * h s ∂E.μ i := by
  refine (integral_interim E.μ (E.integrable_q_mul_apply hk i hh) i).symm.trans ?_
  simp only [interim_q_mul_apply]

end Environment

end Auctions
