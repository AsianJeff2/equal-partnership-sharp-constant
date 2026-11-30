/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Basic

/-!
# Integrals against the prior of two independent value laws

The prior `LawTwoPartner.prior L₀ L₁` of the two-partner dissolution problem is the product of
the laws `L₀` and `L₁`.  This file records the consequences of independence that the later files
use: sums and products of a function of partner `0`'s valuation and a function of partner `1`'s
valuation, interim expectations as integrals against the other partner's law, and the exchange
of the two coordinates.  The statements are those of `Auctions.BilateralTrade` for laws with
densities; no property of a density is used.

## Main statements

* `LawTwoPartner.integral_prior_add_eval`, `LawTwoPartner.integral_prior_mul`.
* `LawTwoPartner.interim_zero`, `LawTwoPartner.interim_one`.
* `LawTwoPartner.measurePreserving_swapProfile`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (L₀ L₁ : ValueLaw)

/-! ### Sums and products of functions of one valuation -/

/-- A function of partner `0`'s valuation plus a function of partner `1`'s valuation is
integrable for the prior when the two functions are integrable for the two laws. -/
theorem integrable_prior_add_eval {f g : ℝ → ℝ} (hf : Integrable f L₀.law)
    (hg : Integrable g L₁.law) :
    Integrable (fun θ : Fin 2 → ℝ => f (θ 0) + g (θ 1)) (prior L₀ L₁) :=
  ((measurePreserving_eval (env 0 L₀ L₁).μ 0).integrable_comp_of_integrable hf).add
    ((measurePreserving_eval (env 0 L₀ L₁).μ 1).integrable_comp_of_integrable hg)

/-- The integral against the prior of a function of partner `0`'s valuation plus a function of
partner `1`'s valuation is the sum of the two integrals against the two laws.

Proof sketch.  Port of `BilateralTrade.integral_prior_add_eval`: each coordinate map preserves
measure (`MeasureTheory.measurePreserving_eval (env 0 L₀ L₁).μ i`, whose target is `L₀.law`,
`L₁.law` by `rfl`), so `∫ θ, f (θ 0) ∂prior = ∫ s, f s ∂L₀.law` by `MeasureTheory.integral_map`
with `MeasurePreserving.map_eq`, and the same for `g`; then `MeasureTheory.integral_add` with
the two integrability statements used in `integrable_prior_add_eval`. -/
theorem integral_prior_add_eval {f g : ℝ → ℝ} (hf : Integrable f L₀.law)
    (hg : Integrable g L₁.law) :
    ∫ θ, (f (θ 0) + g (θ 1)) ∂prior L₀ L₁ = ∫ s, f s ∂L₀.law + ∫ v, g v ∂L₁.law := by
  have h0 := measurePreserving_eval (env 0 L₀ L₁).μ 0
  have h1 := measurePreserving_eval (env 0 L₀ L₁).μ 1
  have e0 : ∫ θ : Fin 2 → ℝ, f (θ 0) ∂prior L₀ L₁ = ∫ s, f s ∂L₀.law := by
    have h := integral_map h0.measurable.aemeasurable (f := f)
      (by rw [h0.map_eq]; exact hf.aestronglyMeasurable)
    rw [h0.map_eq] at h
    exact h.symm
  have e1 : ∫ θ : Fin 2 → ℝ, g (θ 1) ∂prior L₀ L₁ = ∫ v, g v ∂L₁.law := by
    have h := integral_map h1.measurable.aemeasurable (f := g)
      (by rw [h1.map_eq]; exact hg.aestronglyMeasurable)
    rw [h1.map_eq] at h
    exact h.symm
  rw [← e0, ← e1]
  exact integral_add (h0.integrable_comp_of_integrable hf) (h1.integrable_comp_of_integrable hg)

/-- Independence: the integral of a product of a function of partner `0`'s valuation and a
function of partner `1`'s valuation is the product of the integrals.  (No integrability is
needed.)

Proof sketch.  Port of `BilateralTrade.integral_prior_mul`:
`MeasureTheory.integral_fintype_prod_eq_prod (ι := Fin 2) (E := fun _ => ℝ)
  (μ := (env 0 L₀ L₁).μ) (fun i => (![a, b] : Fin 2 → ℝ → ℝ) i)`, then
`simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]` on both sides. -/
theorem integral_prior_mul (a b : ℝ → ℝ) :
    ∫ θ, a (θ 0) * b (θ 1) ∂prior L₀ L₁ = (∫ s, a s ∂L₀.law) * ∫ v, b v ∂L₁.law := by
  have h := integral_fintype_prod_eq_prod (ι := Fin 2) (E := fun _ => ℝ) (μ := (env 0 L₀ L₁).μ)
    (fun i => (![a, b] : Fin 2 → ℝ → ℝ) i)
  simp only [Fin.prod_univ_two] at h
  exact h

/-- A product of an integrable function of partner `0`'s valuation and an integrable function of
partner `1`'s valuation is integrable for the prior.

Proof sketch.  Port of `BilateralTrade.integrable_prior_mul`:
`MeasureTheory.Integrable.fintype_prod_dep (ι := Fin 2) (E := fun _ => ℝ)
  (μ := (env 0 L₀ L₁).μ) (f := fun i => (![a, b] : Fin 2 → ℝ → ℝ) i)
  (Fin.forall_fin_two.mpr ⟨ha, hb⟩)`, then `simp only [Fin.prod_univ_two]`. -/
theorem integrable_prior_mul {a b : ℝ → ℝ} (ha : Integrable a L₀.law)
    (hb : Integrable b L₁.law) :
    Integrable (fun θ : Fin 2 → ℝ => a (θ 0) * b (θ 1)) (prior L₀ L₁) := by
  have h := Integrable.fintype_prod_dep (ι := Fin 2) (E := fun _ => ℝ) (μ := (env 0 L₀ L₁).μ)
    (f := fun i => (![a, b] : Fin 2 → ℝ → ℝ) i) (Fin.forall_fin_two.mpr ⟨ha, hb⟩)
  simp only [Fin.prod_univ_two] at h
  exact h

/-! ### Interim expectations -/

/-- Partner `0`'s interim expectation at the report `s` is an integral against partner `1`'s
law.

Proof sketch.  Port of `BilateralTrade.interim_zero`: `interim_def` and
`BilateralTrade.update_zero` turn the left side into `∫ θ, f ![s, θ 1] ∂(env r L₀ L₁).prior`;
apply `Environment.integral_eval_prior (env r L₀ L₁) 1` to `fun v => f ![s, v]`, which is
measurable (`hf.comp (measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨measurable_const,
measurable_id⟩))`); `(env r L₀ L₁).μ 1 = L₁.law` by `rfl`. -/
theorem interim_zero (r : ℝ) {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) (s : ℝ) :
    interim (env r L₀ L₁).μ f 0 s = ∫ v, f ![s, v] ∂L₁.law := by
  have hm : Measurable fun v : ℝ => f ![s, v] :=
    hf.comp (measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨measurable_const, measurable_id⟩))
  have h := (env r L₀ L₁).integral_eval_prior 1 hm
  simp only [interim_def, BilateralTrade.update_zero]
  exact h

/-- Partner `1`'s interim expectation at the report `s` is an integral against partner `0`'s
law.

Proof sketch.  As `interim_zero`, with `BilateralTrade.update_one` and
`Environment.integral_eval_prior (env r L₀ L₁) 0`. -/
theorem interim_one (r : ℝ) {f : (Fin 2 → ℝ) → ℝ} (hf : Measurable f) (s : ℝ) :
    interim (env r L₀ L₁).μ f 1 s = ∫ v, f ![v, s] ∂L₀.law := by
  have hm : Measurable fun v : ℝ => f ![v, s] :=
    hf.comp (measurable_pi_iff.2 (Fin.forall_fin_two.2 ⟨measurable_id, measurable_const⟩))
  have h := (env r L₀ L₁).integral_eval_prior 0 hm
  simp only [interim_def, BilateralTrade.update_one]
  exact h

/-! ### Exchanging the two coordinates -/

/-- Exchanging the coordinates maps the prior with laws `(L₀, L₁)` to the prior with laws
`(L₁, L₀)`.

Proof sketch.  Port of `TwoPartner.measurePreserving_swapProfile`:
`MeasureTheory.measurePreserving_arrowCongr' _ _ _ _ fun i => by
  fin_cases i <;> exact MeasurePreserving.id _` (unfold `prior` first if needed). -/
theorem measurePreserving_swapProfile :
    MeasurePreserving TwoPartner.swapProfile (prior L₀ L₁) (prior L₁ L₀) :=
  measurePreserving_arrowCongr' _ _ _ _ fun i => by
    fin_cases i <;> exact MeasurePreserving.id _

/-- Integrating a function of the swapped profile for `(L₀, L₁)` is integrating the function for
`(L₁, L₀)`. -/
theorem integral_swapProfile (f : (Fin 2 → ℝ) → ℝ) :
    ∫ θ, f (TwoPartner.swapProfile θ) ∂prior L₀ L₁ = ∫ θ, f θ ∂prior L₁ L₀ :=
  (measurePreserving_swapProfile L₀ L₁).integral_comp' f

/-- A function integrable for `(L₁, L₀)`, composed with the swap, is integrable for
`(L₀, L₁)`. -/
theorem integrable_comp_swapProfile {f : (Fin 2 → ℝ) → ℝ} (hf : Integrable f (prior L₁ L₀)) :
    Integrable (fun θ => f (TwoPartner.swapProfile θ)) (prior L₀ L₁) :=
  (measurePreserving_swapProfile L₀ L₁).integrable_comp_of_integrable hf

/-- A profile is in the type box for `(L₀, L₁)` exactly when its swap is in the type box for
`(L₁, L₀)`; the shares play no role. -/
theorem swapProfile_mem_typeBox_iff (r r' : ℝ) {θ : Fin 2 → ℝ} :
    TwoPartner.swapProfile θ ∈ (env r' L₁ L₀).typeBox ↔ θ ∈ (env r L₀ L₁).typeBox := by
  rw [mem_typeBox_iff, mem_typeBox_iff, TwoPartner.swapProfile_zero, TwoPartner.swapProfile_one,
    and_comm]

/-- Sanity check: under the prior each coordinate has its own law, so the expected sum of the
valuations is the sum of the means. -/
example (hm₀ : Integrable (fun v : ℝ => v) L₀.law) (hm₁ : Integrable (fun v : ℝ => v) L₁.law) :
    ∫ θ, (θ 0 + θ 1) ∂prior L₀ L₁ = L₀.mean + L₁.mean :=
  integral_prior_add_eval L₀ L₁ (f := fun v => v) (g := fun v => v) hm₀ hm₁

end LawTwoPartner

end Auctions
