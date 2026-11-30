/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Prior
import Auctions.Probability.CdfLeft

/-!
# The gains of a posted price, for arbitrary value laws

At the price `p`, partner `0` sells to partner `1` exactly when `v₀ ≤ p ≤ v₁`.  The expected
gain of this trade, per unit of the asset, is
`postedGains L₀ L₁ p = E[(v₁ - v₀) 1{v₀ ≤ p ≤ v₁}]`.  By independence it equals
`P(v₀ ≤ p) * E[(v₁ - p)⁺] + P(v₁ ≥ p) * E[(p - v₀)⁺]`, where with atoms
`P(v₁ ≥ p) = 1 - L₁.cdfLeft p`.  Since `(v₁ - v₀)⁺ ≤ (v₁ - p)⁺ + (p - v₀)⁺`, a price `p` with
`c ≤ P(v₀ ≤ p)` and `c ≤ P(v₁ ≥ p)` has gains at least `c` times the first best at the share
`1`, `E[(v₁ - v₀)⁺]`.

## Main definitions

* `LawTwoPartner.postedGains L₀ L₁ p`.

## Main statements

* `LawTwoPartner.postedGains_eq`.
* `LawTwoPartner.firstBest_one_le_integral_add`.
* `LawTwoPartner.mul_firstBest_one_le_postedGains`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (L₀ L₁ : ValueLaw) (p : ℝ)

/-- The expected gain, per unit of the asset, of partner `0` selling to partner `1` at the price
`p`, which happens when `v₀ ≤ p ≤ v₁`: `E[(v₁ - v₀) 1{v₀ ≤ p ≤ v₁}]`. -/
noncomputable def postedGains : ℝ :=
  ∫ θ, (if θ 0 ≤ p ∧ p ≤ θ 1 then θ 1 - θ 0 else 0) ∂prior L₀ L₁

/-- The gain of the posted price `p` at a profile, split into partner `1`'s part above the price
and partner `0`'s part below it.

Proof sketch.  Four cases on `θ 0 ≤ p` and `p ≤ θ 1` (`by_cases`, `simp` with the hypotheses).
With both, `max (θ 1 - p) 0 = θ 1 - p` and `max (p - θ 0) 0 = p - θ 0` (`max_eq_left`,
`sub_nonneg`), and the sum is `θ 1 - θ 0`.  If `θ 0 ≤ p` and `θ 1 < p` then
`max (θ 1 - p) 0 = 0`; if `p < θ 0` then `max (p - θ 0) 0 = 0` (`max_eq_right`); the right side
is `0`.  This is `BilateralTrade.postedRule_integrand_eq` with the left side written as a
conditional. -/
theorem postedGains_integrand_eq (θ : Fin 2 → ℝ) :
    (if θ 0 ≤ p ∧ p ≤ θ 1 then θ 1 - θ 0 else 0) =
      (if θ 0 ≤ p then (1 : ℝ) else 0) * max (θ 1 - p) 0 +
        max (p - θ 0) 0 * (if p ≤ θ 1 then (1 : ℝ) else 0) := by
  by_cases h₀ : θ 0 ≤ p <;> by_cases h₁ : p ≤ θ 1
  · simp only [h₀, h₁, and_self, ite_true, one_mul, mul_one]
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · simp only [h₀, h₁, and_false, ite_true, ite_false, one_mul, mul_zero, add_zero]
    rw [max_eq_right (by linarith)]
  · simp only [h₀, h₁, false_and, ite_true, ite_false, zero_mul, zero_add, mul_one]
    rw [max_eq_right (by linarith)]
  · simp only [h₀, h₁, false_and, ite_false, zero_mul, zero_add, mul_zero]

variable (L : ValueLaw)

/-- The positive part of the value above a price is integrable. -/
theorem integrable_max_sub_price : Integrable (fun v => max (v - p) 0) L.law := by
  have hc : Continuous fun v : ℝ => max (v - p) 0 := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc L.lo L.hi)).exists_bound_of_continuousOn
    hc.continuousOn
  refine Integrable.of_bound hc.measurable.aestronglyMeasurable C ?_
  filter_upwards [L.ae_mem_Icc] with v hv
  exact hC v hv

/-- The positive part of a price above the value is integrable. -/
theorem integrable_max_price_sub : Integrable (fun s => max (p - s) 0) L.law := by
  have hc : Continuous fun s : ℝ => max (p - s) 0 := by fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc L.lo L.hi)).exists_bound_of_continuousOn
    hc.continuousOn
  refine Integrable.of_bound hc.measurable.aestronglyMeasurable C ?_
  filter_upwards [L.ae_mem_Icc] with v hv
  exact hC v hv

/-- The gains of the posted price `p`:
`E[(v₁ - v₀) 1{v₀ ≤ p ≤ v₁}] = P(v₀ ≤ p) * E[(v₁ - p)⁺] + P(v₁ ≥ p) * E[(p - v₀)⁺]`, with
`P(v₁ ≥ p) = 1 - L₁.cdfLeft p`.

Proof sketch.  Unfold `postedGains` and rewrite the integrand with `postedGains_integrand_eq`.
Split the integral with `MeasureTheory.integral_add`; the two products are integrable by
`integrable_prior_mul` (`ValueLaw.integrable_ite_le` with `integrable_max_sub_price`, and
`integrable_max_price_sub` with `ValueLaw.integrable_ite_ge`).  Evaluate each with
`integral_prior_mul`: the first is `(∫ s, (if s ≤ p then 1 else 0) ∂L₀.law) *
∫ v, max (v - p) 0 ∂L₁.law`, the second
`(∫ s, max (p - s) 0 ∂L₀.law) * ∫ v, (if p ≤ v then 1 else 0) ∂L₁.law`; conclude with
`ValueLaw.integral_ite_le`, `ValueLaw.integral_ite_ge` and `mul_comm`. -/
theorem postedGains_eq :
    postedGains L₀ L₁ p =
      L₀.cdf p * ∫ v, max (v - p) 0 ∂L₁.law +
        (1 - L₁.cdfLeft p) * ∫ s, max (p - s) 0 ∂L₀.law := by
  unfold postedGains
  simp only [postedGains_integrand_eq]
  rw [integral_add
    (integrable_prior_mul L₀ L₁ (L₀.integrable_ite_le p) (integrable_max_sub_price p L₁))
    (integrable_prior_mul L₀ L₁ (integrable_max_price_sub p L₀) (L₁.integrable_ite_ge p)),
    integral_prior_mul L₀ L₁ (fun s => if s ≤ p then (1 : ℝ) else 0) (fun v => max (v - p) 0),
    integral_prior_mul L₀ L₁ (fun s => max (p - s) 0) (fun v => if p ≤ v then (1 : ℝ) else 0),
    L₀.integral_ite_le, L₁.integral_ite_ge, mul_comm (∫ s, max (p - s) 0 ∂L₀.law)]

/-- The first best at the share `1`, `E[(v₁ - v₀)⁺]`, is at most
`E[(v₁ - p)⁺] + E[(p - v₀)⁺]`, for every price `p`.

Proof sketch.  Rewrite with `firstBest_one` and, for the right side,
`integral_prior_add_eval L₀ L₁` with `f := fun s => max (p - s) 0`,
`g := fun v => max (v - p) 0` (`integrable_max_price_sub`, `integrable_max_sub_price`;
`add_comm`).  Then `integral_mono`: the left integrand is integrable (it is the integrand of
`integrable_firstBest 1 L₀ L₁` up to `max a b - (1 * a + (1 - 1) * b) = max (b - a) 0`, use
`Integrable.congr`), the right one by `integrable_prior_add_eval`, and pointwise
`max (b - a) 0 ≤ max (p - a) 0 + max (b - p) 0` (`max_le`, `le_max_left`, `le_max_right`,
`linarith`). -/
theorem firstBest_one_le_integral_add :
    firstBest 1 L₀ L₁ ≤ ∫ v, max (v - p) 0 ∂L₁.law + ∫ s, max (p - s) 0 ∂L₀.law := by
  have hint : Integrable (fun θ : Fin 2 → ℝ => max (θ 1 - θ 0) 0) (prior L₀ L₁) := by
    refine (integrable_firstBest 1 L₀ L₁).congr (ae_of_all _ fun θ => ?_)
    show max (θ 0) (θ 1) - (1 * θ 0 + (1 - 1) * θ 1) = max (θ 1 - θ 0) 0
    rcases le_total (θ 0) (θ 1) with h | h
    · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
  have hsum := integrable_prior_add_eval L₀ L₁ (integrable_max_price_sub p L₀)
    (integrable_max_sub_price p L₁)
  have hpt : ∀ θ : Fin 2 → ℝ, max (θ 1 - θ 0) 0 ≤ max (p - θ 0) 0 + max (θ 1 - p) 0 := by
    intro θ
    have h1 := le_max_left (p - θ 0) 0
    have h2 := le_max_left (θ 1 - p) 0
    have h3 := le_max_right (p - θ 0) 0
    have h4 := le_max_right (θ 1 - p) 0
    exact max_le (by linarith) (by linarith)
  have hmono := integral_mono hint hsum hpt
  rw [integral_prior_add_eval L₀ L₁ (integrable_max_price_sub p L₀)
    (integrable_max_sub_price p L₁)] at hmono
  rw [firstBest_one, add_comm]
  exact hmono

variable {L₀ L₁ p}

/-- If `0 ≤ c ≤ P(v₀ ≤ p)` and `c ≤ P(v₁ ≥ p) = 1 - L₁.cdfLeft p`, the posted price `p` has
gains at least `c` times the first best at the share `1`. -/
theorem mul_firstBest_one_le_postedGains {c : ℝ} (hc : 0 ≤ c) (h₀ : c ≤ L₀.cdf p)
    (h₁ : c ≤ 1 - L₁.cdfLeft p) : c * firstBest 1 L₀ L₁ ≤ postedGains L₀ L₁ p := by
  have hA : 0 ≤ ∫ v, max (v - p) 0 ∂L₁.law := integral_nonneg fun _ => le_max_right _ _
  have hB : 0 ≤ ∫ s, max (p - s) 0 ∂L₀.law := integral_nonneg fun _ => le_max_right _ _
  have h := firstBest_one_le_integral_add L₀ L₁ p
  rw [postedGains_eq]
  nlinarith [mul_le_mul_of_nonneg_left h hc, mul_le_mul_of_nonneg_right h₀ hA,
    mul_le_mul_of_nonneg_right h₁ hB]

/-- Sanity check: the gain of the posted price at a profile where trade takes place is the
difference of the values. -/
example (θ : Fin 2 → ℝ) (h₀ : θ 0 ≤ p) (h₁ : p ≤ θ 1) :
    (if θ 0 ≤ p ∧ p ≤ θ 1 then θ 1 - θ 0 else 0) = θ 1 - θ 0 := by
  simp [h₀, h₁]

end LawTwoPartner

end Auctions
