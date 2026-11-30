/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Ratio

/-!
# The rent inequality for two partners with arbitrary value laws

Let `M` be a Bayesian incentive compatible, interim individually rational, ex post budget
balanced dissolution mechanism for the laws `L₀`, `L₁` and the share `r` of partner `0`.  Write
`Q₀`, `Q₁` for the interim slopes of the two partners: `Q₀ s = E[x(s, v₁)] - r` and
`Q₁ s = r - E[x(v₀, s)]`, where `x` is partner `0`'s final share.  Then

`∫ s in L₀.lo..L₀.hi, Q₀ s * P(v₀ ≥ s) - ∫ s in L₁.lo..L₁.hi, Q₁ s * P(v₁ < s) ≤ gains r M`

(`LawTwoPartner.rent_inequality`).  The proof uses the payoff formula at every type of the two
intervals (`Mechanism.IsBIC.integral_truthfulUtility_eq_lo` for partner `0`, anchored at the
lowest type, and `Mechanism.IsBIC.integral_truthfulUtility_eq_hi` for partner `1`, anchored at
the highest type), the participation constraints of these two types, and budget balance.

The file also records the exchange of integrals behind the use of the inequality: the integral
against the prior of a weight of one partner's own valuation times the net share `x - r` is the
integral against that partner's law of the weight times the interim slope
(`integral_prior_mul_slope_zero`, `integral_prior_mul_slope_one`).
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable {r : ℝ} {L₀ L₁ : ValueLaw} (M : Mechanism (env r L₀ L₁))

/-- The integrand of the gains is `(x - r) * (v₀ - v₁)`. -/
theorem gains_eq_integral_mul (x : (Fin 2 → ℝ) → unitInterval) :
    gains r L₀ L₁ x = ∫ θ, ((x θ : ℝ) - r) * (θ 0 - θ 1) ∂prior L₀ L₁ := by
  unfold gains
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only
  ring

/-- Under ex post budget balance the gains are the sum of the two partners' ex ante expected
utilities.

Proof sketch.  `Mechanism.integral_truthfulUtility M i` for `i = 0, 1` (the measure
`(env r L₀ L₁).μ i` is `Lᵢ.law` by `rfl`) expresses each expected utility as
`∫ θ, (env r L₀ L₁).value i (M.alloc θ) (θ i) ∂prior - M.expectedPayment i`.  The payments
cancel: `Mechanism.IsBudgetBalanced.sum_expectedPayment hBB` with `Fin.sum_univ_two`.  The two
value integrals add up to the gains: `integral_add` (`Mechanism.integrable_value_self M 0`,
`M 1`), and pointwise `Environment.value_def`, `env_q_zero`, `env_q_one`, `env_c`, `ring`. -/
theorem gains_eq_integral_truthfulUtility (hBB : M.IsBudgetBalanced) :
    gains r L₀ L₁ M.alloc =
      ∫ t, M.truthfulUtility 0 t ∂L₀.law + ∫ t, M.truthfulUtility 1 t ∂L₁.law := by
  have h0 := M.integral_truthfulUtility 0
  have h1 := M.integral_truthfulUtility 1
  have hP := hBB.sum_expectedPayment
  rw [Fin.sum_univ_two] at hP
  change ∫ t, M.truthfulUtility 0 t ∂L₀.law = _ at h0
  change ∫ t, M.truthfulUtility 1 t ∂L₁.law = _ at h1
  rw [h0, h1]
  have hsum := integral_add (Mechanism.integrable_value_self M 0) (Mechanism.integrable_value_self M 1)
  have hpt : (fun θ : Fin 2 → ℝ => (env r L₀ L₁).value 0 (M.alloc θ) (θ 0) +
      (env r L₀ L₁).value 1 (M.alloc θ) (θ 1)) =
      fun θ => ((M.alloc θ : ℝ) - r) * θ 0 + ((1 - (M.alloc θ : ℝ)) - (1 - r)) * θ 1 := by
    funext θ
    simp only [Environment.value_def, env_q_zero, env_q_one, env_c]
    ring
  rw [hpt] at hsum
  unfold gains
  rw [hsum]
  linarith

/-- **Rent inequality.**  For a Bayesian incentive compatible, interim individually rational, ex
post budget balanced mechanism, the gains are at least the integral of partner `0`'s interim
slope against the upper tail of `L₀` minus the integral of partner `1`'s interim slope against
the strict lower tail of `L₁`.

Proof sketch.  Rewrite the gains with `gains_eq_integral_truthfulUtility`.
`hBIC.integral_truthfulUtility_eq_lo 0` and `hBIC.integral_truthfulUtility_eq_hi 1` give the two
expected utilities as `M.truthfulUtility 0 L₀.lo + ∫ s in L₀.lo..L₀.hi, Q₀ s * L₀.law.real (Ici s)`
and `M.truthfulUtility 1 L₁.hi - ∫ s in L₁.lo..L₁.hi, Q₁ s * L₁.law.real (Iio s)` (the fields
`lo`, `hi`, `μ` of `env r L₀ L₁` unfold by `rfl`; use `change`/`show` or `erw`).  The two
anchor utilities are nonnegative by `hIR 0 _ (Environment.lo_mem_typeSet _ 0)` and
`hIR 1 _ (Environment.hi_mem_typeSet _ 1)`; `linarith`. -/
theorem rent_inequality (hBIC : M.IsBIC) (hIR : M.IsIR) (hBB : M.IsBudgetBalanced) :
    (∫ s in L₀.lo..L₀.hi, (env r L₀ L₁).interimSlope M.alloc 0 s * L₀.law.real (Ici s)) -
        ∫ s in L₁.lo..L₁.hi, (env r L₀ L₁).interimSlope M.alloc 1 s * L₁.law.real (Iio s) ≤
      gains r L₀ L₁ M.alloc := by
  have h0 := hBIC.integral_truthfulUtility_eq_lo 0
  have h1 := hBIC.integral_truthfulUtility_eq_hi 1
  have hIR0 := hIR 0 _ (Environment.lo_mem_typeSet _ 0)
  have hIR1 := hIR 1 _ (Environment.hi_mem_typeSet _ 1)
  change ∫ t, M.truthfulUtility 0 t ∂L₀.law = M.truthfulUtility 0 L₀.lo +
    ∫ s in L₀.lo..L₀.hi, (env r L₀ L₁).interimSlope M.alloc 0 s * L₀.law.real (Ici s) at h0
  change ∫ t, M.truthfulUtility 1 t ∂L₁.law = M.truthfulUtility 1 L₁.hi -
    ∫ s in L₁.lo..L₁.hi, (env r L₀ L₁).interimSlope M.alloc 1 s * L₁.law.real (Iio s) at h1
  change 0 ≤ M.truthfulUtility 0 L₀.lo at hIR0
  change 0 ≤ M.truthfulUtility 1 L₁.hi at hIR1
  rw [gains_eq_integral_truthfulUtility M hBB, h0, h1]
  linarith

/-- A weight of partner `0`'s own valuation times the net share, integrated against the prior,
is the weight times partner `0`'s interim slope integrated against `L₀`.

The weight is assumed measurable and bounded on the interval of `L₀`.

Proof sketch.  Let `F θ = g (θ 0) * ((M.alloc θ : ℝ) - r)`: measurable, and bounded by
`C * (1 + |r|)` on the type box (`mem_typeBox_iff`), hence integrable for the prior
(`Environment.integrable_of_abs_le_on_typeBox`).  The tower property `integral_interim (env r L₀ L₁).μ hF 0` gives
`∫ θ, F θ ∂prior = ∫ s, interim (env r L₀ L₁).μ F 0 s ∂L₀.law`.  For each `s`,
`interim_def` and `Function.update_self` give
`interim _ F 0 s = ∫ θ, g s * ((M.alloc (update θ 0 s) : ℝ) - r) ∂prior`, which is
`g s * interimSlope M.alloc 0 s` by `integral_const_mul`, `Environment.interimSlope`,
`interim_def` and `env_q_zero`. -/
theorem integral_prior_mul_slope_zero {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ s ∈ Icc L₀.lo L₀.hi, |g s| ≤ C) :
    ∫ θ, g (θ 0) * ((M.alloc θ : ℝ) - r) ∂prior L₀ L₁ =
      ∫ s, g s * (env r L₀ L₁).interimSlope M.alloc 0 s ∂L₀.law := by
  have hF : Measurable fun θ : Fin 2 → ℝ => g (θ 0) * ((M.alloc θ : ℝ) - r) :=
    (hg.comp (measurable_pi_apply 0)).mul
      ((measurable_subtype_coe.comp M.measurable_alloc).sub_const _)
  have hint : Integrable (fun θ : Fin 2 → ℝ => g (θ 0) * ((M.alloc θ : ℝ) - r))
      (Measure.pi (env r L₀ L₁).μ) := by
    refine (env r L₀ L₁).integrable_of_abs_le_on_typeBox hF (B := C * (1 + |r|)) fun θ hθ => ?_
    have h1 := hC _ (mem_typeBox_iff.1 hθ).1
    have h2 : |(M.alloc θ : ℝ) - r| ≤ 1 + |r| :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (M.alloc θ).2.1]; linarith [(M.alloc θ).2.2])
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have htower := integral_interim (env r L₀ L₁).μ hint 0
  change ∫ θ, _ ∂Measure.pi (env r L₀ L₁).μ = _
  rw [← htower]
  change ∫ s, _ ∂L₀.law = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [interim_def, Environment.interimSlope, update_self, env_q_zero]
  rw [integral_const_mul]

/-- A weight of partner `1`'s own valuation times the net share, integrated against the prior,
is minus the weight times partner `1`'s interim slope integrated against `L₁` (partner `1`'s
slope is `r - x`).

Proof sketch.  As `integral_prior_mul_slope_zero`, with the coordinate `1`, `env_q_one` and
`integral_neg`: `g s * ∫ θ, ((M.alloc (update θ 1 s) : ℝ) - r) ∂prior =
-(g s * interimSlope M.alloc 1 s)`. -/
theorem integral_prior_mul_slope_one {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ s ∈ Icc L₁.lo L₁.hi, |g s| ≤ C) :
    ∫ θ, g (θ 1) * ((M.alloc θ : ℝ) - r) ∂prior L₀ L₁ =
      -∫ s, g s * (env r L₀ L₁).interimSlope M.alloc 1 s ∂L₁.law := by
  have hF : Measurable fun θ : Fin 2 → ℝ => g (θ 1) * ((M.alloc θ : ℝ) - r) :=
    (hg.comp (measurable_pi_apply 1)).mul
      ((measurable_subtype_coe.comp M.measurable_alloc).sub_const _)
  have hint : Integrable (fun θ : Fin 2 → ℝ => g (θ 1) * ((M.alloc θ : ℝ) - r))
      (Measure.pi (env r L₀ L₁).μ) := by
    refine (env r L₀ L₁).integrable_of_abs_le_on_typeBox hF (B := C * (1 + |r|)) fun θ hθ => ?_
    have h1 := hC _ (mem_typeBox_iff.1 hθ).2
    have h2 : |(M.alloc θ : ℝ) - r| ≤ 1 + |r| :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (M.alloc θ).2.1]; linarith [(M.alloc θ).2.2])
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have htower := integral_interim (env r L₀ L₁).μ hint 1
  change ∫ θ, _ ∂Measure.pi (env r L₀ L₁).μ = _
  rw [← htower, ← integral_neg]
  change ∫ s, _ ∂L₁.law = _
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [interim_def, Environment.interimSlope, update_self, env_q_one]
  rw [← integral_const_mul, ← integral_neg]
  congr 1
  funext θ
  ring

/-- Sanity check: the interim slope of partner `0` is the interim expectation of the net share
`x - r`, and that of partner `1` the interim expectation of `r - x`. -/
example (s : ℝ) :
    (env r L₀ L₁).interimSlope M.alloc 0 s =
        interim (env r L₀ L₁).μ (fun θ => (M.alloc θ : ℝ) - r) 0 s ∧
      (env r L₀ L₁).interimSlope M.alloc 1 s =
        interim (env r L₀ L₁).μ (fun θ => r - (M.alloc θ : ℝ)) 1 s := by
  simp [Environment.interimSlope]

end LawTwoPartner

end Auctions
