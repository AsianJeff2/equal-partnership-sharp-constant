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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
