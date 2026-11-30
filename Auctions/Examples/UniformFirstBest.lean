/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Examples.UniformDoubleAuction

/-!
# Example: first-best gains from trade with uniform types

With a cost and a value independent and uniform on `[0, 1]`, trading whenever the value is at
least the cost (the trade rule `tradeRule U U 0`, which is efficient but not implementable with
a balanced budget) gives expected gains `E[max (v - c) 0] = 1 / 6`
(`BilateralTrade.Uniform.gains_tradeRule_zero`), and no trade rule gives more
(`BilateralTrade.Uniform.gains_le_one_sixth`).  Since the second-best gains are `9 / 64`
(`BilateralTrade.Uniform.gains_linearMechanism`, `BilateralTrade.Uniform.gains_le`), the best
incentive compatible, individually rational, budget balanced mechanism realizes exactly the
fraction `(9 / 64) / (1 / 6) = 27 / 32` of the first-best gains
(`BilateralTrade.Uniform.gains_linearMechanism_div`,
`BilateralTrade.Uniform.gains_le_mul_firstBest`).
-/

open MeasureTheory Set

namespace Auctions

namespace BilateralTrade

namespace Uniform

/-- With uniform types, `tradeRule U U 0` trades exactly when the value is at least the cost.

Proof sketch. As `tradeRule_third_eq_one_iff`: `tradeRule_eq_one_iff`, `mem_typeBox_iff`,
`virtualCost_eq`, `virtualValue_eq` at `α = 0`; `constructor <;> intro h <;> linarith`. -/
theorem tradeRule_zero_eq_one_iff {θ : Fin 2 → ℝ} (hθ : θ ∈ (env U U).typeBox) :
    tradeRule U U 0 θ = 1 ↔ θ 0 ≤ θ 1 := by
  rw [mem_typeBox_iff] at hθ
  rw [tradeRule_eq_one_iff, virtualCost_eq _ hθ.1, virtualValue_eq _ hθ.2]
  constructor <;> intro h <;> linarith

/-- On the type box the gains realized by `tradeRule U U 0` are the positive part of the
difference between value and cost.

Proof sketch. `by_cases h : θ 0 ≤ θ 1`.  If so the rule is `1`
(`tradeRule_zero_eq_one_iff`), `mul_one`, `max_eq_left (sub_nonneg.2 h)`.  If not, the rule is
not `1`, so it is `0` (unfold `tradeRule`: it is an `ite` with values `1` and `0`; `split_ifs`),
`mul_zero`, `max_eq_right`. -/
theorem sub_mul_tradeRule_zero {θ : Fin 2 → ℝ} (hθ : θ ∈ (env U U).typeBox) :
    (θ 1 - θ 0) * (tradeRule U U 0 θ : ℝ) = max (θ 1 - θ 0) 0 := by
  have key := tradeRule_zero_eq_one_iff hθ
  rw [tradeRule_eq_one_iff] at key
  unfold tradeRule
  split_ifs with h
  · simp [max_eq_left (sub_nonneg.2 (key.1 h))]
  · have h' : θ 1 < θ 0 := not_le.1 (mt key.2 h)
    simp [max_eq_right (sub_nonpos.2 h'.le)]

/-- The expectation of the positive part of the difference of a value `v ∈ [0, 1]` and a
uniform cost.

Proof sketch. Split `0..1` at `v` (`intervalIntegral.integral_add_adjacent_intervals`; the
integrand is continuous, `by fun_prop`).  On `[0, v]` it is `v - c`
(`intervalIntegral.integral_congr`, `max_eq_left`), with integral `v ^ 2 / 2`
(`intervalIntegral.integral_sub`, `integral_const`, `integral_id`); on `[v, 1]` it is `0`
(`max_eq_right`).  Model: `integral_max_sub_sq`. -/
theorem integral_max_sub {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∫ c in (0 : ℝ)..1, max (v - c) 0 = v ^ 2 / 2 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun c : ℝ => max (v - c) 0) volume a b :=
    fun a b => (by fun_prop : Continuous fun c : ℝ => max (v - c) 0).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := v) (hint _ _) (hint _ _)]
  have h1 : ∫ c in (0 : ℝ)..v, max (v - c) 0 = ∫ c in (0 : ℝ)..v, (v - c) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le hv.1] at hc
    simp only [max_eq_left (sub_nonneg.mpr hc.2)]
  have h2 : ∫ c in v..1, max (v - c) 0 = ∫ c in v..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le hv.2] at hc
    simp only [max_eq_right (sub_nonpos.mpr hc.1)]
  rw [h1, h2, intervalIntegral.integral_sub intervalIntegrable_const
    intervalIntegral.intervalIntegrable_id, intervalIntegral.integral_const, integral_id,
    intervalIntegral.integral_zero, add_zero, smul_eq_mul]
  ring

/-- The positive part of value minus cost is integrable for the uniform prior: it is
continuous and bounded by `1` on the type box. -/
theorem integrable_max_sub :
    Integrable (fun θ : Fin 2 → ℝ => max (θ 1 - θ 0) 0) (env U U).prior := by
  refine (env U U).integrable_of_abs_le_on_typeBox (B := 1) (by fun_prop) fun θ hθ => ?_
  rw [mem_typeBox_iff] at hθ
  change θ 0 ∈ Icc (0 : ℝ) 1 ∧ θ 1 ∈ Icc (0 : ℝ) 1 at hθ
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hθ
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith) zero_le_one

/-- The expected positive part of value minus cost, as an iterated integral.

Proof sketch. Let `f θ = max (θ 1 - θ 0) 0`, measurable and bounded by `1` on the type box
(`Environment.integrable_of_abs_le_on_typeBox`).  `integral_interim` at the buyer `i = 1`
gives `∫ θ, f θ ∂prior = ∫ v, interim μ f 1 v ∂U.law`; and
`interim μ f 1 v = ∫ θ, max (v - θ 0) 0 ∂prior` (`interim_def`, `Function.update_self`,
`Function.update_of_ne`), which is `∫ c, max (v - c) 0 ∂U.law` by
`Environment.integral_eval_prior`.  Both `U.law`-integrals become interval integrals by
`ValueDistribution.integral_uniform_law`. -/
theorem integral_max_sub_prior :
    ∫ θ, max (θ 1 - θ 0) 0 ∂(env U U).prior =
      ∫ v in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, max (v - c) 0 := by
  have hint : ∀ v, interim (env U U).μ (fun θ : Fin 2 → ℝ => max (θ 1 - θ 0) 0) 1 v =
      ∫ c in (0 : ℝ)..1, max (v - c) 0 := by
    intro v
    rw [interim_def]
    simp only [Function.update_self,
      Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide)]
    rw [show Measure.pi (env U U).μ = (env U U).prior from rfl,
      (env U U).integral_eval_prior 0 (h := fun c => max (v - c) 0) (by fun_prop), env_μ_zero,
      ValueDistribution.integral_uniform_law]
  have h := integral_interim (env U U).μ integrable_max_sub 1
  rw [show Measure.pi (env U U).μ = (env U U).prior from rfl] at h
  rw [← h]
  simp only [hint]
  rw [env_μ_one, ValueDistribution.integral_uniform_law]

/-- With a cost and a value uniform on `[0, 1]`, the expected positive part of value minus
cost is `1 / 6`.

Proof sketch. `integral_max_sub_prior`; `intervalIntegral.integral_congr` with
`integral_max_sub` (`uIcc_of_le zero_le_one`); `integral_pow` and `norm_num`. -/
theorem integral_max_sub_prior_eq : ∫ θ, max (θ 1 - θ 0) 0 ∂(env U U).prior = 1 / 6 := by
  rw [integral_max_sub_prior, intervalIntegral.integral_congr (g := fun v : ℝ => v ^ 2 / 2)
    fun v hv => integral_max_sub (by rwa [uIcc_of_le zero_le_one] at hv),
    intervalIntegral.integral_div, integral_pow]
  norm_num

/-- **Headline.**  With uniform types, trading whenever the value is at least the cost yields
expected gains from trade `1 / 6`.

Proof sketch. Unfold `gains`; `integral_congr_ae` with `(env U U).ae_mem_typeBox` and
`sub_mul_tradeRule_zero`; then `integral_max_sub_prior_eq`. -/
theorem gains_tradeRule_zero : gains U U (tradeRule U U 0) = 1 / 6 := by
  unfold gains
  rw [integral_congr_ae ((env U U).ae_mem_typeBox.mono fun θ hθ => sub_mul_tradeRule_zero hθ)]
  exact integral_max_sub_prior_eq

/-- No trade rule, measurable or not, has expected gains above the first best `1 / 6`.

Proof sketch. If `θ ↦ (θ 1 - θ 0) * p θ` is not integrable its integral is `0`
(`integral_undef`) and `0 ≤ 1 / 6`.  Otherwise `integral_mono_ae` against
`θ ↦ max (θ 1 - θ 0) 0` (integrable: measurable and bounded on the type box): pointwise,
`(θ 1 - θ 0) * p θ ≤ max (θ 1 - θ 0) 0` because `0 ≤ p θ ≤ 1` (`unitInterval.nonneg`,
`unitInterval.le_one`; cases on the sign of `θ 1 - θ 0`, `nlinarith`).  Conclude with
`integral_max_sub_prior_eq`. -/
theorem gains_le_one_sixth (p : (Fin 2 → ℝ) → unitInterval) : gains U U p ≤ 1 / 6 := by
  rw [← integral_max_sub_prior_eq, gains]
  by_cases hi : Integrable (fun θ : Fin 2 → ℝ => (θ 1 - θ 0) * (p θ : ℝ)) (env U U).prior
  · refine integral_mono hi integrable_max_sub fun θ => ?_
    have h0 : (0 : ℝ) ≤ p θ := unitInterval.nonneg _
    have h1 : (p θ : ℝ) ≤ 1 := unitInterval.le_one _
    rcases le_total 0 (θ 1 - θ 0) with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]; nlinarith
  · rw [integral_undef hi]
    exact integral_nonneg fun θ => le_max_right _ _

/-- **Headline.**  With uniform types the linear equilibrium of the double auction, which is
a second-best mechanism, realizes `27 / 32` of the first-best gains from trade. -/
theorem gains_linearMechanism_div :
    gains U U linearMechanism.alloc / gains U U (tradeRule U U 0) = 27 / 32 := by
  rw [gains_linearMechanism, gains_tradeRule_zero]
  norm_num

/-- **Headline.**  With uniform types every incentive compatible, individually rational,
budget balanced mechanism realizes at most `27 / 32` of the first-best gains from trade. -/
theorem gains_le_mul_firstBest {M : Mechanism (env U U)} (hBIC : M.IsBIC) (hIR : M.IsIR)
    (hBB : M.IsBudgetBalanced) :
    gains U U M.alloc ≤ 27 / 32 * gains U U (tradeRule U U 0) := by
  rw [gains_tradeRule_zero]
  exact (gains_le hBIC hIR hBB).trans (by norm_num)

end Uniform

end BilateralTrade

end Auctions
