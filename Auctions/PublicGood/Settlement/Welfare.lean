/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.SecondMoment
import Auctions.PublicGood.Settlement.Basic

/-!
# Realized and potential gains from trade in the settlement problem

Operating the plant at the profile `x` creates the surplus `R - ∑ i, x i`.  An operating rule
`p` realizes the expected gains `Settlement.gains G R p = E[p x * (R - ∑ i, x i)]`; the first
best (operate when `∑ i, x i ≤ R`, Rob's (2.5)) realizes
`Settlement.potentialGains G R = E[max (R - ∑ i, x i) 0]`, Rob's `V(n)` (1989, (5.3)).  For a
settlement mechanism the realized gains are the firm's expected profit plus the residents'
expected utilities (`expectedProfit_add_sum_integral_truthfulUtility`), Rob's
`U_0 + ∑ i, U_i`, so `gains / potentialGains` is his welfare ratio `W²` (p. 323).

This file has the facts that hold for any family of distributions; the limits for identically
distributed damages are in `Auctions.PublicGood.Settlement.WelfareLimit`.

## Main definitions

* `Settlement.gains G R p`, `Settlement.potentialGains G R`.
* `Settlement.efficientRule R`: the first-best rule.

## Main statements

* `gains_efficientRule`, `gains_le_potentialGains`: the first best realizes the potential
  gains, and no rule realizes more.
* `sub_sum_mean_le_potentialGains`: `R - ∑ i, (G i).mean ≤ potentialGains G R`.
* `abs_gains_le`: `|gains G R p| ≤ B * buildProb G p` when `|R - ∑ i, x i| ≤ B` on the box.
* `gains_eq_sub_sum`, `integral_truthfulUtility_eq`,
  `expectedProfit_add_sum_integral_truthfulUtility`: the welfare identity.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Settlement

variable {ι : Type*} [Fintype ι]

section Defs

variable (G : ι → ValueDistribution) (R : ℝ)

/-- The expected gains from trade realized by the operating rule `p` when operating is worth
`R` to the firm: `E[p x * (R - ∑ i, x i)]`. -/
noncomputable def gains (p : (ι → ℝ) → unitInterval) : ℝ :=
  ∫ x, (p x : ℝ) * (R - ∑ i, x i) ∂(env G).prior

/-- The potential gains from trade `E[max (R - ∑ i, x i) 0]`: Rob's `V(n)` (1989, (5.3)). -/
noncomputable def potentialGains : ℝ :=
  ∫ x, max (R - ∑ i, x i) 0 ∂(env G).prior

/-- The first-best rule (Rob 1989, (2.5)): operate the plant when the sum of the damages is at
most the profit. -/
noncomputable def efficientRule (x : ι → ℝ) : unitInterval :=
  if ∑ i, x i ≤ R then 1 else 0

variable {R} in
@[simp]
theorem efficientRule_of_le {x : ι → ℝ} (h : ∑ i, x i ≤ R) : efficientRule R x = 1 := by
  simp [efficientRule, h]

variable {R} in
@[simp]
theorem efficientRule_of_lt {x : ι → ℝ} (h : R < ∑ i, x i) : efficientRule R x = 0 := by
  simp [efficientRule, not_le.2 h]

theorem measurable_efficientRule : Measurable (efficientRule (ι := ι) R) :=
  Measurable.ite (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
    measurable_const) measurable_const measurable_const

theorem potentialGains_nonneg : 0 ≤ potentialGains G R :=
  integral_nonneg fun _ => le_max_right _ _

theorem measurable_sub_sum : Measurable fun x : ι → ℝ => R - ∑ i, x i :=
  measurable_const.sub (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)

/-- The surplus `R - ∑ i, x i` is bounded on the type box.

Proof sketch. Take `B = |R| + ∑ i, max |(G i).lo| |(G i).hi|`: `abs_sub`,
`Finset.abs_sum_le_sum_abs`, `Finset.sum_le_sum` and `abs_le_max_abs_abs` with
`(mem_typeBox_iff G).1 hx i`. -/
theorem exists_abs_sub_sum_le : ∃ B, ∀ x ∈ (env G).typeBox, |R - ∑ i, x i| ≤ B := by
  refine ⟨|R| + ∑ i, max |(G i).lo| |(G i).hi|, fun x hx => ?_⟩
  refine (abs_sub _ _).trans (add_le_add_right ?_ _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have h := (mem_typeBox_iff G).1 hx i
  exact abs_le_max_abs_abs h.1 h.2

/-- The surplus is integrable for the prior.

Proof sketch. `Environment.integrable_of_abs_le_on_typeBox` with `measurable_sub_sum R` and
the bound of `exists_abs_sub_sum_le`. -/
theorem integrable_sub_sum : Integrable (fun x : ι → ℝ => R - ∑ i, x i) (env G).prior := by
  obtain ⟨B, hB⟩ := exists_abs_sub_sum_le G R
  exact (env G).integrable_of_abs_le_on_typeBox (measurable_sub_sum R) hB

/-- The expected surplus of always operating.

Proof sketch. `integral_sub (integrable_const R) _`, `integral_const`, `probReal_univ`, and
`MeasureTheory.integral_sum_comp_eval_pi` with `X i = id` and `(G i).integrable_id_law`
(`prior_eq`); `(G i).mean` is `∫ u, u ∂(G i).law` by definition. -/
theorem integral_sub_sum : ∫ x, (R - ∑ i, x i) ∂(env G).prior = R - ∑ i, (G i).mean := by
  have hsum := MeasureTheory.integral_sum_comp_eval_pi (μ := fun i => (G i).law)
    (X := fun _ u => u) fun i => (G i).integrable_id_law
  rw [integral_sub (integrable_const R), integral_const, probReal_univ, one_smul, prior_eq, hsum]
  · rfl
  · rw [prior_eq]
    exact integrable_finsetSum _ fun i _ =>
      MeasureTheory.integrable_comp_eval_pi (X := fun _ u => u) (G i).integrable_id_law

/-- The potential gains are at least the expected surplus of always operating.

Proof sketch. `integral_sub_sum` from right to left, then `integral_mono`
(`integrable_sub_sum`, and `(integrable_sub_sum G R).sup (integrable_const 0)` or
`Integrable.pos_part`) with `le_max_left`. -/
theorem sub_sum_mean_le_potentialGains : R - ∑ i, (G i).mean ≤ potentialGains G R := by
  rw [← integral_sub_sum]
  exact integral_mono (integrable_sub_sum G R)
    ((integrable_sub_sum G R).sup (integrable_const 0)) fun _ => le_max_left _ _

/-- The first-best rule realizes the potential gains.

Proof sketch. `integral_congr_ae` (in fact pointwise): if `∑ i, x i ≤ R` the rule is `1`
(`efficientRule_of_le`, `Set.Icc.coe_one`, `one_mul`) and `max (R - ∑) 0 = R - ∑`
(`max_eq_left`, `sub_nonneg`); otherwise the rule is `0` (`efficientRule_of_lt`,
`Set.Icc.coe_zero`, `zero_mul`) and the maximum is `0` (`max_eq_right`). -/
theorem gains_efficientRule : gains G R (efficientRule R) = potentialGains G R := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases h : ∑ i, x i ≤ R
  · simp [efficientRule_of_le h, max_eq_left (sub_nonneg.2 h)]
  · have h' := not_le.1 h
    simp [efficientRule_of_lt h', max_eq_right (sub_nonpos.2 h'.le)]

variable {p : (ι → ℝ) → unitInterval}

/-- No operating rule realizes more than the potential gains.

Proof sketch. `integral_mono` (`integrable_coe_mul G hp (measurable_sub_sum R)` with
`exists_abs_sub_sum_le`; the positive part of `integrable_sub_sum`): pointwise
`p x * a ≤ max a 0` for `0 ≤ p x ≤ 1`, by cases on the sign of `a`
(`mul_le_of_le_one_left`, `mul_nonpos_of_nonneg_of_nonpos`, `le_max_left`, `le_max_right`). -/
theorem gains_le_potentialGains (hp : Measurable p) : gains G R p ≤ potentialGains G R := by
  obtain ⟨B, hB⟩ := exists_abs_sub_sum_le G R
  refine integral_mono (integrable_coe_mul G hp (measurable_sub_sum R) hB)
    ((integrable_sub_sum G R).sup (integrable_const 0)) fun x => ?_
  rcases le_total 0 (R - ∑ i, x i) with ha | ha
  · exact (mul_le_of_le_one_left ha (p x).2.2).trans (le_max_left _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos (p x).2.1 ha).trans (le_max_right _ _)

variable {G R} in
/-- If the surplus is at most `B` in absolute value on the type box, the realized gains are at
most `B` times the probability of operating, in absolute value.

Proof sketch. `abs_integral_le_integral_abs`, then `integral_mono_ae`
(`(integrable_coe_mul G hp (measurable_sub_sum R) hB).abs`, `(integrable_coe G hp).const_mul B`)
on `(env G).ae_mem_typeBox`: `|p x * a| = p x * |a| ≤ B * p x` (`abs_mul`,
`abs_of_nonneg (p x).2.1`, `mul_comm`, `mul_le_mul_of_nonneg_right`); finally
`integral_const_mul` and `buildProb_def`. -/
theorem abs_gains_le (hp : Measurable p) {B : ℝ}
    (hB : ∀ x ∈ (env G).typeBox, |R - ∑ i, x i| ≤ B) :
    |gains G R p| ≤ B * buildProb G p := by
  rw [buildProb_def, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae
    (integrable_coe_mul G hp (measurable_sub_sum R) hB).abs
    ((integrable_coe G hp).const_mul B) ?_)
  filter_upwards [(env G).ae_mem_typeBox] with x hx
  rw [abs_mul, abs_of_nonneg (p x).2.1, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB x hx) (p x).2.1

end Defs

section Identity

variable {G : ι → ValueDistribution}

/-- The realized gains are the firm's expected gross profit minus the expected damages that
the residents bear: `E[p x * (R - ∑ i, x i)] = R * E[p x] - ∑ i, E[p x * x i]`.

Proof sketch. Unfold `gains` and `buildProb`.  Pointwise
`p x * (R - ∑ i, x i) = R * p x - ∑ i, p x * x i` (`mul_sub`, `Finset.mul_sum`, `mul_comm`),
so `integral_congr_ae` (in fact `funext`), then `integral_sub`, `integral_const_mul` and
`integral_finsetSum`.  Integrability: `(integrable_coe G hp).const_mul R`, and for each `i`
`integrable_coe_mul G hp (measurable_pi_apply i)` with the bound `max |(G i).lo| |(G i).hi|`
on the type box (`abs_le_max_abs_abs` with `(mem_typeBox_iff G).1 hx i`). -/
theorem gains_eq_sub_sum {p : (ι → ℝ) → unitInterval} (hp : Measurable p) (R : ℝ) :
    gains G R p = R * buildProb G p - ∑ i, ∫ x, (p x : ℝ) * x i ∂(env G).prior := by
  have hi : ∀ i, Integrable (fun x : ι → ℝ => (p x : ℝ) * x i) (env G).prior := fun i =>
    integrable_coe_mul G hp (measurable_pi_apply i) (B := max |(G i).lo| |(G i).hi|)
      fun x hx => abs_le_max_abs_abs ((mem_typeBox_iff G).1 hx i).1 ((mem_typeBox_iff G).1 hx i).2
  have hpt : (fun x : ι → ℝ => (p x : ℝ) * (R - ∑ i, x i)) =
      fun x => R * (p x : ℝ) - ∑ i, (p x : ℝ) * x i := by
    funext x
    rw [mul_sub, Finset.mul_sum, mul_comm]
  rw [gains, hpt, integral_sub ((integrable_coe G hp).const_mul R) (integrable_finsetSum _
    fun i _ => hi i), integral_const_mul, integral_finsetSum _ fun i _ => hi i, buildProb_def]

variable [DecidableEq ι]

/-- The ex ante expected utility of a resident is the expected compensation minus the expected
damage borne: Rob's `U_i = E[c_i x - p x * x_i]`.

Proof sketch. `Mechanism.integral_truthfulUtility` for the resident `i` (`env_μ`) gives
`∫ x, (env G).value i (S.alloc x) (x i) ∂prior - S.expectedPayment i`; `value_eq` under the
integral and `integral_neg` make the first term `-∫ x, S.alloc x * x i`, and
`expectedCompensation_eq_neg` rewrites the second; conclude with `ring`. -/
theorem integral_truthfulUtility_eq (S : Mechanism (env G)) (i : ι) :
    ∫ t, S.truthfulUtility i t ∂(G i).law =
      expectedCompensation S i - ∫ x, (S.alloc x : ℝ) * x i ∂(env G).prior := by
  have h := S.integral_truthfulUtility i
  simp only [env_μ, value_eq, integral_neg] at h
  rw [h, expectedCompensation_eq_neg]
  ring

/-- **The welfare identity.**  The firm's expected profit plus the residents' ex ante expected
utilities equals the realized gains from trade of the operating rule: compensations are
transfers and cancel.  In Rob's notation, `U_0 + ∑ i, U_i = E[p x * (R - ∑ i, x i)]`.

Proof sketch. `gains_eq_sub_sum` for `S.alloc`, the definition of `expectedProfit` and
`integral_truthfulUtility_eq` for each resident; the expected compensations cancel
(`Finset.sum_sub_distrib`, `ring`). -/
theorem expectedProfit_add_sum_integral_truthfulUtility (S : Mechanism (env G)) (R : ℝ) :
    expectedProfit S R + ∑ i, ∫ t, S.truthfulUtility i t ∂(G i).law = gains G R S.alloc := by
  rw [gains_eq_sub_sum S.measurable_alloc R, expectedProfit]
  simp only [integral_truthfulUtility_eq, Finset.sum_sub_distrib]
  ring

end Identity

end Settlement

end Auctions
