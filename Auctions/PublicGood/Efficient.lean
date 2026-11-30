/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.SecondMoment
import Auctions.PublicGood.Basic

/-!
# The efficient benchmark for a public good

When a public good costs `C`, the surplus of providing it with probability `x` at the profile
`θ` is `x * (∑ i, θ i - C)`.  It is maximized by the *threshold rule*
`PublicGood.thresholdRule C`, which provides the good exactly when the sum of the values
covers the cost (`mul_sub_le_thresholdRule_mul_sub`).

With `n` agents whose values are independent with distribution `F` and a cost `c` per agent
below the mean value, `c < F.mean`, the threshold rule provides the good with probability
tending to one as `n` grows (`tendsto_provisionProb_thresholdRule`): by Chebyshev's inequality
the probability that the sum of the values falls below `n * c` is at most
`Var[v] / (n * (F.mean - c) ^ 2)` (`measureReal_sum_lt_le`).

This is the benchmark against which the free-rider theorem
(`Auctions.PublicGood.tendsto_provisionProb_zero`) is read: when `F.lo < c < F.mean`, efficient
provision has probability tending to one, while every incentive compatible, individually
rational mechanism that covers the cost provides the good with probability tending to zero.
Nothing in the proof of that theorem depends on this file.
-/

open MeasureTheory Filter Topology Set
open scoped ProbabilityTheory

namespace Auctions

namespace PublicGood

section Rule

variable {ι : Type*} [Fintype ι]

/-- The first-best provision rule for a public good of cost `C`: provide the good exactly when
the sum of the values is at least the cost. -/
noncomputable def thresholdRule (C : ℝ) (θ : ι → ℝ) : unitInterval :=
  if C ≤ ∑ i, θ i then 1 else 0

@[simp]
theorem thresholdRule_of_le {C : ℝ} {θ : ι → ℝ} (h : C ≤ ∑ i, θ i) : thresholdRule C θ = 1 := by
  simp [thresholdRule, h]

@[simp]
theorem thresholdRule_of_lt {C : ℝ} {θ : ι → ℝ} (h : ∑ i, θ i < C) : thresholdRule C θ = 0 := by
  simp [thresholdRule, not_le.2 h]

theorem measurable_thresholdRule (C : ℝ) : Measurable (thresholdRule (ι := ι) C) :=
  Measurable.ite (measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)) measurable_const measurable_const

/-- **The threshold rule is efficient**: at every profile it maximizes the surplus
`x * (∑ i, θ i - C)` over all provision probabilities `x`.

Proof sketch. Cases on `C ≤ ∑ i, θ i`.  If so, the rule is `1` (`thresholdRule_of_le`,
`Set.Icc.coe_one`) and `x * s ≤ 1 * s` for `s ≥ 0` because `x ≤ 1`
(`mul_le_mul_of_nonneg_right x.2.2`).  If not, the rule is `0` (`thresholdRule_of_lt`,
`Set.Icc.coe_zero`) and `x * s ≤ 0` for `s ≤ 0` because `0 ≤ x` (`mul_nonpos_of_nonneg_of_nonpos`
or `nlinarith [x.2.1]`). -/
theorem mul_sub_le_thresholdRule_mul_sub (C : ℝ) (x : unitInterval) (θ : ι → ℝ) :
    (x : ℝ) * (∑ i, θ i - C) ≤ (thresholdRule C θ : ℝ) * (∑ i, θ i - C) := by
  by_cases h : C ≤ ∑ i, θ i
  · rw [thresholdRule_of_le h, Set.Icc.coe_one, one_mul]
    exact mul_le_of_le_one_left (sub_nonneg.2 h) x.2.2
  · rw [thresholdRule_of_lt (not_le.1 h), Set.Icc.coe_zero, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos x.2.1 (by linarith [not_le.1 h])

/-- The provision probability of the threshold rule is the probability that the sum of the
values covers the cost.

Proof sketch. Unfold `provisionProb`.  The integrand is the indicator of
`{θ | C ≤ ∑ i, θ i}` with value `1` (`funext`, cases on membership with `thresholdRule_of_le`,
`thresholdRule_of_lt`, `Set.indicator_of_mem`, `Set.indicator_of_notMem`), a measurable set
(`measurableSet_le`), so `MeasureTheory.integral_indicator_one` gives its measure. -/
theorem provisionProb_thresholdRule (F : ι → ValueDistribution) (C : ℝ) :
    provisionProb F (thresholdRule C) = (env F).prior.real {θ | C ≤ ∑ i, θ i} := by
  have hf : (fun θ => (thresholdRule C θ : ℝ)) = {θ : ι → ℝ | C ≤ ∑ i, θ i}.indicator 1 := by
    funext θ
    by_cases h : C ≤ ∑ i, θ i
    · rw [Set.indicator_of_mem (by exact h), thresholdRule_of_le h]; rfl
    · rw [Set.indicator_of_notMem (by exact h), thresholdRule_of_lt (not_le.1 h)]; rfl
  rw [provisionProb_def, hf, integral_indicator_one]
  exact measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)

end Rule

section Iid

variable (F : ValueDistribution)

/-- The expected sum of `n` values with distribution `F`.

Proof sketch. `MeasureTheory.integral_sum_comp_eval_pi` with `X _ v = v` and
`F.integrable_id_law`; `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`,
`nsmul_eq_mul`; `ValueDistribution.mean` unfolds by `rfl`. -/
theorem integral_sum_iid (n : ℕ) :
    ∫ θ, ∑ i, θ i ∂(Measure.pi fun _ : Fin n => F.law) = n * F.mean := by
  rw [integral_sum_comp_eval_pi (X := fun _ (v : ℝ) => v) fun _ => F.integrable_id_law]
  simp [ValueDistribution.mean]

/-- The variance of the sum of `n` independent values with distribution `F`.

Proof sketch. `ProbabilityTheory.variance_sum_comp_eval_pi` with `X _ v = v` and
`F.memLp_id_law 2`; `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`,
`nsmul_eq_mul`. -/
theorem variance_sum_iid (n : ℕ) :
    Var[fun θ : Fin n → ℝ => ∑ i, θ i; Measure.pi fun _ : Fin n => F.law] =
      n * Var[fun v : ℝ => v; F.law] := by
  rw [ProbabilityTheory.variance_sum_comp_eval_pi (X := fun _ (v : ℝ) => v)
    fun _ => F.memLp_id_law 2]
  simp

variable {F} {c : ℝ}

/-- **Chebyshev's inequality for the sum of the values.**  If the cost per agent is below the
mean value, the probability that the sum of `n` values falls short of `n * c` is at most
`Var[v] / (n * (F.mean - c) ^ 2)`.

Proof sketch. `ProbabilityTheory.measureReal_lt_le_variance_div_sq` for `S θ = ∑ i, θ i`
(`MeasureTheory.memLp_sum_comp_eval_pi` with `F.memLp_id_law 2`) and `a = n * c`, which is
below the mean `n * F.mean` of `S` (`integral_sum_iid`, `mul_lt_mul_of_pos_left`).  Rewrite
the mean and the variance with `integral_sum_iid` and `variance_sum_iid`; then
`n * V / (n * F.mean - n * c) ^ 2 = V / (n * (F.mean - c) ^ 2)` by `← mul_sub` and
`field_simp` with `(sub_pos.2 hc).ne'`. -/
theorem measureReal_sum_lt_le {n : ℕ} (hn : 0 < n) (hc : c < F.mean) :
    (Measure.pi fun _ : Fin n => F.law).real {θ | ∑ i, θ i < n * c} ≤
      Var[fun v : ℝ => v; F.law] / (n * (F.mean - c) ^ 2) := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hS := memLp_sum_comp_eval_pi (μ := fun _ : Fin n => F.law) (X := fun _ (v : ℝ) => v)
    fun _ => F.memLp_id_law 2
  have hmean := integral_sum_iid F n
  have ha : (n : ℝ) * c < ∫ θ, ∑ i, θ i ∂(Measure.pi fun _ : Fin n => F.law) := by
    rw [hmean]; exact mul_lt_mul_of_pos_left hc hnpos
  refine (ProbabilityTheory.measureReal_lt_le_variance_div_sq hS ha).trans_eq ?_
  rw [variance_sum_iid, hmean, ← mul_sub]
  have := (sub_pos.2 hc).ne'
  field_simp

/-- The probability that the sum of `n` values covers the cost `n * c` is at least
`1 - Var[v] / (n * (F.mean - c) ^ 2)`.

Proof sketch. The set is the complement of `{θ | ∑ i, θ i < n * c}` (`Set.ext`, `not_lt`),
which is measurable (`measurableSet_lt`), so its real measure is one minus that of the
complement (`MeasureTheory.probReal_compl_eq_one_sub`); conclude with
`measureReal_sum_lt_le hn hc` and `linarith`. -/
theorem one_sub_le_measureReal_sum_ge {n : ℕ} (hn : 0 < n) (hc : c < F.mean) :
    1 - Var[fun v : ℝ => v; F.law] / (n * (F.mean - c) ^ 2) ≤
      (Measure.pi fun _ : Fin n => F.law).real {θ | n * c ≤ ∑ i, θ i} := by
  have hset : {θ : Fin n → ℝ | (n : ℝ) * c ≤ ∑ i, θ i} = {θ | ∑ i, θ i < n * c}ᶜ := by
    ext θ; simp
  have hmeas : MeasurableSet {θ : Fin n → ℝ | ∑ i, θ i < n * c} :=
    measurableSet_lt (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
  rw [hset, probReal_compl_eq_one_sub hmeas]
  linarith [measureReal_sum_lt_le hn hc]

/-- **The weak law of large numbers for the efficient decision.**  If the cost per agent is
below the mean value, the probability that the sum of `n` values covers the cost `n * c`
tends to one.

Proof sketch. `tendsto_of_tendsto_of_tendsto_of_le_of_le'` between
`fun n => 1 - Var[v] / (F.mean - c) ^ 2 / n`, which tends to `1 - 0`
(`tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)`, `sub_zero`), and the
constant `1` (`measureReal_le_one`).  The lower bound holds for `n > 0`
(`eventually_gt_atTop 0`) by `one_sub_le_measureReal_sum_ge`, `div_div` and `mul_comm`. -/
theorem tendsto_measureReal_sum_ge (hc : c < F.mean) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => F.law).real {θ | n * c ≤ ∑ i, θ i})
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ =>
    1 - Var[fun v : ℝ => v; F.law] / (F.mean - c) ^ 2 / n) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat
      (Var[fun v : ℝ => v; F.law] / (F.mean - c) ^ 2))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_div, mul_comm _ (n : ℝ)]
    exact one_sub_le_measureReal_sum_ge hn hc
  · exact Eventually.of_forall fun n => measureReal_le_one

/-- **Efficient provision has probability tending to one** when the cost per agent is below
the mean value. -/
theorem tendsto_provisionProb_thresholdRule (hc : c < F.mean) :
    Tendsto (fun n : ℕ => provisionProb (fun _ : Fin n => F) (thresholdRule (n * c)))
      atTop (𝓝 1) := by
  simp only [provisionProb_thresholdRule]
  exact tendsto_measureReal_sum_ge hc

end Iid

end PublicGood

end Auctions
