/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.Chebyshev
import Auctions.Probability.VirtualCostMoments
import Auctions.PublicGood.Bound
import Auctions.PublicGood.Settlement.Basic

/-!
# The plant is almost never built in a large settlement problem

Rob (1989, Section 5) lets the number `n` of residents grow with identically distributed
damages and a profit `R = n * r` proportional to `n`.  Write `x̄ = G.hi` for the highest
damage, `μ = G.mean` and `τ² = Var[x + G x / g x]`, the variance of the virtual cost
`G.virtualCost 1`, whose mean is `x̄` (`ValueDistribution.integral_virtualCost_one`).

By the change of sign of `Auctions.PublicGood.Settlement.Basic`, the bound of
`PublicGood.provisionProb_le` becomes: for `r < x̄`, **every** incentive compatible,
individually rational settlement mechanism with nonnegative expected profit operates the plant
with probability at most `τ² / (n * (x̄ - r) ^ 2)`.  In particular this holds when `μ < r`,
where operating is efficient with probability tending to one.  No monotonicity of the virtual
cost (Rob's A.1) and none of his assumptions A.3, A.4 is used.

Rob's own profit-maximizing rule `p*` (operate when the sum of the virtual costs is at most
`R`, his (3.5)) is `Settlement.virtualRule`.  It is bounded here directly by Chebyshev's
inequality, with the same bound; this file does not show that `p*` is the allocation of an
incentive compatible mechanism (that needs A.1 and his compensations (3.6)), nor that it is
optimal (his Theorem 1).

Rob imposes no budget constraint on the firm; `0 ≤ expectedProfit S R` is a hypothesis here.
It holds for his optimal mechanism, since inaction earns zero (p. 318).

## Main definitions

* `Settlement.virtualRule G R`: Rob's rule `p*`.

## Main statements

* `buildProb_le`, `buildProb_le_iid`, `buildProb_le_perCapita`: the bound for one economy.
* `tendsto_buildProb_zero`: the probability of operating tends to zero.
* `buildProb_virtualRule_le`, `tendsto_buildProb_virtualRule_zero`: the same for `p*`.
-/

open MeasureTheory Filter Topology Set
open scoped ProbabilityTheory

namespace Auctions

namespace Settlement

section Heterogeneous

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → ValueDistribution}
  {S : Mechanism (env G)} {R : ℝ}

/-- **The bound on the probability of operating.**  Residents with independent damages, that
of resident `i` with distribution `G i`; operating is worth `R` to the firm, less than the sum
of the highest damages.  Every incentive compatible, individually rational settlement
mechanism with nonnegative expected profit operates the plant with probability at most the sum
of the variances of the virtual costs `x + G x / g x` divided by `(∑ i, (G i).hi - R) ^ 2`.

Proof sketch. `PublicGood.provisionProb_le` for `toPublicGood S` and the cost `-R`
(`isBIC_toPublicGood`, `isIR_toPublicGood`, `coversCost_toPublicGood_iff`); the lowest value
of agent `i` is `((G i).reflect 0).lo = 0 - (G i).hi`, so the hypothesis `∑ lo < -R` is `hR`
(`Finset.sum_sub_distrib`, `simp`).  Rewrite the result with `provisionProb_toPublicGood`,
`ValueDistribution.variance_virtualValue_reflect` and `-R - ∑ i, (0 - (G i).hi) =
∑ i, (G i).hi - R`. -/
theorem buildProb_le (hBIC : S.IsBIC) (hIR : S.IsIR) (hprofit : 0 ≤ expectedProfit S R)
    (hR : R < ∑ i, (G i).hi) :
    buildProb G S.alloc ≤
      (∑ i, Var[(G i).virtualCost 1; (G i).law]) / (∑ i, (G i).hi - R) ^ 2 := by
  have hC : ∑ i, ((G i).reflect 0).lo < -R := by
    simp only [ValueDistribution.reflect_lo, Finset.sum_sub_distrib, Finset.sum_const_zero]
    linarith
  have h := PublicGood.provisionProb_le (isBIC_toPublicGood hBIC) (isIR_toPublicGood hIR)
    ((coversCost_toPublicGood_iff S).2 hprofit) hC
  rw [provisionProb_toPublicGood] at h
  simp only [ValueDistribution.variance_virtualValue_reflect, ValueDistribution.reflect_lo,
    Finset.sum_sub_distrib, Finset.sum_const_zero] at h
  convert h using 2
  ring

end Heterogeneous

section Iid

variable {n : ℕ} {G : ValueDistribution} {S : Mechanism (env fun _ : Fin n => G)} {R r : ℝ}

/-- The bound for `n` residents with identically distributed damages.

Proof sketch. `buildProb_le` with `Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`
and `nsmul_eq_mul` (`simpa`), as in `PublicGood.provisionProb_le_iid`. -/
theorem buildProb_le_iid (hBIC : S.IsBIC) (hIR : S.IsIR) (hprofit : 0 ≤ expectedProfit S R)
    (hR : R < n * G.hi) :
    buildProb (fun _ : Fin n => G) S.alloc ≤
      n * Var[G.virtualCost 1; G.law] / (n * G.hi - R) ^ 2 := by
  have h := buildProb_le hBIC hIR hprofit (R := R) (by simpa using hR)
  simpa using h

/-- **Headline.** The settlement bound per resident, in Rob's terms.  `n ≥ 1` residents with
independent damages of distribution `G`, and a profit of `r` per resident with `r < x̄`, the
highest damage.  Every incentive compatible, individually rational mechanism (Rob's (2.13),
(2.14)) with nonnegative expected profit operates the plant with probability at most
`τ² / (n * (x̄ - r) ^ 2)`, where `τ²` is the variance of the virtual cost `x + G x / g x`.

Rob's assumptions A.1, A.3 and A.4 are not used, and the mechanism is arbitrary, not only his
`p*`.  Nonnegative expected profit is assumed (Rob has no such constraint; it holds at his
optimum).

Proof sketch. `buildProb_le_iid` with `R = n * r` (`n * r < n * G.hi` by
`mul_lt_mul_of_pos_left` and `Nat.cast_pos`), then
`n * τ² / (n * G.hi - n * r) ^ 2 = τ² / (n * (G.hi - r) ^ 2)` by `field_simp`/`ring`, using
`n ≠ 0` and `G.hi - r ≠ 0`, as in `PublicGood.provisionProb_le_perCapita`. -/
theorem buildProb_le_perCapita (hBIC : S.IsBIC) (hIR : S.IsIR) (hn : 0 < n) (hr : r < G.hi)
    (hprofit : 0 ≤ expectedProfit S (n * r)) :
    buildProb (fun _ : Fin n => G) S.alloc ≤
      Var[G.virtualCost 1; G.law] / (n * (G.hi - r) ^ 2) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := buildProb_le_iid hBIC hIR hprofit (mul_lt_mul_of_pos_left hr hn')
  refine h.trans_eq ?_
  have hr' : G.hi - r ≠ 0 := (sub_pos.2 hr).ne'
  rw [← mul_sub, mul_pow]
  field_simp

/-- **Headline.** In large settlement problems the plant is almost never built.  With
identically distributed damages and a profit of `r < x̄` per resident, along every sequence of
incentive compatible, individually rational mechanisms with nonnegative expected profit, the
probability of operating tends to zero as the number of residents grows.  For `μ < r < x̄`
operating is efficient with probability tending to one
(`Settlement.tendsto_measureReal_sum_le` in `Auctions.PublicGood.Settlement.Efficiency`), so
the plant is not built when it should be.  Rob's own statements, about his rule `p*`, are
`Settlement.tendsto_cond_virtualRule_zero` (his `W¹`, Theorem 2) and
`Settlement.tendsto_gains_virtualRule_div_potentialGains_zero` (his `W²`, Theorem 3) in that
range; this theorem and the forms of those two for every mechanism
(`Settlement.tendsto_setIntegral_alloc_div_zero`,
`Settlement.tendsto_gains_div_potentialGains_zero`) are extensions of them, which apply to
Rob's mechanism only once it is shown to be feasible (his Theorem 1, not formalized).

Proof sketch. `squeeze_zero'` between `0` (`buildProb_nonneg`) and `τ² / (G.hi - r) ^ 2 / n`
(`tendsto_const_div_atTop_nhds_zero_nat`); the bound holds for `n > 0`
(`eventually_gt_atTop 0`) by `buildProb_le_perCapita`, rewritten with `div_div` and
`mul_comm`. -/
theorem tendsto_buildProb_zero {S : ∀ n : ℕ, Mechanism (env fun _ : Fin n => G)}
    (hr : r < G.hi) (hBIC : ∀ n, (S n).IsBIC) (hIR : ∀ n, (S n).IsIR)
    (hprofit : ∀ n : ℕ, 0 ≤ expectedProfit (S n) (n * r)) :
    Tendsto (fun n : ℕ => buildProb (fun _ : Fin n => G) (S n).alloc) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => buildProb_nonneg _ _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (Var[G.virtualCost 1; G.law] / (G.hi - r) ^ 2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [div_div, mul_comm]
  exact buildProb_le_perCapita (hBIC n) (hIR n) hn hr (hprofit n)

end Iid

section VirtualRule

variable {ι : Type*} [Fintype ι]

/-- Rob's profit-maximizing rule `p*` (1989, (3.5)): operate the plant when the sum of the
virtual costs `x i + G i (x i) / g i (x i)` is at most the profit `R`. -/
noncomputable def virtualRule (G : ι → ValueDistribution) (R : ℝ) (x : ι → ℝ) : unitInterval :=
  if ∑ i, (G i).virtualCost 1 (x i) ≤ R then 1 else 0

variable {G : ι → ValueDistribution} {R : ℝ} {x : ι → ℝ}

@[simp]
theorem virtualRule_of_le (h : ∑ i, (G i).virtualCost 1 (x i) ≤ R) : virtualRule G R x = 1 := by
  simp [virtualRule, h]

@[simp]
theorem virtualRule_of_lt (h : R < ∑ i, (G i).virtualCost 1 (x i)) : virtualRule G R x = 0 := by
  simp [virtualRule, not_le.2 h]

variable (G R)

theorem measurableSet_sum_virtualCost_le :
    MeasurableSet {x : ι → ℝ | ∑ i, (G i).virtualCost 1 (x i) ≤ R} :=
  measurableSet_le (Finset.measurable_sum _ fun i _ =>
    ((G i).measurable_virtualCost 1).comp (measurable_pi_apply i)) measurable_const

theorem measurable_virtualRule : Measurable (virtualRule G R) :=
  Measurable.ite (measurableSet_sum_virtualCost_le G R) measurable_const measurable_const

/-- The probability that `p*` operates the plant is the probability that the sum of the
virtual costs is at most the profit.

Proof sketch. As `PublicGood.provisionProb_thresholdRule`: the integrand is the indicator of
the set with value `1` (`funext`, cases with `virtualRule_of_le`, `virtualRule_of_lt`,
`Set.indicator_of_mem`, `Set.indicator_of_notMem`), and `integral_indicator_one` with
`measurableSet_sum_virtualCost_le`. -/
theorem buildProb_virtualRule :
    buildProb G (virtualRule G R) =
      (env G).prior.real {x | ∑ i, (G i).virtualCost 1 (x i) ≤ R} := by
  have hf : (fun x => (virtualRule G R x : ℝ)) =
      {x : ι → ℝ | ∑ i, (G i).virtualCost 1 (x i) ≤ R}.indicator 1 := by
    funext x
    by_cases h : ∑ i, (G i).virtualCost 1 (x i) ≤ R
    · rw [Set.indicator_of_mem (by exact h), virtualRule_of_le h]; rfl
    · rw [Set.indicator_of_notMem (by exact h), virtualRule_of_lt (not_le.1 h)]; rfl
  rw [buildProb_def, hf, integral_indicator_one (measurableSet_sum_virtualCost_le G R)]

end VirtualRule

section VirtualRuleIid

variable {n : ℕ} {G : ValueDistribution} {r : ℝ}

/-- Chebyshev for the sum of the virtual costs: for `n ≥ 1` and `r < x̄`, the probability that
`∑ i, (x i + G (x i) / g (x i)) ≤ n * r` is at most `τ² / (n * (x̄ - r) ^ 2)`.  This is `A_n`
in the proof of Rob's Theorem 2.

Proof sketch. `prior_eq`, then `ProbabilityTheory.measureReal_sum_le_le_of_variance_le` with
`Y _ = G.virtualCost 1`, `s = τ²` (`le_rfl`), `δ = G.hi - r`, `a = n * r`:
`G.memLp_virtualCost 1 2`, and the sum of the means is `n * G.hi` by
`ValueDistribution.integral_virtualCost_one`, `Finset.sum_const`, `Fintype.card_fin`. -/
theorem measureReal_sum_virtualCost_le_le (hn : 0 < n) (hr : r < G.hi) :
    (env fun _ : Fin n => G).prior.real {x | ∑ i, G.virtualCost 1 (x i) ≤ n * r} ≤
      Var[G.virtualCost 1; G.law] / (n * (G.hi - r) ^ 2) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [prior_eq]
  have h := ProbabilityTheory.measureReal_sum_le_le_of_variance_le
    (ν := fun _ : Fin n => G.law) (Y := fun _ => G.virtualCost 1) (a := n * r)
    (s := Var[G.virtualCost 1; G.law]) (δ := G.hi - r)
    (fun _ => G.memLp_virtualCost 1 2) (fun _ => le_rfl) (sub_pos.2 hr)
    (by simp [ValueDistribution.integral_virtualCost_one, mul_sub])
  simpa using h

/-- Rob's rule `p*` operates the plant with probability at most `τ² / (n * (x̄ - r) ^ 2)`.
This is Chebyshev's inequality only: `p*` is not shown here to be feasible or optimal.

Proof sketch. `buildProb_virtualRule` and `measureReal_sum_virtualCost_le_le`. -/
theorem buildProb_virtualRule_le (hn : 0 < n) (hr : r < G.hi) :
    buildProb (fun _ : Fin n => G) (virtualRule (fun _ : Fin n => G) (n * r)) ≤
      Var[G.virtualCost 1; G.law] / (n * (G.hi - r) ^ 2) := by
  rw [buildProb_virtualRule]
  exact measureReal_sum_virtualCost_le_le hn hr

/-- Rob's rule `p*` operates the plant with probability tending to zero when `r < x̄`.

Proof sketch. As `tendsto_buildProb_zero`, with `buildProb_virtualRule_le`. -/
theorem tendsto_buildProb_virtualRule_zero (hr : r < G.hi) :
    Tendsto (fun n : ℕ => buildProb (fun _ : Fin n => G)
      (virtualRule (fun _ : Fin n => G) (n * r))) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => buildProb_nonneg _ _)
    ?_ (tendsto_const_div_atTop_nhds_zero_nat (Var[G.virtualCost 1; G.law] / (G.hi - r) ^ 2))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := buildProb_virtualRule_le (G := G) hn hr
  rwa [mul_comm (n : ℝ) ((G.hi - r) ^ 2), ← div_div] at h

end VirtualRuleIid

end Settlement

end Auctions
