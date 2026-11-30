/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.CondReal
import Auctions.PublicGood.Settlement.Bound

/-!
# Rob's Theorem 2: the plant is not built when it should be

Rob (1989, p. 321) measures the performance of his profit-maximizing rule `p*` by

`W¹_n = P(∑ i, (x i + G (x i) / g (x i)) ≤ n r | ∑ i, x i ≤ n r)`,

the probability that `p*` operates the plant given that operating is efficient, and his
Theorem 2 (p. 322) says `W¹_n → 0` under his assumptions A.2 (`x̲ < r < x̄`) and A.3.

This file proves `W¹_n → 0` for `μ < r < x̄`, with `μ` the mean damage, for continuous
densities, and without A.3 (and without A.1): the numerator is at most
`τ² / (n * (x̄ - r) ^ 2)` (`measureReal_sum_virtualCost_le_le`) and the probability of the
conditioning event tends to one by the weak law of large numbers.  The same holds for every
sequence of incentive compatible, individually rational mechanisms with nonnegative expected
profit: the probability that they operate the plant given that operating is efficient tends
to zero.

On `μ < r` Rob's own argument does not use A.3 either.

Not covered: `x̲ < r ≤ μ`, the other part of Rob's range.  For `r < μ` the conditioning event
has probability tending to zero exponentially fast, and a bound of order `1 / n` on the
numerator says nothing about the ratio.  At `r = μ` that probability tends to `1 / 2` (central
limit theorem), so the ratio does tend to zero, but Chebyshev's inequality gives no lower
bound on the denominator there.

## Main statements

* `one_sub_le_measureReal_sum_le`, `tendsto_measureReal_sum_le`: operating is efficient with
  probability tending to one when `μ < r`.
* `tendsto_cond_virtualRule_zero`: Rob's Theorem 2 on `μ < r < x̄`.
* `tendsto_setIntegral_alloc_div_zero`: the same for every feasible sequence of mechanisms
  with nonnegative expected profit.
-/

open MeasureTheory Filter Topology Set
open scoped ProbabilityTheory

namespace Auctions

namespace Settlement

section Fixed

variable {ι : Type*} [Fintype ι] (G : ι → ValueDistribution)

theorem measurableSet_sum_le (R : ℝ) : MeasurableSet {x : ι → ℝ | ∑ i, x i ≤ R} :=
  measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const

/-- The probability of operating on an event is at most the probability of operating.

Proof sketch. `setIntegral_le_integral (integrable_coe G hp)` with the integrand nonnegative
(`Filter.Eventually.of_forall fun x => (p x).2.1`). -/
theorem setIntegral_coe_le_buildProb {p : (ι → ℝ) → unitInterval} (hp : Measurable p)
    (B : Set (ι → ℝ)) : ∫ x in B, (p x : ℝ) ∂(env G).prior ≤ buildProb G p := by
  rw [buildProb_def]
  exact setIntegral_le_integral (integrable_coe G hp) (Eventually.of_forall fun x => (p x).2.1)

end Fixed

variable {n : ℕ} {G : ValueDistribution} {r : ℝ}

/-- Chebyshev for the sum of the damages: for `n ≥ 1` and `μ < r`, operating is efficient
(`∑ i, x i ≤ n * r`) with probability at least `1 - σ² / (n * (r - μ) ^ 2)`.  This is `B_n` in
the proof of Rob's Theorem 2.

Proof sketch. The complement of the event is `{x | n * r < ∑ i, x i}` (`not_le`,
`measurableSet_sum_le`, `probReal_compl_eq_one_sub`), contained in `{x | n * r ≤ ∑ i, x i}`
(`measureReal_mono`), whose probability is at most `σ² / (n * (r - μ) ^ 2)` by
`ProbabilityTheory.measureReal_sum_ge_le_of_variance_le` with `Y _ = id`, `s = σ²`,
`δ = r - μ`, `a = n * r` (`G.memLp_id_law 2`; the sum of the means is `n * G.mean` by
`Finset.sum_const`, `Fintype.card_fin`). -/
theorem one_sub_le_measureReal_sum_le (hn : 0 < n) (hr : G.mean < r) :
    1 - Var[fun v : ℝ => v; G.law] / (n * (r - G.mean) ^ 2) ≤
      (env fun _ : Fin n => G).prior.real {x | ∑ i, x i ≤ n * r} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmeas := measurableSet_sum_le (ι := Fin n) ((n : ℝ) * r)
  have hsub : {x : Fin n → ℝ | ∑ i, x i ≤ n * r}ᶜ ⊆ {x | n * r ≤ ∑ i, x i} :=
    fun x hx => by simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hx ⊢; exact hx.le
  have h := ProbabilityTheory.measureReal_sum_ge_le_of_variance_le
    (ν := fun _ : Fin n => G.law) (Y := fun _ (v : ℝ) => v) (a := n * r)
    (s := Var[fun v : ℝ => v; G.law]) (δ := r - G.mean) (fun _ => G.memLp_id_law 2)
    (fun _ => le_rfl) (sub_pos.2 hr) (le_of_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ValueDistribution.mean]
      ring))
  rw [Fintype.card_fin] at h
  rw [prior_eq]
  have hc := probReal_compl_eq_one_sub (μ := Measure.pi fun _ : Fin n => G.law) hmeas
  linarith [measureReal_mono (μ := Measure.pi fun _ : Fin n => G.law) hsub]

/-- When the profit per resident exceeds the mean damage, operating the plant is efficient
with probability tending to one.

Proof sketch. `tendsto_of_tendsto_of_tendsto_of_le_of_le'` between
`1 - σ² / (r - μ) ^ 2 / n` (`tendsto_const_div_atTop_nhds_zero_nat`, `Tendsto.const_sub`) and
`1` (`measureReal_le_one`); the lower bound holds for `n > 0` by
`one_sub_le_measureReal_sum_le`, as in `PublicGood.tendsto_measureReal_sum_ge`. -/
theorem tendsto_measureReal_sum_le (hr : G.mean < r) :
    Tendsto (fun n : ℕ => (env fun _ : Fin n => G).prior.real {x | ∑ i, x i ≤ n * r})
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ =>
    1 - Var[fun v : ℝ => v; G.law] / (r - G.mean) ^ 2 / n) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat
      (Var[fun v : ℝ => v; G.law] / (r - G.mean) ^ 2))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_div, mul_comm _ (n : ℝ)]
    exact one_sub_le_measureReal_sum_le hn hr
  · exact Eventually.of_forall fun n => measureReal_le_one

/-- **Headline.** Rob's Theorem 2 (1989, p. 322) for `μ < r < x̄`, for continuous densities.
Let the damages of `n` residents be independent with distribution `G` and let the profit be
`n * r`, with `r` between the mean and the highest damage.  Then
`W¹_n = P(∑ i, (x i + G (x i) / g (x i)) ≤ n r | ∑ i, x i ≤ n r)`, the probability that Rob's
rule `p*` operates the plant given that operating is efficient, tends to zero.

Rob's assumptions A.1 and A.3 are not used.  The range `x̲ < r ≤ μ` of his A.2 is not covered.

Proof sketch. `squeeze_zero` between `0` (`measureReal_nonneg`) and the quotient of the
probabilities of the two events (`ProbabilityTheory.measureReal_cond_le_div` with
`measurableSet_sum_le`).  The numerator tends to `0`: it is
`buildProb _ (virtualRule _ (n * r))` by `buildProb_virtualRule`, so use
`tendsto_buildProb_virtualRule_zero hr`.  The denominator tends to `1`
(`tendsto_measureReal_sum_le hμ`).  Conclude with `Tendsto.div _ _ one_ne_zero` and
`zero_div`. -/
theorem tendsto_cond_virtualRule_zero (hμ : G.mean < r) (hr : r < G.hi) :
    Tendsto (fun n : ℕ =>
      (ProbabilityTheory.cond (env fun _ : Fin n => G).prior {x | ∑ i, x i ≤ n * r}).real
        {x | ∑ i, G.virtualCost 1 (x i) ≤ n * r}) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => measureReal_nonneg)
    (fun n => ProbabilityTheory.measureReal_cond_le_div (measurableSet_sum_le _) _) ?_
  have h := (tendsto_buildProb_virtualRule_zero hr).div (tendsto_measureReal_sum_le hμ)
    one_ne_zero
  simp only [buildProb_virtualRule, zero_div] at h
  exact h

/-- **Headline.** The inefficiency of Rob's Theorem 2 for every mechanism, for `μ < r < x̄`.
Along every sequence of incentive compatible, individually rational mechanisms with
nonnegative expected profit, the probability that the plant operates given that operating is
efficient, `E[p x; ∑ i, x i ≤ n r] / P(∑ i, x i ≤ n r)`, tends to zero.

Proof sketch. `squeeze_zero'` between `0` (`div_nonneg`, `setIntegral_nonneg` with
`measurableSet_sum_le`, `measureReal_nonneg`) and
`buildProb _ (S n).alloc / P(∑ i, x i ≤ n r)`
(`div_le_div_of_nonneg_right`, `setIntegral_coe_le_buildProb` with `(S n).measurable_alloc`),
which tends to `0 / 1` by `tendsto_buildProb_zero hr hBIC hIR hprofit`,
`tendsto_measureReal_sum_le hμ` and `Tendsto.div _ _ one_ne_zero`. -/
theorem tendsto_setIntegral_alloc_div_zero
    {S : ∀ n : ℕ, Mechanism (env fun _ : Fin n => G)} (hμ : G.mean < r) (hr : r < G.hi)
    (hBIC : ∀ n, (S n).IsBIC) (hIR : ∀ n, (S n).IsIR)
    (hprofit : ∀ n : ℕ, 0 ≤ expectedProfit (S n) (n * r)) :
    Tendsto (fun n : ℕ =>
      (∫ x in {x : Fin n → ℝ | ∑ i, x i ≤ n * r}, ((S n).alloc x : ℝ)
          ∂(env fun _ : Fin n => G).prior) /
        (env fun _ : Fin n => G).prior.real {x | ∑ i, x i ≤ n * r}) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => div_nonneg
      (setIntegral_nonneg (measurableSet_sum_le _) fun x _ => ((S n).alloc x).2.1)
      measureReal_nonneg) (fun n => div_le_div_of_nonneg_right
      (setIntegral_coe_le_buildProb _ (S n).measurable_alloc _) measureReal_nonneg) ?_
  have h := (tendsto_buildProb_zero hr hBIC hIR hprofit).div (tendsto_measureReal_sum_le hμ)
    one_ne_zero
  rwa [zero_div] at h

end Settlement

end Auctions
