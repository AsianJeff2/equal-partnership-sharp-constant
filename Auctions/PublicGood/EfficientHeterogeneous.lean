/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.Chebyshev
import Auctions.Probability.DensityBound
import Auctions.PublicGood.Efficient

/-!
# Efficient provision in large economies with different distributions

The second part of Theorem 2 of Mailath and Postlewaite (1990, p. 357): if, in addition,

* (v) there is `δ > 0` with `C(n) + n δ < ∑ i, E_i^n v_i` for all `n`,

then "the probability that the public good should be provided goes to one".  Their efficient
rule provides the good when `C(n) < ∑ i, v_i` (p. 355); the library's `thresholdRule` provides
it when `C(n) ≤ ∑ i, v_i`.  Both are covered.

The general statement assumes only that the variances of the values are at most `s`, uniformly
in `n` and `i`, and the gap (v) for large `n`; it is Chebyshev's inequality for a sum of
independent, not identically distributed values
(`ProbabilityTheory.measureReal_sum_le_le_of_variance_le`), with the bound
`P(∑ i, θ i ≤ C n) ≤ s / (n * δ ^ 2)`.  Under condition (ii) (densities at least `κ > 0`) the
intervals have length at most `1 / κ`, so `s = 1 / (4 * κ ^ 2)` works
(`ValueDistribution.variance_id_le_of_le_pdf`): the printed second part needs only (ii) and
(v), for continuous densities.  Conditions (i), (iii) and (iv) are not used.

This generalizes `tendsto_provisionProb_thresholdRule` (identical distributions, cost `n * c`).

## Main statements

* `measureReal_sum_le_le`, `one_sub_le_measureReal_sum_gt`,
  `one_sub_le_provisionProb_thresholdRule_of_variance_le`: the bounds for one economy.
* `tendsto_measureReal_sum_gt_of_variance_le`,
  `tendsto_provisionProb_thresholdRule_of_variance_le`: the limits under a variance bound.
* `tendsto_measureReal_sum_gt_of_lt_pdf`, `tendsto_provisionProb_thresholdRule_of_lt_pdf`:
  Theorem 2, second part, as printed.
-/

open MeasureTheory Filter Topology Set
open scoped ProbabilityTheory

namespace Auctions

namespace PublicGood

section Fixed

variable {ι : Type*} [Fintype ι] (F : ι → ValueDistribution) {C s δ : ℝ}

/-- Chebyshev for the sum of independent values with different distributions: if every value
has variance at most `s` and the sum of the means exceeds the cost by at least `card ι * δ`,
the probability that the sum of the values is at most the cost is at most
`s / (card ι * δ ^ 2)`.

Proof sketch. `prior_eq`, then `ProbabilityTheory.measureReal_sum_le_le_of_variance_le` with
`Y i = id` and `ν i = (F i).law`: `(F i).memLp_id_law 2`, and `∫ x, x ∂(F i).law` is
`(F i).mean` by definition (`rfl`). -/
theorem measureReal_sum_le_le [Nonempty ι] (hs : ∀ i, Var[fun v : ℝ => v; (F i).law] ≤ s)
    (hδ : 0 < δ) (hgap : Fintype.card ι * δ ≤ ∑ i, (F i).mean - C) :
    (env F).prior.real {θ | ∑ i, θ i ≤ C} ≤ s / (Fintype.card ι * δ ^ 2) := by
  rw [prior_eq]
  exact ProbabilityTheory.measureReal_sum_le_le_of_variance_le (Y := fun _ v => v)
    (fun i => (F i).memLp_id_law 2) hs hδ hgap

/-- The probability that the sum of the values exceeds the cost, the event on which Mailath
and Postlewaite's efficient rule provides the good, is at least `1 - s / (card ι * δ ^ 2)`.

Proof sketch. `{θ | C < ∑ i, θ i}` is the complement of `{θ | ∑ i, θ i ≤ C}` (`Set.ext`,
`not_le`), which is measurable (`measurableSet_le` with `Finset.measurable_sum` and
`measurable_pi_apply`); `probReal_compl_eq_one_sub` and `measureReal_sum_le_le`. -/
theorem one_sub_le_measureReal_sum_gt [Nonempty ι]
    (hs : ∀ i, Var[fun v : ℝ => v; (F i).law] ≤ s) (hδ : 0 < δ)
    (hgap : Fintype.card ι * δ ≤ ∑ i, (F i).mean - C) :
    1 - s / (Fintype.card ι * δ ^ 2) ≤ (env F).prior.real {θ | C < ∑ i, θ i} := by
  have hm : MeasurableSet {θ : ι → ℝ | ∑ i, θ i ≤ C} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i) measurable_const
  have hc : {θ : ι → ℝ | C < ∑ i, θ i} = {θ | ∑ i, θ i ≤ C}ᶜ := by
    ext θ; simp [not_le]
  rw [hc, probReal_compl_eq_one_sub hm]
  linarith [measureReal_sum_le_le F hs hδ hgap]

/-- The threshold rule provides the good at least as often as the strict rule of Mailath and
Postlewaite.

Proof sketch. `provisionProb_thresholdRule`, then `measureReal_mono` for
`{θ | C < ∑ i, θ i} ⊆ {θ | C ≤ ∑ i, θ i}` (`le_of_lt`); finiteness of the measure is
`measure_ne_top`. -/
theorem measureReal_sum_gt_le_provisionProb_thresholdRule (C : ℝ) :
    (env F).prior.real {θ | C < ∑ i, θ i} ≤ provisionProb F (thresholdRule C) := by
  rw [provisionProb_thresholdRule]
  exact measureReal_mono (fun θ (h : C < ∑ i, θ i) => h.le) (measure_ne_top _ _)

/-- The threshold rule provides the good with probability at least
`1 - s / (card ι * δ ^ 2)`.

Proof sketch. `one_sub_le_measureReal_sum_gt` and
`measureReal_sum_gt_le_provisionProb_thresholdRule`. -/
theorem one_sub_le_provisionProb_thresholdRule_of_variance_le [Nonempty ι]
    (hs : ∀ i, Var[fun v : ℝ => v; (F i).law] ≤ s) (hδ : 0 < δ)
    (hgap : Fintype.card ι * δ ≤ ∑ i, (F i).mean - C) :
    1 - s / (Fintype.card ι * δ ^ 2) ≤ provisionProb F (thresholdRule C) :=
  (one_sub_le_measureReal_sum_gt F hs hδ hgap).trans
    (measureReal_sum_gt_le_provisionProb_thresholdRule F C)

end Fixed

section Limit

variable {F : ∀ n : ℕ, Fin n → ValueDistribution} {C : ℕ → ℝ} {s δ κ : ℝ}

/-- The probability that the sum of the values exceeds the cost tends to one when the
variances of the values are at most `s` and, for large `n`, the sum of the means exceeds the
cost by at least `n * δ`.

Proof sketch. `tendsto_of_tendsto_of_tendsto_of_le_of_le'` between `1 - s / δ ^ 2 / n`, which
tends to `1` (`tendsto_const_div_atTop_nhds_zero_nat`, `Tendsto.const_sub`, `sub_zero`), and
the constant `1` (`measureReal_le_one`).  The lower bound holds eventually:
`filter_upwards [hgap, eventually_gt_atTop 0]`, then
`one_sub_le_measureReal_sum_gt` for `Fin n` with `Fintype.card_fin` (`linarith` for the gap,
`div_div`, `div_right_comm` for the shape), as in `tendsto_measureReal_sum_ge`. -/
theorem tendsto_measureReal_sum_gt_of_variance_le
    (hs : ∀ n i, Var[fun v : ℝ => v; (F n i).law] ≤ s) (hδ : 0 < δ)
    (hgap : ∀ᶠ n : ℕ in atTop, C n + n * δ ≤ ∑ i, (F n i).mean) :
    Tendsto (fun n : ℕ => (env (F n)).prior.real {θ | C n < ∑ i, θ i}) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n : ℕ =>
    1 - s / δ ^ 2 / n) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (s / δ ^ 2))
  · filter_upwards [hgap, eventually_gt_atTop 0] with n hgn hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have h := one_sub_le_measureReal_sum_gt (F n) (C := C n) (hs n) hδ
      (by rw [Fintype.card_fin]; linarith)
    rw [Fintype.card_fin] at h
    rwa [div_div, mul_comm (δ ^ 2)]
  · exact Eventually.of_forall fun n => measureReal_le_one

/-- **Headline.** Efficient provision in large economies with different distributions.  For
each `n` let the values of the `n` agents be independent with distributions `F n i` of
variance at most `s`, and let the good cost `C n`, where for large `n` the sum of the mean
values exceeds the cost by at least `n * δ`, with `δ > 0`.  Then the threshold rule, which
provides the good when the sum of the values is at least the cost, provides it with
probability tending to one.

Proof sketch. Squeeze between the probabilities of `tendsto_measureReal_sum_gt_of_variance_le`
(`measureReal_sum_gt_le_provisionProb_thresholdRule`) and `1` (`provisionProb_le_one`), with
`tendsto_of_tendsto_of_tendsto_of_le_of_le`. -/
theorem tendsto_provisionProb_thresholdRule_of_variance_le
    (hs : ∀ n i, Var[fun v : ℝ => v; (F n i).law] ≤ s) (hδ : 0 < δ)
    (hgap : ∀ᶠ n : ℕ in atTop, C n + n * δ ≤ ∑ i, (F n i).mean) :
    Tendsto (fun n : ℕ => provisionProb (F n) (thresholdRule (C n))) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_measureReal_sum_gt_of_variance_le hs hδ hgap) tendsto_const_nhds
    (fun n => measureReal_sum_gt_le_provisionProb_thresholdRule (F n) (C n))
    (fun n => provisionProb_le_one (F n) _)

/-- The same limit when the densities are at least `κ > 0` on their intervals: then every
value has variance at most `1 / (4 * κ ^ 2)`.

Proof sketch. `tendsto_measureReal_sum_gt_of_variance_le` with `s = 1 / (4 * κ ^ 2)` and
`ValueDistribution.variance_id_le_of_le_pdf hκ (hpdf n i)`. -/
theorem tendsto_measureReal_sum_gt_of_le_pdf (hκ : 0 < κ)
    (hpdf : ∀ n i, ∀ v ∈ Icc (F n i).lo (F n i).hi, κ ≤ (F n i).pdf v) (hδ : 0 < δ)
    (hgap : ∀ᶠ n : ℕ in atTop, C n + n * δ ≤ ∑ i, (F n i).mean) :
    Tendsto (fun n : ℕ => (env (F n)).prior.real {θ | C n < ∑ i, θ i}) atTop (𝓝 1) :=
  tendsto_measureReal_sum_gt_of_variance_le
    (fun n i => (F n i).variance_id_le_of_le_pdf hκ (hpdf n i)) hδ hgap

/-- Proof sketch. `tendsto_provisionProb_thresholdRule_of_variance_le` with
`s = 1 / (4 * κ ^ 2)` and `ValueDistribution.variance_id_le_of_le_pdf hκ (hpdf n i)`. -/
theorem tendsto_provisionProb_thresholdRule_of_le_pdf (hκ : 0 < κ)
    (hpdf : ∀ n i, ∀ v ∈ Icc (F n i).lo (F n i).hi, κ ≤ (F n i).pdf v) (hδ : 0 < δ)
    (hgap : ∀ᶠ n : ℕ in atTop, C n + n * δ ≤ ∑ i, (F n i).mean) :
    Tendsto (fun n : ℕ => provisionProb (F n) (thresholdRule (C n))) atTop (𝓝 1) :=
  tendsto_provisionProb_thresholdRule_of_variance_le
    (fun n i => (F n i).variance_id_le_of_le_pdf hκ (hpdf n i)) hδ hgap

/-- **Headline.** Theorem 2 of Mailath and Postlewaite (1990, p. 357), second part, as
printed, for continuous densities.  Let `{C n, F n}` be a sequence of economies, the `n`-th
with `n` agents whose values are independent with distributions `F n i`, such that for all `i`
and all `n ≥ 1` (at `n = 0` nothing is assumed, so that (v) is compatible with condition (iv)
of the first part, `PublicGood.tendsto_maxProvisionProb_zero_of_lt_pdf`)

* (ii) the densities exceed a constant `κ > 0` on their intervals, and
* (v) `C n + n * δ < ∑ i, (F n i).mean` for a constant `δ > 0`.

Then the probability that the public good should be provided, that is, that the sum of the
values exceeds the cost, goes to one.

Conditions (i), (iii) and (iv) of the printed theorem are not used; (ii) enters only through
the bound `1 / (4 * κ ^ 2)` on the variance of a value.  The densities are continuous on the
closed intervals, which the printed theorem does not require.

Proof sketch. `tendsto_measureReal_sum_gt_of_le_pdf hκ (fun n i v hv => (hpdf n i v hv).le) hδ
((eventually_gt_atTop 0).mono fun n hn => (hgap n hn).le)`. -/
theorem tendsto_measureReal_sum_gt_of_lt_pdf (hκ : 0 < κ)
    (hpdf : ∀ n i, ∀ v ∈ Icc (F n i).lo (F n i).hi, κ < (F n i).pdf v) (hδ : 0 < δ)
    (hgap : ∀ n : ℕ, 0 < n → C n + n * δ < ∑ i, (F n i).mean) :
    Tendsto (fun n : ℕ => (env (F n)).prior.real {θ | C n < ∑ i, θ i}) atTop (𝓝 1) :=
  tendsto_measureReal_sum_gt_of_le_pdf hκ (fun n i v hv => (hpdf n i v hv).le) hδ
    ((eventually_gt_atTop 0).mono fun n hn => (hgap n hn).le)

/-- Theorem 2 of Mailath and Postlewaite, second part, for the library's threshold rule
(provide when the sum of the values is at least the cost).

Proof sketch. `tendsto_provisionProb_thresholdRule_of_le_pdf` with the strict hypotheses
weakened by `le_of_lt`. -/
theorem tendsto_provisionProb_thresholdRule_of_lt_pdf (hκ : 0 < κ)
    (hpdf : ∀ n i, ∀ v ∈ Icc (F n i).lo (F n i).hi, κ < (F n i).pdf v) (hδ : 0 < δ)
    (hgap : ∀ n : ℕ, 0 < n → C n + n * δ < ∑ i, (F n i).mean) :
    Tendsto (fun n : ℕ => provisionProb (F n) (thresholdRule (C n))) atTop (𝓝 1) :=
  tendsto_provisionProb_thresholdRule_of_le_pdf hκ (fun n i v hv => (hpdf n i v hv).le) hδ
    ((eventually_gt_atTop 0).mono fun n hn => (hgap n hn).le)

end Limit

end PublicGood

end Auctions
