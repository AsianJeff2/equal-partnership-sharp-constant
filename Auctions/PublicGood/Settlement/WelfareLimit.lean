/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.PublicGood.Settlement.Bound
import Auctions.PublicGood.Settlement.Welfare

/-!
# Rob's Theorem 3: the gains from trade are dissipated

Rob (1989, p. 323) measures welfare by `W²_n = (U_0* + ∑ i, U_i*) / V(n)`, the realized gains
from trade of his mechanism divided by the potential gains, and his Theorem 3 (p. 324) says
`W²_n → 0` under his assumption A.4, for `x̲ < r < μ + α (μ - x̲)`.

This file proves `W²_n → 0` for `μ < r < x̄`, for continuous densities, without A.4, with
the explicit bound `|W²_n| ≤ (x̄ - x̲) τ² / (n (x̄ - r)² (r - μ))`, and for every sequence of
incentive compatible, individually rational mechanisms with nonnegative expected profit
(`tendsto_gains_div_potentialGains_zero`); and for the operating rule `p*` of Rob's mechanism
(`tendsto_gains_virtualRule_div_potentialGains_zero`; by the welfare identity
`expectedProfit_add_sum_integral_truthfulUtility` the realized gains of a mechanism depend
only on its operating rule).  The argument: on the type box the surplus `n r - ∑ i, x i` is at
most `n (x̄ - x̲)` in absolute value, so the realized gains are at most `n (x̄ - x̲)` times the
probability of operating, which is of order `1 / n`; and the potential gains are at least
`n (r - μ)`.

The range covered overlaps Rob's but neither contains the other.  It includes
`μ + α (μ - x̲) ≤ r < x̄`, outside the range of his theorem (his Discussion 1, p. 324, treats
that range).  Not covered: `x̲ < r ≤ μ`, where the potential gains are not of order `n`, and his
Theorem 4 (the firm's share of the surplus).

## Main statements

* `abs_gains_le_iid`, `mul_sub_mean_le_potentialGains`, `abs_gains_div_potentialGains_le`.
* `abs_gains_div_potentialGains_le_perCapita`: the explicit bound on the welfare ratio.
* `tendsto_gains_div_potentialGains_zero`, `tendsto_gains_virtualRule_div_potentialGains_zero`:
  Rob's Theorem 3 on `μ < r < x̄`.
-/

open MeasureTheory Filter Topology Set
open scoped ProbabilityTheory

namespace Auctions

namespace Settlement

variable {n : ℕ} {G : ValueDistribution} {r : ℝ}

/-- With a profit per resident in the interval of the damages, the surplus is at most
`n * (x̄ - x̲)` in absolute value on the type box.

Proof sketch. `n * r - ∑ i, x i = ∑ i, (r - x i)` (`Finset.sum_sub_distrib`,
`Finset.sum_const`, `Finset.card_univ`, `Fintype.card_fin`, `nsmul_eq_mul`), then
`Finset.abs_sum_le_sum_abs` and `|r - x i| ≤ G.hi - G.lo` (`abs_sub_le_iff`, with
`(mem_typeBox_iff _).1 hx i` and `hr`), summed by `Finset.sum_le_card_nsmul`. -/
theorem abs_sub_sum_le (hr : r ∈ Icc G.lo G.hi) {x : Fin n → ℝ}
    (hx : x ∈ (env fun _ : Fin n => G).typeBox) :
    |(n : ℝ) * r - ∑ i, x i| ≤ n * (G.hi - G.lo) := by
  have hx' := (mem_typeBox_iff _).1 hx
  have hsum : (n : ℝ) * r - ∑ i, x i = ∑ i : Fin n, (r - x i) := by
    simp [Finset.sum_sub_distrib]
  rw [hsum]
  calc |∑ i : Fin n, (r - x i)| ≤ ∑ i : Fin n, |r - x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (G.hi - G.lo) := Finset.sum_le_sum fun i _ => by
        have h := hx' i
        rw [abs_sub_le_iff]
        constructor <;> linarith [h.1, h.2, hr.1, hr.2]
    _ = n * (G.hi - G.lo) := by simp [mul_sub]

/-- The realized gains are at most `n * (x̄ - x̲)` times the probability of operating.

Proof sketch. `abs_gains_le hp fun x hx => abs_sub_sum_le hr hx`. -/
theorem abs_gains_le_iid {p : (Fin n → ℝ) → unitInterval} (hp : Measurable p)
    (hr : r ∈ Icc G.lo G.hi) :
    |gains (fun _ : Fin n => G) (n * r) p| ≤
      n * (G.hi - G.lo) * buildProb (fun _ : Fin n => G) p := by
  exact abs_gains_le hp fun _ hx => abs_sub_sum_le hr hx

/-- The potential gains are at least `n * (r - μ)`: of order `n` when the profit per resident
exceeds the mean damage.

Proof sketch. `sub_sum_mean_le_potentialGains` with `Finset.sum_const`, `Finset.card_univ`,
`Fintype.card_fin`, `nsmul_eq_mul` and `mul_sub`. -/
theorem mul_sub_mean_le_potentialGains (n : ℕ) (G : ValueDistribution) (r : ℝ) :
    n * (r - G.mean) ≤ potentialGains (fun _ : Fin n => G) (n * r) := by
  have h := sub_sum_mean_le_potentialGains (fun _ : Fin n => G) (n * r)
  convert h using 1
  simp [mul_sub]

/-- The welfare ratio of an operating rule is at most `(x̄ - x̲) / (r - μ)` times its
probability of operating, in absolute value, for `μ < r ≤ x̄`.

Proof sketch. Let `V` be the potential gains: `0 < n * (r - μ) ≤ V`
(`mul_sub_mean_le_potentialGains`, `Nat.cast_pos`).  `abs_div`, `abs_of_pos`, then
`|gains| / V ≤ n * (x̄ - x̲) * buildProb / (n * (r - μ))` by `div_le_div₀`
(`abs_gains_le_iid hp ⟨(G.lo_le_mean.trans hμ.le), hr⟩`, numerator nonnegative by
`buildProb_nonneg` and `G.lo_le_hi`), and cancel `n` with `field_simp`. -/
theorem abs_gains_div_potentialGains_le {p : (Fin n → ℝ) → unitInterval} (hp : Measurable p)
    (hn : 0 < n) (hμ : G.mean < r) (hr : r ≤ G.hi) :
    |gains (fun _ : Fin n => G) (n * r) p / potentialGains (fun _ : Fin n => G) (n * r)| ≤
      (G.hi - G.lo) / (r - G.mean) * buildProb (fun _ : Fin n => G) p := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hrμ : 0 < r - G.mean := sub_pos.2 hμ
  have hV := mul_sub_mean_le_potentialGains n G r
  have hVpos : 0 < potentialGains (fun _ : Fin n => G) (n * r) :=
    lt_of_lt_of_le (mul_pos hn' hrμ) hV
  have hg := abs_gains_le_iid hp ⟨G.lo_le_mean.trans hμ.le, hr⟩
  have hb := buildProb_nonneg (fun _ : Fin n => G) p
  have hc : 0 ≤ (G.hi - G.lo) / (r - G.mean) * buildProb (fun _ : Fin n => G) p :=
    mul_nonneg (div_nonneg (sub_nonneg.2 G.lo_le_hi) hrμ.le) hb
  rw [abs_div, abs_of_pos hVpos, div_le_iff₀ hVpos]
  calc |gains (fun _ : Fin n => G) (n * r) p|
      ≤ n * (G.hi - G.lo) * buildProb (fun _ : Fin n => G) p := hg
    _ = (G.hi - G.lo) / (r - G.mean) * buildProb (fun _ : Fin n => G) p *
        (n * (r - G.mean)) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hV hc

/-- **Headline.** The explicit bound behind Rob's Theorem 3, for `μ < r < x̄`: for every
incentive compatible, individually rational mechanism with nonnegative expected profit, the
realized gains from trade are at most the fraction `(x̄ - x̲) τ² / (n (x̄ - r)² (r - μ))` of
the potential gains, with `τ²` the variance of the virtual cost.

Proof sketch. `abs_gains_div_potentialGains_le S.measurable_alloc hn hμ hr.le`, then
`buildProb_le_perCapita hBIC hIR hn hr hprofit` multiplied by the nonnegative constant
`(x̄ - x̲) / (r - μ)` (`mul_le_mul_of_nonneg_left`, `div_nonneg`, `G.lo_le_hi`), and
`field_simp`/`ring` for the shape. -/
theorem abs_gains_div_potentialGains_le_perCapita {S : Mechanism (env fun _ : Fin n => G)}
    (hBIC : S.IsBIC) (hIR : S.IsIR) (hn : 0 < n) (hμ : G.mean < r) (hr : r < G.hi)
    (hprofit : 0 ≤ expectedProfit S (n * r)) :
    |gains (fun _ : Fin n => G) (n * r) S.alloc /
        potentialGains (fun _ : Fin n => G) (n * r)| ≤
      (G.hi - G.lo) * Var[G.virtualCost 1; G.law] /
        (n * (G.hi - r) ^ 2 * (r - G.mean)) := by
  have h1 := abs_gains_div_potentialGains_le S.measurable_alloc hn hμ hr.le
  have h2 := buildProb_le_perCapita hBIC hIR hn hr hprofit
  have hc : 0 ≤ (G.hi - G.lo) / (r - G.mean) :=
    div_nonneg (sub_nonneg.2 G.lo_le_hi) (sub_pos.2 hμ).le
  refine h1.trans ((mul_le_mul_of_nonneg_left h2 hc).trans_eq ?_)
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hr' : G.hi - r ≠ 0 := (sub_pos.2 hr).ne'
  have hμ' : r - G.mean ≠ 0 := (sub_pos.2 hμ).ne'
  field_simp

/-- **Headline.** Rob's Theorem 3 (1989, p. 324) for `μ < r < x̄`, for every mechanism, for
continuous densities.  Let the damages of `n` residents be independent with distribution `G`
and let the profit be `n * r`, with `r` between the mean and the highest damage.  Along every
sequence of incentive compatible, individually rational mechanisms with nonnegative expected
profit, the welfare ratio `W²_n`, the realized gains from trade (the firm's profit plus the
residents' utilities) over the potential gains, tends to zero.

Rob's assumption A.4 is not used, and the range includes `μ + α (μ - x̲) ≤ r < x̄`, outside
the range of his theorem.  The range `x̲ < r ≤ μ` and his Theorem 4 are not covered.

Proof sketch. `squeeze_zero_norm'` (`Real.norm_eq_abs`) with the bound
`(x̄ - x̲) / (r - μ) * buildProb _ (S n).alloc`, valid for `n > 0`
(`eventually_gt_atTop 0`, `abs_gains_div_potentialGains_le`), which tends to `0` by
`(tendsto_buildProb_zero hr hBIC hIR hprofit).const_mul _` and `mul_zero`. -/
theorem tendsto_gains_div_potentialGains_zero
    {S : ∀ n : ℕ, Mechanism (env fun _ : Fin n => G)} (hμ : G.mean < r) (hr : r < G.hi)
    (hBIC : ∀ n, (S n).IsBIC) (hIR : ∀ n, (S n).IsIR)
    (hprofit : ∀ n : ℕ, 0 ≤ expectedProfit (S n) (n * r)) :
    Tendsto (fun n : ℕ => gains (fun _ : Fin n => G) (n * r) (S n).alloc /
      potentialGains (fun _ : Fin n => G) (n * r)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (G.hi - G.lo) / (r - G.mean) *
      buildProb (fun _ : Fin n => G) (S n).alloc) atTop (𝓝 0) := by
    simpa using (tendsto_buildProb_zero hr hBIC hIR hprofit).const_mul
      ((G.hi - G.lo) / (r - G.mean))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs]
  exact abs_gains_div_potentialGains_le (S n).measurable_alloc hn hμ hr.le

/-- Rob's Theorem 3 for his operating rule `p*`, for `μ < r < x̄`: the gains from trade that
`p*` realizes are a vanishing fraction of the potential gains.  This uses only Chebyshev's
inequality for the sum of the virtual costs; `p*` is not shown to be feasible or optimal.

Proof sketch. As `tendsto_gains_div_potentialGains_zero`, with `measurable_virtualRule` and
`tendsto_buildProb_virtualRule_zero hr`. -/
theorem tendsto_gains_virtualRule_div_potentialGains_zero (hμ : G.mean < r) (hr : r < G.hi) :
    Tendsto (fun n : ℕ =>
      gains (fun _ : Fin n => G) (n * r) (virtualRule (fun _ : Fin n => G) (n * r)) /
        potentialGains (fun _ : Fin n => G) (n * r)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => (G.hi - G.lo) / (r - G.mean) *
      buildProb (fun _ : Fin n => G) (virtualRule (fun _ : Fin n => G) (n * r))) atTop
      (𝓝 0) := by
    simpa using (tendsto_buildProb_virtualRule_zero hr).const_mul
      ((G.hi - G.lo) / (r - G.mean))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.norm_eq_abs]
  exact abs_gains_div_potentialGains_le (measurable_virtualRule _ _) hn hμ hr.le

end Settlement

end Auctions
