/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Benchmarks
import Auctions.Probability.CdfTail

/-!
# The first-best gains from trade as an integral of distribution functions

The layer-cake formula for the first best: for independent seller and buyer distributions,

`E[max (b - s) 0] = ∫ t in S.lo..B.hi, S.cdf t * (1 - B.cdf t)`,

because `max (b - s) 0` is the length of the set of prices `t` with `s ≤ t < b`.  The formula
needs no assumption on the position of the two intervals: if `B.hi < S.lo` both sides vanish.

## Main statements

* `BilateralTrade.firstBest_eq_integral_integral`: the first best as an iterated expectation.
* `BilateralTrade.firstBest_eq_integral_cdf`: the layer-cake formula.
* `BilateralTrade.integral_cdf_mul_le_firstBest`: the integral over a subinterval is a lower
  bound.
* `BilateralTrade.firstBest_pos_iff`: there are gains from trade if and only if
  `S.lo < B.hi`.
* `BilateralTrade.prior_real_setOf_le_and_lt`: the probability of a rectangle
  `{θ | θ 0 ≤ x ∧ y < θ 1}`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- The integrand of the layer-cake formula is interval integrable between any two points.

Proof sketch.  `S.cdf` and `fun t => 1 - B.cdf t` are measurable (`S.measurable_cdf`,
`B.measurable_cdf`, `Measurable.const_sub`) and their product has absolute value at most `1`
(`S.cdf_nonneg`, `S.cdf_le_one`, `B.cdf_nonneg`, `B.cdf_le_one`, `abs_mul`, `abs_le`).  Reduce to
`a ≤ b` with `IntervalIntegrable.symm` and `le_total`, and apply
`MeasureTheory.intervalIntegrable_of_abs_le hab hQ hC` with `C = 1`. -/
theorem intervalIntegrable_cdf_mul (a b : ℝ) :
    IntervalIntegrable (fun t => S.cdf t * (1 - B.cdf t)) volume a b := by
  have hm : Measurable fun t => S.cdf t * (1 - B.cdf t) :=
    S.measurable_cdf.mul (measurable_const.sub B.measurable_cdf)
  have hC : ∀ t, |S.cdf t * (1 - B.cdf t)| ≤ 1 := fun t => by
    have h1 := S.cdf_nonneg t
    have h2 := S.cdf_le_one t
    have h3 := B.cdf_nonneg t
    have h4 := B.cdf_le_one t
    rw [abs_mul, abs_of_nonneg h1, abs_of_nonneg (sub_nonneg.2 h4)]
    nlinarith
  rcases le_total a b with hab | hab
  · exact intervalIntegrable_of_abs_le hab hm fun t _ => hC t
  · exact (intervalIntegrable_of_abs_le hab hm fun t _ => hC t).symm

/-- The first best as an iterated expectation: first over the buyer's value, then over the
seller's cost.

Proof sketch.  Let `f θ = max (θ 1 - θ 0) 0`, measurable.  `(integral_interim (env S B).μ
(integrable_max_sub S B) 0).symm` (the prior is `Measure.pi (env S B).μ` by `rfl`, and
`(env S B).μ 0 = S.law` by `env_μ_zero`) writes `firstBest S B` as `∫ s, interim (env S B).μ f 0 s
∂S.law`; `interim_zero S B hf s` evaluates the interim expectation as `∫ v, f ![s, v] ∂B.law`, and
`![s, v] 1 = v`, `![s, v] 0 = s` (`Matrix.cons_val_one`, `Matrix.cons_val_zero`). -/
theorem firstBest_eq_integral_integral :
    firstBest S B = ∫ s, (∫ v, max (v - s) 0 ∂B.law) ∂S.law := by
  have hf : Measurable fun θ : Fin 2 → ℝ => max (θ 1 - θ 0) 0 :=
    ((measurable_pi_apply 1).sub (measurable_pi_apply 0)).max measurable_const
  have h := integral_interim (env S B).μ (integrable_max_sub S B) 0
  refine h.symm.trans ?_
  rw [env_μ_zero]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  rw [interim_zero S B hf]
  simp

/-- The layer-cake formula with the upper limit `max S.hi B.hi`.

Proof sketch.  Put `H = max S.hi B.hi` and `Q t = 1 - B.cdf t`.  By
`firstBest_eq_integral_integral` and `MeasureTheory.integral_congr_ae` along `S.ae_le_hi` (so
`s ≤ S.hi ≤ H`), `B.integral_max_sub_law (le_max_right _ _)` turns the inner integral into
`∫ t in s..H, Q t`.  Then `MeasureTheory.integral_primitive_right` for `μ = S.law`, `a = S.lo`,
`b = H` (hypotheses: `S.law (Icc S.lo H) = 1` because `Icc S.lo S.hi ⊆ Icc S.lo H` and
`S.law_Icc`, with `prob_le_one`; `Q` measurable by `B.measurable_cdf`; `|Q t| ≤ 1`) gives
`∫ t in S.lo..H, Q t * S.law.real (Iio t)`; finish with `S.law_real_Iio` and `mul_comm`. -/
theorem firstBest_eq_integral_cdf_max :
    firstBest S B = ∫ t in S.lo..max S.hi B.hi, S.cdf t * (1 - B.cdf t) := by
  have hQ : Measurable fun t => 1 - B.cdf t := measurable_const.sub B.measurable_cdf
  have hμ : S.law (Icc S.lo (max S.hi B.hi)) = 1 :=
    le_antisymm prob_le_one
      (S.law_Icc ▸ measure_mono (Icc_subset_Icc_right (le_max_left _ _)))
  have hC : ∀ t ∈ Icc S.lo (max S.hi B.hi), |1 - B.cdf t| ≤ 1 := fun t _ => by
    have h3 := B.cdf_nonneg t
    have h4 := B.cdf_le_one t
    rw [abs_le]; constructor <;> linarith
  rw [firstBest_eq_integral_integral]
  simp_rw [B.integral_max_sub_law (le_max_right S.hi B.hi)]
  rw [integral_primitive_right hμ hQ hC]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [S.law_real_Iio, mul_comm]

/-- **The layer-cake formula for the first best.**

Proof sketch.  By `firstBest_eq_integral_cdf_max` and
`intervalIntegral.integral_add_adjacent_intervals` (with `intervalIntegrable_cdf_mul`),
`firstBest S B = (∫ t in S.lo..B.hi, _) + ∫ t in B.hi..max S.hi B.hi, _`.  The last integral is
`0`: on `uIcc B.hi (max S.hi B.hi) = Icc B.hi (max S.hi B.hi)` the factor `1 - B.cdf t` vanishes by
`B.cdf_of_hi_le` (`intervalIntegral.integral_congr`, `intervalIntegral.integral_zero`). -/
theorem firstBest_eq_integral_cdf :
    firstBest S B = ∫ t in S.lo..B.hi, S.cdf t * (1 - B.cdf t) := by
  have hzero : ∫ t in B.hi..max S.hi B.hi, S.cdf t * (1 - B.cdf t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_, intervalIntegral.integral_zero]
    intro t ht
    rw [uIcc_of_le (le_max_right _ _)] at ht
    simp [B.cdf_of_hi_le ht.1]
  rw [firstBest_eq_integral_cdf_max, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cdf_mul S B S.lo B.hi) (intervalIntegrable_cdf_mul S B B.hi _), hzero,
    add_zero]

/-- The integral of `S.cdf t * (1 - B.cdf t)` over a subinterval of `[S.lo, B.hi]` is a lower
bound for the first best.

Proof sketch.  Rewrite with `firstBest_eq_integral_cdf` and apply
`intervalIntegral.integral_mono_interval hc hcd hd _ (intervalIntegrable_cdf_mul S B _ _)`; the
integrand is nonnegative everywhere (`mul_nonneg`, `S.cdf_nonneg`, `sub_nonneg`, `B.cdf_le_one`),
so the almost-everywhere hypothesis is `Filter.Eventually.of_forall`. -/
theorem integral_cdf_mul_le_firstBest {c d : ℝ} (hc : S.lo ≤ c) (hcd : c ≤ d) (hd : d ≤ B.hi) :
    ∫ t in c..d, S.cdf t * (1 - B.cdf t) ≤ firstBest S B := by
  rw [firstBest_eq_integral_cdf]
  exact intervalIntegral.integral_mono_interval hc hcd hd
    (Filter.Eventually.of_forall fun t => mul_nonneg (S.cdf_nonneg t)
      (sub_nonneg.2 (B.cdf_le_one t)))
    (intervalIntegrable_cdf_mul S B _ _)

/-- **Headline.**  There are gains from trade if and only if the seller's lowest cost is below
the buyer's highest value.

Proof sketch.  If `S.lo < B.hi`, rewrite with `firstBest_eq_integral_cdf` and apply
`intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_cdf_mul S B _ _) _ h`: for
`t ∈ Ioo S.lo B.hi`, `0 < S.cdf t` (`S.cdf_pos_of_lo_lt`) and `0 < 1 - B.cdf t`
(`B.cdf_lt_one_of_lt_hi`).  Conversely, if `B.hi ≤ S.lo` then `firstBest S B = 0` by
`firstBest_eq_zero_of_le` (`not_lt`, `lt_irrefl`). -/
theorem firstBest_pos_iff : 0 < firstBest S B ↔ S.lo < B.hi := by
  constructor
  · intro h
    by_contra h'
    rw [firstBest_eq_zero_of_le S B (not_lt.1 h')] at h
    exact lt_irrefl _ h
  · intro h
    rw [firstBest_eq_integral_cdf]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on (intervalIntegrable_cdf_mul S B _ _)
      (fun t ht => mul_pos (S.cdf_pos_of_lo_lt ht.1) (sub_pos.2 (B.cdf_lt_one_of_lt_hi ht.2))) h

/-- The probability that the seller's cost is at most `x` and the buyer's value exceeds `y`.

Proof sketch.  The set is `Set.univ.pi ![Iic x, Ioi y]` (`ext θ`; `Fin.forall_fin_two`).  Unfold
`Environment.prior`; `MeasureTheory.Measure.pi_pi` and `Fin.prod_univ_two` give the measure
`S.law (Iic x) * B.law (Ioi y)`.  Pass to real values (`Measure.real`, `ENNReal.toReal_mul`):
`S.law.real (Iic x) = S.cdf x` by `rfl`, and `B.law.real (Ioi y) = 1 - B.cdf y` because
`Ioi y = (Iic y)ᶜ` (`Set.compl_Iic`) and `MeasureTheory.probReal_compl_eq_one_sub
measurableSet_Iic`. -/
theorem prior_real_setOf_le_and_lt (x y : ℝ) :
    (env S B).prior.real {θ | θ 0 ≤ x ∧ y < θ 1} = S.cdf x * (1 - B.cdf y) := by
  have hset : {θ : Fin 2 → ℝ | θ 0 ≤ x ∧ y < θ 1} = Set.univ.pi ![Iic x, Ioi y] := by
    ext θ
    simp [Fin.forall_fin_two]
  have hB : B.law.real (Ioi y) = 1 - B.cdf y := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
    rfl
  rw [hset, measureReal_def]
  change (Measure.pi (env S B).μ (Set.univ.pi ![Iic x, Ioi y])).toReal = _
  rw [Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul, ← hB]
  rfl

end BilateralTrade

end Auctions
