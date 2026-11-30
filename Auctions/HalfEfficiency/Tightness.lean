/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.DualBound
import Auctions.HalfEfficiency.FirstBest
import Auctions.HalfEfficiency.TightEstimates
import Auctions.HalfEfficiency.TightPair

/-!
# The constant `1 / 2` is tight for densities

For every `ε > 0` there is a pair of distributions with continuous positive densities whose
second-best gains from trade are at most `(1 / 2 + ε)` times the first-best gains
(`BilateralTrade.exists_secondBest_le_mul_firstBest`).  Hence no constant above `1 / 2` can
replace `1 / 2` in a bound `c * firstBest ≤ secondBest` valid for all pairs
(`BilateralTrade.le_half_of_forall_mul_firstBest_le_secondBest`).  The same holds for the larger
class of weakly budget balanced mechanisms, which has the same second best
(`BilateralTrade.exists_forall_gains_le_mul_firstBest`,
`BilateralTrade.le_half_of_forall_exists_mul_firstBest_le_gains`).

The pair is `TightParams.seller`, `TightParams.buyer` with `η = d ^ 2`.

* Second best from above: weak duality at the multiplier `a` (`one_sub_mul_secondBest_le`) and
  the sign of the virtual gain (`TightParams.virtualGain_nonpos`) give
  `(1 - a) * secondBest ≤ P(cost ≤ d, value > 1 - d) = Φ d ^ 2`.
* First best from below: the layer-cake formula gives
  `firstBest ≥ ∫ t in d..1 - d, Φ t * Φ (1 - t)`, which is at least
  `2 * κ ^ (2 * a) * ((1 / 2) ^ (1 - a) - d ^ (1 - a)) / (1 - a)` with `κ = η * d / (d + η)`.
* Ratio: `secondBest / firstBest` is at most
  `((1 + d) / (1 - d)) ^ 2 / (2 * ((1 / 2) ^ (1 - a) - d ^ (1 - a)))`,
  which tends to `2 ^ (1 - a) / 2` as `d → 0`, and `2 ^ (1 - a) / 2 → 1 / 2` as `a → 1`.

Relation to Liu, Qin, Ren and Wang, *Second-Best Bilateral Trade is 1/2 Efficient*
(arXiv:2606.03849).  Their extremal family has atoms and is outside `ValueDistribution`; they
compute its second best exactly.  The statement here is for the smaller class of densities, and
its proof is different and shorter: one multiplier and weak duality instead of the exact optimum.
Their closed forms for the atomic family are not formalized.
-/

open MeasureTheory Function Set Filter Topology

namespace Auctions

namespace BilateralTrade

namespace TightParams

variable (P : TightParams)

/-- There are gains from trade in the tight pair. -/
theorem firstBest_pos : 0 < firstBest P.seller P.buyer :=
  (firstBest_pos_iff _ _).mpr (by simp)

/-- The expected positive part of the virtual gain at the multiplier `a` is at most `Φ d ^ 2`.

Proof sketch.  Let `R = {θ | θ 0 ≤ P.d ∧ 1 - P.d < θ 1}`, measurable (`measurableSet_le`,
`measurableSet_lt`, `measurable_pi_apply`, `MeasurableSet.inter`).  Apply
`integral_max_virtualGain_le_prior_real _ _ ⟨P.a_pos.le, P.a_lt_one.le⟩ hR` with
`virtualGain_le_one` and, for `θ ∉ R` (so `P.d < θ 0 ∨ θ 1 ≤ 1 - P.d` by `not_and_or`, `not_le`,
`not_lt`), `virtualGain_nonpos`.  Then `prior_real_setOf_le_and_lt` evaluates the probability of
`R` as `P.seller.cdf P.d * (1 - P.buyer.cdf (1 - P.d))`; `cdf_seller_of_le` at `s = P.d` and
`one_sub_cdf_buyer` at `b = 1 - P.d` (with `sub_sub_cancel`) give `Φ d * Φ d`; `sq`. -/
theorem integral_max_virtualGain_le :
    ∫ θ, max (virtualGain P.seller P.buyer P.a θ) 0 ∂(env P.seller P.buyer).prior ≤
      tightPhi P.a P.η P.d ^ 2 := by
  have hR : MeasurableSet {θ : Fin 2 → ℝ | θ 0 ≤ P.d ∧ 1 - P.d < θ 1} :=
    (measurableSet_le (measurable_pi_apply 0) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 1))
  refine (integral_max_virtualGain_le_prior_real _ _ ⟨P.a_pos.le, P.a_lt_one.le⟩ hR
    (fun θ hθ => P.virtualGain_le_one hθ) fun θ hθ hθR => P.virtualGain_nonpos hθ ?_).trans_eq ?_
  · simp only [mem_ofPred_eq, not_and_or, not_le, not_lt] at hθR
    exact hθR.imp le_of_lt id
  · have h1 : 1 - P.d ∈ Icc (0 : ℝ) (1 - P.d) := ⟨by linarith [P.d_lt_half], le_rfl⟩
    rw [prior_real_setOf_le_and_lt, P.cdf_seller_of_le ⟨le_rfl, P.d_lt_one.le⟩,
      P.one_sub_cdf_buyer h1, sub_sub_cancel, sq]

/-- **Upper bound for the second best of the tight pair.**

Proof sketch.  `one_sub_mul_secondBest_le _ _ ⟨P.a_pos.le, P.a_lt_one.le⟩` and
`integral_max_virtualGain_le P` give `(1 - a) * secondBest ≤ Φ d ^ 2`; divide by `1 - a > 0`
(`le_div_iff₀'`). -/
theorem secondBest_le :
    secondBest P.seller P.buyer ≤ tightPhi P.a P.η P.d ^ 2 / (1 - P.a) := by
  rw [le_div_iff₀' (sub_pos.mpr P.a_lt_one)]
  exact (one_sub_mul_secondBest_le _ _ ⟨P.a_pos.le, P.a_lt_one.le⟩).trans
    P.integral_max_virtualGain_le

/-- **Lower bound for the first best of the tight pair.**

Proof sketch.  `integral_cdf_mul_le_firstBest P.seller P.buyer` with `c = P.d` and `d = 1 - P.d`
(hypotheses: `P.seller.lo = 0 ≤ P.d`, `P.d_le_one_sub`, `1 - P.d ≤ 1 = P.buyer.hi`) bounds the
first best below by `∫ t in d..1 - d, P.seller.cdf t * (1 - P.buyer.cdf t)`.  On
`uIcc d (1 - d) = Icc d (1 - d)` the integrand is `Φ t * Φ (1 - t)` by `cdf_seller_of_le` and
`one_sub_cdf_buyer` (`intervalIntegral.integral_congr`).  Conclude with
`le_integral_tightPhi_mul P.a_pos.le P.a_lt_one P.η_pos P.d_pos P.d_lt_half.le`. -/
theorem le_firstBest :
    2 * (P.η * P.d / (P.d + P.η)) ^ (2 * P.a) *
        (((1 / 2 : ℝ) ^ (1 - P.a) - P.d ^ (1 - P.a)) / (1 - P.a)) ≤
      firstBest P.seller P.buyer := by
  refine (le_integral_tightPhi_mul P.a_pos.le P.a_lt_one P.η_pos P.d_pos P.d_lt_half.le).trans
    (le_of_eq_of_le ?_ (integral_cdf_mul_le_firstBest P.seller P.buyer (c := P.d) (d := 1 - P.d)
      (by simp [P.d_pos.le]) P.d_le_one_sub (by simp [P.d_pos.le])))
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le P.d_le_one_sub] at ht
  rw [P.cdf_seller_of_le ⟨ht.1, by linarith [ht.2, P.d_pos]⟩,
    P.one_sub_cdf_buyer ⟨by linarith [ht.1, P.d_pos], ht.2⟩]

end TightParams

/-- **The ratio of the benchmarks for the tight pair with `η = d ^ 2`.**

Proof sketch.  Let `P = TightParams.ofSq a d ha ha1 hd hd2`, `κ = d ^ 2 * d / (d + d ^ 2)`,
`A = ((1 + d) / (1 - d)) ^ 2` and `D = (1 / 2) ^ (1 - a) - d ^ (1 - a)`, with `0 < D` by
`Real.rpow_lt_rpow hd.le hd2 (sub_pos.mpr ha1)`.  By `P.secondBest_le` and
`tightPhi_sq_le ha.le ha1.le hd _`, `secondBest ≤ A * κ ^ (2 * a) / (1 - a)`
(`div_le_div_of_nonneg_right`); by `P.le_firstBest`,
`2 * κ ^ (2 * a) * (D / (1 - a)) ≤ firstBest`.  Multiply the second inequality by
`A / (2 * D) ≥ 0` (`mul_le_mul_of_nonneg_left`) and check
`A / (2 * D) * (2 * κ ^ (2 * a) * (D / (1 - a))) = A * κ ^ (2 * a) / (1 - a)` with `field_simp`. -/
theorem secondBest_le_mul_firstBest_ofSq {a d : ℝ} (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d)
    (hd2 : d < 1 / 2) :
    secondBest (TightParams.ofSq a d ha ha1 hd hd2).seller
        (TightParams.ofSq a d ha ha1 hd hd2).buyer ≤
      ((1 + d) / (1 - d)) ^ 2 / (2 * ((1 / 2 : ℝ) ^ (1 - a) - d ^ (1 - a))) *
        firstBest (TightParams.ofSq a d ha ha1 hd hd2).seller
          (TightParams.ofSq a d ha ha1 hd hd2).buyer := by
  set P := TightParams.ofSq a d ha ha1 hd hd2
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hD : 0 < (1 / 2 : ℝ) ^ (1 - a) - d ^ (1 - a) :=
    sub_pos.mpr (Real.rpow_lt_rpow hd.le hd2 h1a)
  have h1 : secondBest P.seller P.buyer ≤ tightPhi a (d ^ 2) d ^ 2 / (1 - a) := P.secondBest_le
  have h2 := tightPhi_sq_le ha.le ha1.le hd (by linarith)
  have h3 : 2 * (d ^ 2 * d / (d + d ^ 2)) ^ (2 * a) *
      (((1 / 2 : ℝ) ^ (1 - a) - d ^ (1 - a)) / (1 - a)) ≤ firstBest P.seller P.buyer :=
    P.le_firstBest
  calc secondBest P.seller P.buyer
      ≤ ((1 + d) / (1 - d)) ^ 2 * (d ^ 2 * d / (d + d ^ 2)) ^ (2 * a) / (1 - a) :=
        h1.trans (div_le_div_of_nonneg_right h2 h1a.le)
    _ = ((1 + d) / (1 - d)) ^ 2 / (2 * ((1 / 2 : ℝ) ^ (1 - a) - d ^ (1 - a))) *
          (2 * (d ^ 2 * d / (d + d ^ 2)) ^ (2 * a) *
            (((1 / 2 : ℝ) ^ (1 - a) - d ^ (1 - a)) / (1 - a))) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Some exponent `a ∈ (0, 1)` has `2 ^ (1 - a) / 2 < 1 / 2 + ε`.

Proof sketch.  `z ↦ (2 : ℝ) ^ z` is continuous (`Real.continuous_const_rpow`) with value `1` at
`0` (`Real.rpow_zero`), so `{z | 2 ^ z < 1 + 2 * ε}` is a neighbourhood of `0`
(`Filter.Tendsto.eventually` with `gt_mem_nhds`); by `Metric.eventually_nhds_iff` it contains a
ball of
some radius `δ > 0`.  Take `z = min (δ / 2) (1 / 2)` and `a = 1 - z`; then `a ∈ Ioo 0 1`,
`1 - a = z` and `2 ^ z / 2 < (1 + 2 * ε) / 2 = 1 / 2 + ε`. -/
theorem exists_two_rpow_div_two_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioo (0 : ℝ) 1, (2 : ℝ) ^ (1 - a) / 2 < 1 / 2 + ε := by
  have hc : Tendsto (fun z : ℝ => (2 : ℝ) ^ z) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  obtain ⟨z, hz, hz1⟩ := ((hc.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + 2 * ε))).and
    (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).exists
  refine ⟨1 - z, ⟨by linarith [hz1.2], by linarith [hz1.1]⟩, ?_⟩
  rw [sub_sub_cancel]
  linarith

/-- For a fixed exponent the ratio bound tends to `2 ^ (1 - a) / 2` as `d → 0`: it is below any
larger constant for some `d ∈ (0, 1 / 2)`.

Proof sketch.  Let `z = 1 - a > 0` and
`f d = ((1 + d) / (1 - d)) ^ 2 / (2 * ((1 / 2) ^ z - d ^ z))`.  At `d = 0`: `0 ^ z = 0`
(`Real.zero_rpow`), so `f 0 = 1 / (2 * (1 / 2) ^ z) = 2 ^ z / 2` (`Real.inv_rpow`, `one_div`,
`field_simp`).  `f` is continuous at `0`: `d ↦ d ^ z` by `Real.continuousAt_rpow_const 0 z
(Or.inr hz.le)`, the denominators `1 - d` and `2 * ((1 / 2) ^ z - d ^ z)` are nonzero at `0`
(`ContinuousAt.div`, `ContinuousAt.pow`).  Hence `f d < c` on a ball of radius `δ > 0` around `0`
(`Filter.Tendsto.eventually` with `gt_mem_nhds`, `Metric.eventually_nhds_iff`); take
`d = min (δ / 2) (1 / 4)`, which lies in `Ioo 0 (1 / 2)`. -/
theorem exists_ratio_le {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {c : ℝ}
    (hc : (2 : ℝ) ^ (1 - a) / 2 < c) :
    ∃ d ∈ Ioo (0 : ℝ) (1 / 2),
      ((1 + d) / (1 - d)) ^ 2 / (2 * ((1 / 2 : ℝ) ^ (1 - a) - d ^ (1 - a))) ≤ c := by
  have hz : 0 < 1 - a := sub_pos.mpr ha.2
  set f : ℝ → ℝ := fun d => ((1 + d) / (1 - d)) ^ 2 / (2 * ((1 / 2 : ℝ) ^ (1 - a) - d ^ (1 - a)))
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (1 - a) := Real.rpow_pos_of_pos (by norm_num) _
  have hf0 : f 0 = (2 : ℝ) ^ (1 - a) / 2 := by
    simp only [f, Real.zero_rpow hz.ne', add_zero, sub_zero, div_one, one_pow, sub_zero]
    rw [Real.div_rpow zero_le_one zero_le_two, Real.one_rpow]
    field_simp
  have hcont : ContinuousAt f 0 := by
    have hnum : ContinuousAt (fun d : ℝ => ((1 + d) / (1 - d)) ^ 2) 0 :=
      ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id)
        (by norm_num : (1 : ℝ) - 0 ≠ 0)).pow 2
    have hden : ContinuousAt (fun d : ℝ => 2 * ((1 / 2 : ℝ) ^ (1 - a) - d ^ (1 - a))) 0 :=
      continuousAt_const.mul (continuousAt_const.sub
        (Real.continuousAt_rpow_const 0 (1 - a) (Or.inr hz.le)))
    have hne : 2 * ((1 / 2 : ℝ) ^ (1 - a) - (0 : ℝ) ^ (1 - a)) ≠ 0 := by
      rw [Real.zero_rpow hz.ne', sub_zero]
      exact mul_ne_zero two_ne_zero hpos.ne'
    exact hnum.div hden hne
  have hev : ∀ᶠ d in 𝓝[>] (0 : ℝ), f d < c :=
    (hcont.tendsto.eventually (gt_mem_nhds (hf0 ▸ hc))).filter_mono nhdsWithin_le_nhds
  obtain ⟨d, hd, hd1⟩ := (hev.and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact ⟨d, hd1, hd.le⟩

/-- **Headline.**  **The constant `1 / 2` is tight within the class of densities.**  For every
`ε > 0` there are a seller and a buyer distribution, each with a continuous positive density on
`[0, 1]`, with positive first-best gains from trade and second-best gains at most
`(1 / 2 + ε)` times the first best.

The pair is `TightParams.seller`, `TightParams.buyer` for `TightParams.ofSq a d`; it is a smoothed
version of the extremal family of Liu, Qin, Ren and Wang (which has atoms), not that family
itself. -/
theorem exists_secondBest_le_mul_firstBest {ε : ℝ} (hε : 0 < ε) :
    ∃ S B : ValueDistribution, S.lo = 0 ∧ S.hi = 1 ∧ B.lo = 0 ∧ B.hi = 1 ∧
      0 < firstBest S B ∧ secondBest S B ≤ (1 / 2 + ε) * firstBest S B := by
  obtain ⟨a, ha, h⟩ := exists_two_rpow_div_two_lt hε
  obtain ⟨d, hd, hd'⟩ := exists_ratio_le ha h
  exact ⟨_, _, TightParams.seller_lo _, TightParams.seller_hi _, TightParams.buyer_lo _,
    TightParams.buyer_hi _, (TightParams.ofSq a d ha.1 ha.2 hd.1 hd.2).firstBest_pos,
    (secondBest_le_mul_firstBest_ofSq ha.1 ha.2 hd.1 hd.2).trans
      (mul_le_mul_of_nonneg_right hd' (firstBest_nonneg _ _))⟩

/-- **Headline.**  **Tightness for weakly budget balanced mechanisms.**  For every `ε > 0` there
are a seller and a buyer distribution with continuous positive densities on `[0, 1]` and positive
first-best gains from trade, for which no Bayesian incentive compatible, interim individually
rational, weakly budget balanced mechanism yields more than `(1 / 2 + ε)` times the first best.
Ex post budget balanced mechanisms are a special case
(`Mechanism.IsBudgetBalanced.isWeaklyBudgetBalanced`). -/
theorem exists_forall_gains_le_mul_firstBest {ε : ℝ} (hε : 0 < ε) :
    ∃ S B : ValueDistribution, S.lo = 0 ∧ S.hi = 1 ∧ B.lo = 0 ∧ B.hi = 1 ∧
      0 < firstBest S B ∧ ∀ M : Mechanism (env S B), M.IsBIC → M.IsIR →
        M.IsWeaklyBudgetBalanced → gains S B M.alloc ≤ (1 / 2 + ε) * firstBest S B := by
  obtain ⟨S, B, hS0, hS1, hB0, hB1, hpos, h⟩ := exists_secondBest_le_mul_firstBest hε
  exact ⟨S, B, hS0, hS1, hB0, hB1, hpos, fun M hBIC hIR hW =>
    (gains_le_secondBest_of_isWeaklyBudgetBalanced hBIC hIR hW).trans h⟩

/-- **Headline.**  **No constant above `1 / 2` works.**  If `c * firstBest S B ≤ secondBest S B`
for all pairs of distributions with continuous positive densities, then `c ≤ 1 / 2`. -/
theorem le_half_of_forall_mul_firstBest_le_secondBest {c : ℝ}
    (h : ∀ S B : ValueDistribution, c * firstBest S B ≤ secondBest S B) : c ≤ 1 / 2 := by
  by_contra hc
  obtain ⟨S, B, -, -, -, -, hpos, hSB⟩ :=
    exists_secondBest_le_mul_firstBest (ε := (c - 1 / 2) / 2) (by linarith)
  have := le_of_mul_le_mul_right ((h S B).trans hSB) hpos
  linarith

/-- **Headline.**  **No guarantee above `1 / 2`, for weakly budget balanced mechanisms.**  If for
every pair of distributions with continuous positive densities some Bayesian incentive compatible,
interim individually rational, weakly budget balanced mechanism yields at least `c` times the
first best, then `c ≤ 1 / 2`. -/
theorem le_half_of_forall_exists_mul_firstBest_le_gains {c : ℝ}
    (h : ∀ S B : ValueDistribution, ∃ M : Mechanism (env S B), M.IsBIC ∧ M.IsIR ∧
      M.IsWeaklyBudgetBalanced ∧ c * firstBest S B ≤ gains S B M.alloc) : c ≤ 1 / 2 :=
  le_half_of_forall_mul_firstBest_le_secondBest fun S B =>
    let ⟨_, hBIC, hIR, hW, hc⟩ := h S B
    hc.trans (gains_le_secondBest_of_isWeaklyBudgetBalanced hBIC hIR hW)

end BilateralTrade

end Auctions
