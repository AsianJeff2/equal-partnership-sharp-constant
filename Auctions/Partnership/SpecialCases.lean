/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Condition

/-!
# The Cramton–Gibbons–Klemperer sum for equal shares and for a single owner

* With equal shares the sum is nonnegative
  (`Partnership.dissolutionSurplus_nonneg_of_share_eq`).
* When one partner owns everything the sum is negative
  (`Partnership.dissolutionSurplus_neg_of_share_eq_one`): it equals
  `-(n - 1) * ∫ u in lo..hi, G u * (1 - F u)`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace ValueDistribution

variable (F : ValueDistribution)

/-- A lower bound for one term of the Cramton–Gibbons–Klemperer sum: replace `u` by the
threshold `v` in both integrals.

Proof sketch. On `[v, hi]`, `(1 - F.cdf u) * v * g u ≤ (1 - F.cdf u) * u * g u` because
`0 ≤ 1 - F.cdf u` (`F.cdf_le_one`) and `0 ≤ g u` (`maxPdf_nonneg`); on `[lo, v]`,
`F.cdf u * u * g u ≤ F.cdf u * v * g u`.  Integrate both with
`intervalIntegral.integral_mono_on` (integrands continuous on the interval).  The bound is
`v * (∫ u in v..hi, g u - ∫ u in lo..hi, F.cdf u * g u)` after
`intervalIntegral.integral_const_mul`, `intervalIntegral.integral_sub` and
`intervalIntegral.integral_add_adjacent_intervals`; evaluate with `integral_maxPdf`,
`maxCdf_hi` and `integral_cdf_mul_maxPdf`. -/
theorem mul_le_integral_one_sub_cdf_mul_sub_integral_cdf_mul (m : ℕ) {v : ℝ}
    (hv : v ∈ Icc F.lo F.hi) :
    v * (1 - F.maxCdf m v - (m : ℝ) / (m + 1)) ≤
      (∫ u in v..F.hi, (1 - F.cdf u) * u * F.maxPdf m u)
        - ∫ u in F.lo..v, F.cdf u * u * F.maxPdf m u := by
  have hcdf := F.continuousOn_cdf
  have hg := F.continuousOn_maxPdf m
  -- every integrand below is continuous on `[lo, hi]`, hence integrable on subintervals
  have ii : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc F.lo F.hi) → ∀ {a b : ℝ},
      a ∈ Icc F.lo F.hi → b ∈ Icc F.lo F.hi → IntervalIntegrable f volume a b :=
    fun hf _ _ ha hb => (hf.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have hcg : ContinuousOn (fun u => F.cdf u * F.maxPdf m u) (Icc F.lo F.hi) := hcdf.mul hg
  have hlo := F.lo_mem_Icc
  have hhi := F.hi_mem_Icc
  have h1 : (∫ u in v..F.hi, (1 - F.cdf u) * v * F.maxPdf m u)
      ≤ ∫ u in v..F.hi, (1 - F.cdf u) * u * F.maxPdf m u := by
    refine intervalIntegral.integral_mono_on hv.2
      (ii (((continuousOn_const.sub hcdf).mul continuousOn_const).mul hg) hv hhi)
      (ii (((continuousOn_const.sub hcdf).mul continuousOn_id).mul hg) hv hhi) ?_
    intro u hu
    have hu' : u ∈ Icc F.lo F.hi := ⟨hv.1.trans hu.1, hu.2⟩
    have hgu := F.maxPdf_nonneg m hu'
    have hFu := F.cdf_le_one u
    have : 0 ≤ (1 - F.cdf u) * F.maxPdf m u := mul_nonneg (by linarith) hgu
    nlinarith [hu.1]
  have h2 : (∫ u in F.lo..v, F.cdf u * u * F.maxPdf m u)
      ≤ ∫ u in F.lo..v, F.cdf u * v * F.maxPdf m u := by
    refine intervalIntegral.integral_mono_on hv.1
      (ii ((hcdf.mul continuousOn_id).mul hg) hlo hv)
      (ii ((hcdf.mul continuousOn_const).mul hg) hlo hv) ?_
    intro u hu
    have hu' : u ∈ Icc F.lo F.hi := ⟨hu.1, hu.2.trans hv.2⟩
    have : 0 ≤ F.cdf u * F.maxPdf m u := mul_nonneg (F.cdf_nonneg u) (F.maxPdf_nonneg m hu')
    nlinarith [hu.2]
  have h3 : (∫ u in v..F.hi, (1 - F.cdf u) * v * F.maxPdf m u)
      = v * ((∫ u in v..F.hi, F.maxPdf m u) - ∫ u in v..F.hi, F.cdf u * F.maxPdf m u) := by
    have : (fun u => (1 - F.cdf u) * v * F.maxPdf m u)
        = fun u => v * (F.maxPdf m u - F.cdf u * F.maxPdf m u) := by
      funext u; ring
    rw [this, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (ii hg hv hhi) (ii hcg hv hhi)]
  have h4 : (∫ u in F.lo..v, F.cdf u * v * F.maxPdf m u)
      = v * ∫ u in F.lo..v, F.cdf u * F.maxPdf m u := by
    have : (fun u => F.cdf u * v * F.maxPdf m u) = fun u => v * (F.cdf u * F.maxPdf m u) := by
      funext u; ring
    rw [this, intervalIntegral.integral_const_mul]
  have h5 : (∫ u in F.lo..v, F.cdf u * F.maxPdf m u) + ∫ u in v..F.hi, F.cdf u * F.maxPdf m u
      = (m : ℝ) / (m + 1) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (ii hcg hlo hv)
      (ii hcg hv hhi), integral_cdf_mul_maxPdf]
  rw [F.integral_maxPdf m hv hhi, maxCdf_hi] at h3
  have key : v * (1 - F.maxCdf m v - (m : ℝ) / (m + 1))
      = v * ((1 - F.maxCdf m v) - ∫ u in v..F.hi, F.cdf u * F.maxPdf m u)
        - v * ∫ u in F.lo..v, F.cdf u * F.maxPdf m u := by
    rw [← h5]; ring
  linarith

end ValueDistribution

namespace Partnership

variable {ι : Type*} [Fintype ι] (P : Partnership ι)

/-- **Equal shares satisfy the Cramton–Gibbons–Klemperer condition.**

Proof sketch. `Finset.sum_nonneg`.  For each `i`,
`ValueDistribution.mul_le_integral_one_sub_cdf_mul_sub_integral_cdf_mul` with
`m = Fintype.card ι - 1` and `v = P.worstOffValue i` bounds the term below by
`v * (1 - P.share i - (n - 1) / n)` (`rivalCdf_worstOffValue`, `Nat.cast_sub`,
`Nat.sub_add_cancel`), and the bracket vanishes when `P.share i = 1 / n` (`field_simp`). -/
theorem dissolutionSurplus_nonneg_of_share_eq [Nontrivial ι]
    (h : ∀ i, P.share i = 1 / (Fintype.card ι : ℝ)) : 0 ≤ P.dissolutionSurplus := by
  refine Finset.sum_nonneg fun i _ => le_trans (le_of_eq ?_)
    (P.dist.mul_le_integral_one_sub_cdf_mul_sub_integral_cdf_mul (Fintype.card ι - 1)
      (P.worstOffValue_mem i))
  have hG : P.dist.maxCdf (Fintype.card ι - 1) (P.worstOffValue i) = P.share i :=
    P.rivalCdf_worstOffValue i
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := by positivity
  rw [hG, h i, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
  field_simp
  ring

/-- The worst-off valuation of a partner who owns everything is the highest valuation. -/
theorem worstOffValue_of_share_eq_one [Nontrivial ι] {i : ι} (h : P.share i = 1) :
    P.worstOffValue i = P.dist.hi :=
  (P.eq_worstOffValue P.dist.hi_mem_Icc (by rw [rivalCdf, P.dist.maxCdf_hi, h])).symm

/-- The worst-off valuation of a partner who owns nothing is the lowest valuation. -/
theorem worstOffValue_of_share_eq_zero [Nontrivial ι] {i : ι} (h : P.share i = 0) :
    P.worstOffValue i = P.dist.lo :=
  (P.eq_worstOffValue P.dist.lo_mem_Icc
    (by rw [rivalCdf, P.dist.maxCdf_lo (card_sub_one_ne_zero (ι := ι)), h])).symm

/-- The Cramton–Gibbons–Klemperer sum when partner `i` owns everything: minus `n - 1` times the
expected gap between the highest of `n` and the highest of `n - 1` valuations.

Proof sketch. Start from `dissolutionSurplus_eq` and split off the term `i`
(`Finset.add_sum_erase`).  For `i`: `worstOffValue_of_share_eq_one` and
`intervalIntegral.integral_same` give `hi - hi * 1 - 0 = 0`.  For `j ≠ i`:
`share_eq_zero_of_share_eq_one` and `worstOffValue_of_share_eq_zero` give
`hi - ∫ u in lo..hi, G u`; there are `n - 1` such terms (`Finset.sum_const`,
`Finset.card_erase_of_mem`, `Finset.card_univ`).  Finally
`∫ G - ∫ F ^ n = ∫ G * (1 - F)` by `intervalIntegral.integral_sub`
(`ValueDistribution.intervalIntegrable_maxCdf`), `ValueDistribution.maxCdf_succ` and
`Nat.sub_add_cancel`. -/
theorem dissolutionSurplus_of_share_eq_one [DecidableEq ι] [Nontrivial ι] {i : ι}
    (h : P.share i = 1) :
    P.dissolutionSurplus =
      -(((Fintype.card ι : ℝ) - 1)
        * ∫ u in P.dist.lo..P.dist.hi, P.rivalCdf u * (1 - P.dist.cdf u)) := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hc : ∀ u, P.dist.maxCdf (Fintype.card ι) u = P.rivalCdf u * P.dist.cdf u := fun u => by
    rw [rivalCdf, ← P.dist.maxCdf_succ, Nat.sub_add_cancel hn]
  have hint : (∫ u in P.dist.lo..P.dist.hi, P.rivalCdf u * (1 - P.dist.cdf u))
      = (∫ u in P.dist.lo..P.dist.hi, P.rivalCdf u)
        - ∫ u in P.dist.lo..P.dist.hi, P.dist.maxCdf (Fintype.card ι) u := by
    have hG : IntervalIntegrable P.rivalCdf volume P.dist.lo P.dist.hi :=
      P.dist.intervalIntegrable_maxCdf _ _ _
    rw [← intervalIntegral.integral_sub hG (P.dist.intervalIntegrable_maxCdf _ _ _)]
    congr 1
    funext u
    rw [hc]
    ring
  have hi_term : P.dist.hi - P.worstOffValue i * P.share i
      - (∫ u in P.worstOffValue i..P.dist.hi, P.rivalCdf u) = 0 := by
    rw [P.worstOffValue_of_share_eq_one h, h, intervalIntegral.integral_same]
    ring
  have hj_term : ∀ j ∈ Finset.univ.erase i,
      P.dist.hi - P.worstOffValue j * P.share j
        - (∫ u in P.worstOffValue j..P.dist.hi, P.rivalCdf u)
        = P.dist.hi - ∫ u in P.dist.lo..P.dist.hi, P.rivalCdf u := by
    intro j hj
    have hj0 := P.share_eq_zero_of_share_eq_one h (Finset.ne_of_mem_erase hj)
    rw [P.worstOffValue_of_share_eq_zero hj0, hj0]
    ring
  rw [P.dissolutionSurplus_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi_term,
    Finset.sum_congr rfl hj_term, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one, hint]
  ring

/-- **Sole ownership violates the Cramton–Gibbons–Klemperer condition.** -/
theorem dissolutionSurplus_neg_of_share_eq_one [Nontrivial ι] {i : ι} (h : P.share i = 1) :
    P.dissolutionSurplus < 0 := by
  classical
  rw [P.dissolutionSurplus_of_share_eq_one h]
  have hn : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card (α := ι)
  exact neg_neg_of_pos (mul_pos (sub_pos.mpr hn)
    (P.dist.integral_maxCdf_mul_one_sub_cdf_pos (Fintype.card ι - 1)))

end Partnership

end Auctions
