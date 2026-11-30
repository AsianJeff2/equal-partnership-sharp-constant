/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.WorstOffType

/-!
# The Cramton–Gibbons–Klemperer condition

For a partnership with `n` partners, shares `rᵢ`, value distribution `F` on `[lo, hi]`, and
worst-off valuations `vᵢ*`, Cramton, Gibbons and Klemperer (1987, Theorem 1) consider the sum

`∑ i, (∫ u in vᵢ*..hi, (1 - F u) * u dG(u) - ∫ u in lo..vᵢ*, F u * u dG(u))`,

where `G = F ^ (n - 1)`.  Here `dG(u)` is written `g u du` with the density
`g u = (n - 1) * F u ^ (n - 2) * f u` (`Partnership.rivalPdf`).  This sum is
`Partnership.dissolutionSurplus`.

## Main statements

* `Partnership.dissolutionSurplus_eq`: the sum in terms of distribution functions only.
* `Partnership.vcgSurplus_env`: the sum is the VCG surplus of the partnership environment.
-/

open MeasureTheory Function Set

namespace Auctions

namespace ValueDistribution

variable (F : ValueDistribution)

/-- One term of the Cramton–Gibbons–Klemperer sum, for a threshold `v` and the highest of `m`
rival valuations, in terms of distribution functions.

Proof sketch. All integrands are continuous on the interval (`F.continuousOn_cdf`,
`continuousOn_maxPdf`, `continuousOn_id`), hence interval integrable on subintervals.  Write
`(1 - F.cdf u) * u * g u = u * g u - F.cdf u * u * g u` (`intervalIntegral.integral_sub`) and
join the two integrals of `F.cdf u * u * g u` over `v..hi` and `lo..v` with
`intervalIntegral.integral_add_adjacent_intervals`.  Then apply `integral_id_mul_maxPdf` and
`integral_cdf_mul_id_mul_maxPdf`. -/
theorem integral_one_sub_cdf_mul_sub_integral_cdf_mul (m : ℕ) {v : ℝ}
    (hv : v ∈ Icc F.lo F.hi) :
    (∫ u in v..F.hi, (1 - F.cdf u) * u * F.maxPdf m u)
        - ∫ u in F.lo..v, F.cdf u * u * F.maxPdf m u =
      F.hi - v * F.maxCdf m v - (∫ u in v..F.hi, F.maxCdf m u)
        - (m : ℝ) / (m + 1) * (F.hi - ∫ u in F.lo..F.hi, F.maxCdf (m + 1) u) := by
  have hint : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc F.lo F.hi) →
      ∀ {s t : ℝ}, s ∈ Icc F.lo F.hi → t ∈ Icc F.lo F.hi → IntervalIntegrable f volume s t :=
    fun hf _ _ hs ht => (hf.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
  have hg : ContinuousOn (fun u => u * F.maxPdf m u) (Icc F.lo F.hi) :=
    continuousOn_id.mul (F.continuousOn_maxPdf m)
  have hFg : ContinuousOn (fun u => F.cdf u * u * F.maxPdf m u) (Icc F.lo F.hi) :=
    (F.continuousOn_cdf.mul continuousOn_id).mul (F.continuousOn_maxPdf m)
  have hsplit : (∫ u in v..F.hi, (1 - F.cdf u) * u * F.maxPdf m u) =
      (∫ u in v..F.hi, u * F.maxPdf m u) - ∫ u in v..F.hi, F.cdf u * u * F.maxPdf m u := by
    rw [← intervalIntegral.integral_sub (hint hg hv F.hi_mem_Icc) (hint hFg hv F.hi_mem_Icc)]
    congr 1
    ext u
    ring
  have hjoin := intervalIntegral.integral_add_adjacent_intervals
    (hint hFg F.lo_mem_Icc hv) (hint hFg hv F.hi_mem_Icc)
  rw [hsplit, F.integral_id_mul_maxPdf m hv, ← F.integral_cdf_mul_id_mul_maxPdf m, ← hjoin]
  ring

end ValueDistribution

namespace Partnership

variable {ι : Type*} [Fintype ι] (P : Partnership ι)

/-- The left side of the Cramton–Gibbons–Klemperer condition (their Theorem 1):

`∑ i, (∫ u in vᵢ*..hi, (1 - F u) * u * g u - ∫ u in lo..vᵢ*, F u * u * g u)`,

with `vᵢ* = P.worstOffValue i` and `g = P.rivalPdf` the density of `G = F ^ (n - 1)`; the
paper's `dG(u)` is written `g u du`.  It is the expected surplus of the generalized VCG
mechanism (`Partnership.vcgSurplus_env`). -/
noncomputable def dissolutionSurplus : ℝ :=
  ∑ i, ((∫ u in P.worstOffValue i..P.dist.hi, (1 - P.dist.cdf u) * u * P.rivalPdf u)
    - ∫ u in P.dist.lo..P.worstOffValue i, P.dist.cdf u * u * P.rivalPdf u)

/-- The Cramton–Gibbons–Klemperer sum in terms of distribution functions only.

Proof sketch. Apply `ValueDistribution.integral_one_sub_cdf_mul_sub_integral_cdf_mul` with
`m = Fintype.card ι - 1` to each term (`worstOffValue_mem`), and `rivalCdf_worstOffValue`.
Here `m + 1 = Fintype.card ι` (`Nat.sub_add_cancel`, `Fintype.card_pos`) and
`(m : ℝ) / (m + 1) = (n - 1) / n` (`Nat.cast_sub`, `Nat.cast_one`).  The last summand does not
depend on `i`: `Finset.sum_sub_distrib`, `Finset.sum_const`, `Finset.card_univ`, `nsmul_eq_mul`
and `field_simp`. -/
theorem dissolutionSurplus_eq [Nontrivial ι] :
    P.dissolutionSurplus =
      ∑ i, (P.dist.hi - P.worstOffValue i * P.share i
          - ∫ u in P.worstOffValue i..P.dist.hi, P.rivalCdf u)
        - ((Fintype.card ι : ℝ) - 1)
          * (P.dist.hi - ∫ u in P.dist.lo..P.dist.hi, P.dist.maxCdf (Fintype.card ι) u) := by
  set m := Fintype.card ι - 1 with hm_def
  have hm : m + 1 = Fintype.card ι := Nat.sub_add_cancel Fintype.card_pos
  have key : ∀ i, ((∫ u in P.worstOffValue i..P.dist.hi, (1 - P.dist.cdf u) * u * P.rivalPdf u)
      - ∫ u in P.dist.lo..P.worstOffValue i, P.dist.cdf u * u * P.rivalPdf u) =
        (P.dist.hi - P.worstOffValue i * P.share i
          - ∫ u in P.worstOffValue i..P.dist.hi, P.rivalCdf u)
        - (m : ℝ) / (m + 1)
          * (P.dist.hi - ∫ u in P.dist.lo..P.dist.hi, P.dist.maxCdf (m + 1) u) := by
    intro i
    rw [← P.rivalCdf_worstOffValue i]
    exact P.dist.integral_one_sub_cdf_mul_sub_integral_cdf_mul m (P.worstOffValue_mem i)
  rw [dissolutionSurplus, Finset.sum_congr rfl fun i _ => key i, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm]
  have hcast : (Fintype.card ι : ℝ) = m + 1 := by rw [← hm]; push_cast; ring
  rw [hcast]
  field_simp
  ring

/-- **The VCG surplus of a partnership is the Cramton–Gibbons–Klemperer sum.**

Proof sketch. Unfold `Environment.vcgSurplus`; rewrite with `minInterimWelfare_env`,
`expectedMaxWelfare_env` and `dissolutionSurplus_eq`.  Both sides are then
`∑ i, (hi - ∫ u in vᵢ*..hi, G u - rᵢ * vᵢ*) - (n - 1) * (hi - ∫ u in lo..hi, F u ^ n)`:
the mean valuation cancels because `∑ i, (1 - P.share i) = n - 1` (`Finset.sum_sub_distrib`,
`Finset.sum_const`, `Finset.card_univ`, `P.sum_share`, `Finset.sum_mul`). -/
theorem vcgSurplus_env [DecidableEq ι] [Nontrivial ι] :
    P.env.vcgSurplus = P.dissolutionSurplus := by
  have hsum : ∑ i, (1 - P.share i) = (Fintype.card ι : ℝ) - 1 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, P.sum_share,
      mul_one]
  have hterms : ∑ i, P.env.minInterimWelfare i =
      ∑ i, (P.dist.hi - P.worstOffValue i * P.share i
          - ∫ u in P.worstOffValue i..P.dist.hi, P.rivalCdf u)
        - (∑ i, (1 - P.share i)) * P.dist.mean := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [P.minInterimWelfare_env i]
    ring
  rw [Environment.vcgSurplus, hterms, hsum, P.expectedMaxWelfare_env, P.dissolutionSurplus_eq]
  ring

end Partnership

end Auctions
