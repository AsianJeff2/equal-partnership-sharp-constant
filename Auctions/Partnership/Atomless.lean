/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.General
import Auctions.Partnership.Main

/-!
# Partnerships with an atomless value law, and the link with the density case

When the law of the valuations has no atoms, its distribution function `F` is continuous, so
for each partner the equation `F v ^ (n - 1) = rᵢ` has a solution in the interval: the quantile
`LawPartnership.worstOffValue` (`LawPartnership.rivalCdf_worstOffValue`).  The
characterization of `Auctions.Partnership.General` then reads as in Cramton, Gibbons and
Klemperer, with their `vᵢ*` any solution of that equation and without a density
(`LawPartnership.exists_mechanism_iff_of_rivalCdf_eq`).

A partnership with a density (`Partnership`) is an instance: the environment is the same, and
the sum in distribution functions is `Partnership.dissolutionSurplus`
(`Partnership.cdfSurplus_toLawPartnership`), so that `Partnership.isDissolvable_iff` is a
special case of `LawPartnership.exists_mechanism_iff`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawPartnership

variable {ι : Type*} [Fintype ι] (P : LawPartnership ι)

/-- Without atoms, the quantile `worstOffValue i` solves `G v = rᵢ`.

Proof sketch. `G = rivalCdf` is continuous (`ValueLaw.continuous_cdf`, `Continuous.pow`) and
monotone.  Let `v = worstOffValue i`, with `P.isWorstOff_worstOffValue i`.
`rᵢ ≤ G v`: if `v < hi`, let `u ↓ v` in `(v, hi]` and use the third component with
`ge_of_tendsto` (continuity within `Ioi v`); if `v = hi`, `G hi = 1`
(`rivalCdf_of_hi_le`, `share_le_one`).
`G v ≤ rᵢ`: if `lo < v`, let `u ↑ v` in `[lo, v)` and use the second component with
`le_of_tendsto`; if `v = lo`, `G lo = 0` (`ValueLaw.cdf_lo`, `zero_pow` with
`Fintype.card ι - 1 ≠ 0` from `Fintype.one_lt_card`) and `P.share_nonneg i`. -/
theorem rivalCdf_worstOffValue [NoAtoms P.law.law] [Nontrivial ι] (i : ι) :
    P.rivalCdf (P.worstOffValue i) = P.share i := by
  have hc : Continuous P.rivalCdf := P.law.continuous_cdf.pow _
  obtain ⟨hmem, hlt, hgt⟩ := P.isWorstOff_worstOffValue i
  set v := P.worstOffValue i
  apply le_antisymm
  · rcases hmem.1.eq_or_lt with h | h
    · have hn : Fintype.card ι - 1 ≠ 0 := by
        have := Fintype.one_lt_card (α := ι)
        omega
      rw [← h, rivalCdf, P.law.cdf_lo, zero_pow hn]
      exact P.share_nonneg i
    · refine le_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio v))) ?_
      filter_upwards [Ioo_mem_nhdsLT h] with u hu
      exact hlt u ⟨hu.1.le, hu.2.le.trans hmem.2⟩ hu.2
  · rcases hmem.2.eq_or_lt with h | h
    · rw [h, P.rivalCdf_of_hi_le le_rfl]
      exact P.share_le_one i
    · refine ge_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi v))) ?_
      filter_upwards [Ioo_mem_nhdsGT h] with u hu
      exact hgt u ⟨hmem.1.trans hu.1.le, hu.2.le⟩ hu.1

/-- Without atoms, every partner has a valuation in the interval that solves `G v = rᵢ`. -/
theorem exists_rivalCdf_eq [NoAtoms P.law.law] [Nontrivial ι] (i : ι) :
    ∃ v ∈ Icc P.law.lo P.law.hi, P.rivalCdf v = P.share i :=
  ⟨P.worstOffValue i, P.worstOffValue_mem i, P.rivalCdf_worstOffValue i⟩

/-- **Headline** (Cramton–Gibbons–Klemperer, Theorem 1, without a density).  Let `vᵢ` solve
`G vᵢ = rᵢ` for each partner, where `G = F ^ (n - 1)`; such valuations exist when the law has no
atoms (`exists_rivalCdf_eq`).  The partnership has an efficient, Bayesian incentive
compatible, interim individually rational and ex post budget balanced mechanism if and only if
`0 ≤ ∑ i, (hi - vᵢ * rᵢ - ∫ u in vᵢ..hi, G u) - (n - 1) * (hi - ∫ u in lo..hi, F u ^ n)`. -/
theorem exists_mechanism_iff_of_rivalCdf_eq [DecidableEq ι] [Nonempty ι] {v : ι → ℝ}
    (hv : ∀ i, v i ∈ Icc P.law.lo P.law.hi ∧ P.rivalCdf (v i) = P.share i) :
    (∃ M : Mechanism P.env, M.IsEfficient ∧ M.IsBIC ∧ M.IsIR ∧ M.IsBudgetBalanced) ↔
      0 ≤ P.cdfSurplusAt v :=
  P.exists_mechanism_iff_of_isWorstOff fun i => P.isWorstOff_of_rivalCdf_eq (hv i).1 (hv i).2

end LawPartnership

namespace Partnership

variable {ι : Type*} [Fintype ι] (P : Partnership ι)

/-- A partnership with a density, as a partnership with a value law. -/
noncomputable def toLawPartnership : LawPartnership ι where
  share := P.share
  share_nonneg := P.share_nonneg
  sum_share := P.sum_share
  law := P.dist.toValueLaw

/-- The two environments are the same. -/
theorem toLawPartnership_env : P.toLawPartnership.env = P.env :=
  rfl

@[simp]
theorem toLawPartnership_rivalCdf (u : ℝ) : P.toLawPartnership.rivalCdf u = P.rivalCdf u :=
  rfl

/-- With a density, the sum in distribution functions at the worst-off valuations is the
Cramton–Gibbons–Klemperer sum. -/
theorem cdfSurplusAt_toLawPartnership [Nontrivial ι] :
    P.toLawPartnership.cdfSurplusAt P.worstOffValue = P.dissolutionSurplus := by
  rw [P.dissolutionSurplus_eq]
  rfl

/-- With a density, the sum in distribution functions at the quantiles is the
Cramton–Gibbons–Klemperer sum, so `Partnership.isDissolvable_iff` is the case with a density
of `LawPartnership.exists_mechanism_iff`. -/
theorem cdfSurplus_toLawPartnership [DecidableEq ι] [Nontrivial ι] :
    P.toLawPartnership.cdfSurplus = P.dissolutionSurplus := by
  rw [← P.cdfSurplusAt_toLawPartnership]
  exact (P.toLawPartnership.cdfSurplusAt_eq_cdfSurplus fun i =>
    P.toLawPartnership.isWorstOff_of_rivalCdf_eq (P.worstOffValue_mem i)
      (P.rivalCdf_worstOffValue i)).symm

end Partnership

end Auctions
