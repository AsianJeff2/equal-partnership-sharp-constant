/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.LayerCake

/-!
# Value distributions with a continuous positive density on an interval

A `Auctions.ValueDistribution` is the standing assumption on the distribution of a valuation in
much of auction theory: an interval `[lo, hi]` with `lo < hi` and a density `pdf` that is
continuous and positive on the interval and integrates to one.

## Main definitions

* `ValueDistribution.law`: the probability measure on `ℝ` with density `pdf` on `[lo, hi]`.
* `ValueDistribution.cdf`: its distribution function `u ↦ law (Set.Iic u)`.
* `ValueDistribution.mean`: its expectation.
* `ValueDistribution.uniform`: the uniform distribution on `[a, b]`.

## Main statements

* `ValueDistribution.cdf_eq_integral`: on the interval, `cdf u = ∫ x in lo..u, pdf x`.
* `ValueDistribution.strictMonoOn_cdf`, `ValueDistribution.continuousOn_cdf`,
  `ValueDistribution.hasDerivAt_cdf`: the distribution function is strictly increasing and
  continuous on the interval, with derivative `pdf` in its interior.
* `ValueDistribution.exists_cdf_eq`: every level in `[0, 1]` is attained on the interval.
* `ValueDistribution.mean_eq_sub_integral_cdf`: `mean = hi - ∫ u in lo..hi, cdf u`.
-/

open MeasureTheory Set

namespace Auctions

/-- A distribution of valuations on an interval `[lo, hi]`, `lo < hi`, given by a density that
is continuous and positive on the interval.  The values of `pdf` outside the interval are
irrelevant. -/
structure ValueDistribution where
  /-- The lowest valuation. -/
  lo : ℝ
  /-- The highest valuation. -/
  hi : ℝ
  /-- The interval of valuations is nondegenerate. -/
  lo_lt_hi : lo < hi
  /-- The density. -/
  pdf : ℝ → ℝ
  /-- The density is continuous on the interval. -/
  continuousOn_pdf : ContinuousOn pdf (Icc lo hi)
  /-- The density is positive on the interval. -/
  pdf_pos : ∀ u ∈ Icc lo hi, 0 < pdf u
  /-- The density integrates to one. -/
  integral_pdf : ∫ u in lo..hi, pdf u = 1

namespace ValueDistribution

variable (F : ValueDistribution)

/-- The law of the valuation: the measure with density `pdf` on `[lo, hi]`. -/
noncomputable def law : Measure ℝ :=
  (volume.restrict (Icc F.lo F.hi)).withDensity fun u => ENNReal.ofReal (F.pdf u)

/-- The distribution function of the valuation. -/
noncomputable def cdf (u : ℝ) : ℝ :=
  F.law.real (Iic u)

/-- The expected valuation. -/
noncomputable def mean : ℝ :=
  ∫ u, u ∂F.law

theorem lo_le_hi : F.lo ≤ F.hi :=
  F.lo_lt_hi.le

theorem lo_mem_Icc : F.lo ∈ Icc F.lo F.hi :=
  left_mem_Icc.mpr F.lo_le_hi

theorem hi_mem_Icc : F.hi ∈ Icc F.lo F.hi :=
  right_mem_Icc.mpr F.lo_le_hi

/-- The density is interval integrable on every subinterval of `[lo, hi]`. -/
theorem intervalIntegrable_pdf {s t : ℝ} (hs : s ∈ Icc F.lo F.hi) (ht : t ∈ Icc F.lo F.hi) :
    IntervalIntegrable F.pdf volume s t :=
  (F.continuousOn_pdf.mono (uIcc_subset_Icc hs ht)).intervalIntegrable

/-- The lower integral of the density over an initial segment `[lo, u]` of the interval. -/
private theorem lintegral_Icc_pdf {u : ℝ} (hu : u ∈ Icc F.lo F.hi) :
    ∫⁻ x in Icc F.lo u, ENNReal.ofReal (F.pdf x) = ENNReal.ofReal (∫ x in F.lo..u, F.pdf x) := by
  have hsub : Icc F.lo u ⊆ Icc F.lo F.hi := Icc_subset_Icc_right hu.2
  rw [← ofReal_integral_eq_lintegral_ofReal ((F.continuousOn_pdf.mono hsub).integrableOn_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => (F.pdf_pos x (hsub hx)).le),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hu.1]

/-- The law has total mass one.

Proof sketch. `MeasureTheory.withDensity_apply _ MeasurableSet.univ` and
`MeasureTheory.Measure.restrict_univ` reduce the claim to
`∫⁻ u in Icc F.lo F.hi, ENNReal.ofReal (F.pdf u) = 1`.  The density is integrable on the
interval (`ContinuousOn.integrableOn_Icc`) and nonnegative there (`F.pdf_pos`, with
`MeasureTheory.ae_restrict_mem measurableSet_Icc`), so
`MeasureTheory.ofReal_integral_eq_lintegral_ofReal` rewrites the left side as `ENNReal.ofReal`
of `∫ u in Icc F.lo F.hi, F.pdf u`, which is `1` by `MeasureTheory.integral_Icc_eq_integral_Ioc`,
`intervalIntegral.integral_of_le` and `F.integral_pdf`. -/
instance isProbabilityMeasure_law : IsProbabilityMeasure F.law := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    F.lintegral_Icc_pdf F.hi_mem_Icc, F.integral_pdf, ENNReal.ofReal_one]

/-- The law is concentrated on the interval.

Proof sketch. `MeasureTheory.withDensity_apply _ measurableSet_Icc` and
`MeasureTheory.Measure.restrict_restrict` (the interval intersected with itself) give the same
lower integral as for the total mass, so `F.law (Icc F.lo F.hi) = F.law univ = 1`
(`MeasureTheory.measure_univ`). -/
theorem law_Icc : F.law (Icc F.lo F.hi) = 1 := by
  rw [law, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_self, F.lintegral_Icc_pdf F.hi_mem_Icc, F.integral_pdf, ENNReal.ofReal_one]

/-- Almost every valuation lies in the interval. -/
theorem ae_mem_Icc : ∀ᵐ u ∂F.law, u ∈ Icc F.lo F.hi :=
  (mem_ae_iff_prob_eq_one measurableSet_Icc).mpr F.law_Icc

/-- The distribution function agrees with mathlib's `ProbabilityTheory.cdf` of the law. -/
theorem cdf_eq_cdf (u : ℝ) : F.cdf u = ProbabilityTheory.cdf F.law u :=
  (ProbabilityTheory.cdf_eq_real F.law u).symm

/-- On the interval, the distribution function is the integral of the density.

Proof sketch. Unfold `cdf` and `law`.  By `MeasureTheory.withDensity_apply _ measurableSet_Iic`
and `MeasureTheory.Measure.restrict_restrict`, `F.law (Iic u)` is the lower integral of
`ENNReal.ofReal ∘ F.pdf` over `Iic u ∩ Icc F.lo F.hi = Icc F.lo u` (`hu`).  As in
`isProbabilityMeasure_law`, `MeasureTheory.ofReal_integral_eq_lintegral_ofReal` turns it into
`ENNReal.ofReal (∫ x in Icc F.lo u, F.pdf x)`; the integral is nonnegative
(`MeasureTheory.setIntegral_nonneg`), so `ENNReal.toReal_ofReal` applies, and
`MeasureTheory.integral_Icc_eq_integral_Ioc` with `intervalIntegral.integral_of_le` finishes. -/
theorem cdf_eq_integral {u : ℝ} (hu : u ∈ Icc F.lo F.hi) :
    F.cdf u = ∫ x in F.lo..u, F.pdf x := by
  have hset : Iic u ∩ Icc F.lo F.hi = Icc F.lo u := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hxu, hlo, -⟩
      exact ⟨hlo, hxu⟩
    · rintro ⟨hlo, hxu⟩
      exact ⟨hxu, hlo, hxu.trans hu.2⟩
  have hnn : 0 ≤ ∫ x in F.lo..u, F.pdf x :=
    intervalIntegral.integral_nonneg hu.1 fun x hx =>
      (F.pdf_pos x ⟨hx.1, hx.2.trans hu.2⟩).le
  rw [cdf, measureReal_def, law, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hset, F.lintegral_Icc_pdf hu,
    ENNReal.toReal_ofReal hnn]

@[simp]
theorem cdf_lo : F.cdf F.lo = 0 := by
  rw [F.cdf_eq_integral F.lo_mem_Icc, intervalIntegral.integral_same]

@[simp]
theorem cdf_hi : F.cdf F.hi = 1 := by
  rw [F.cdf_eq_integral F.hi_mem_Icc, F.integral_pdf]

theorem cdf_nonneg (u : ℝ) : 0 ≤ F.cdf u :=
  measureReal_nonneg

theorem cdf_le_one (u : ℝ) : F.cdf u ≤ 1 :=
  measureReal_le_one

theorem monotone_cdf : Monotone F.cdf := fun _ _ h =>
  measureReal_mono (Iic_subset_Iic.mpr h)

/-- The increment of the distribution function over a subinterval is the integral of the
density. -/
theorem cdf_sub_cdf {s t : ℝ} (hs : s ∈ Icc F.lo F.hi) (ht : t ∈ Icc F.lo F.hi) :
    F.cdf t - F.cdf s = ∫ x in s..t, F.pdf x := by
  rw [F.cdf_eq_integral hs, F.cdf_eq_integral ht]
  exact intervalIntegral.integral_interval_sub_left
    (F.intervalIntegrable_pdf F.lo_mem_Icc ht) (F.intervalIntegrable_pdf F.lo_mem_Icc hs)

/-- The distribution function is strictly increasing on the interval.

Proof sketch. For `s < t` in the interval, `cdf_sub_cdf` gives
`F.cdf t - F.cdf s = ∫ x in s..t, F.pdf x`, which is positive by
`intervalIntegral.intervalIntegral_pos_of_pos_on` (`intervalIntegrable_pdf`, and `F.pdf_pos` on
`Ioo s t ⊆ Icc F.lo F.hi`). -/
theorem strictMonoOn_cdf : StrictMonoOn F.cdf (Icc F.lo F.hi) := by
  intro s hs t ht hst
  rw [← sub_pos, F.cdf_sub_cdf hs ht]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (F.intervalIntegrable_pdf hs ht)
    (fun x hx => F.pdf_pos x ⟨hs.1.trans hx.1.le, hx.2.le.trans ht.2⟩) hst

/-- The distribution function is continuous on the interval.

Proof sketch. On the interval it equals `u ↦ ∫ x in F.lo..u, F.pdf x` (`cdf_eq_integral`,
`ContinuousOn.congr`), which is continuous on `Icc F.lo F.hi` by
`intervalIntegral.continuousOn_primitive_interval` (the density is integrable on the interval:
`ContinuousOn.integrableOn_Icc`, `Set.uIcc_of_le`). -/
theorem continuousOn_cdf : ContinuousOn F.cdf (Icc F.lo F.hi) := by
  have h : ContinuousOn (fun u => ∫ x in F.lo..u, F.pdf x) (Icc F.lo F.hi) := by
    have h' : ContinuousOn (fun u => ∫ x in F.lo..u, F.pdf x) (uIcc F.lo F.hi) :=
      intervalIntegral.continuousOn_primitive_interval' (F.intervalIntegrable_pdf F.lo_mem_Icc
        F.hi_mem_Icc) left_mem_uIcc
    rwa [uIcc_of_le F.lo_le_hi] at h'
  exact h.congr fun u hu => F.cdf_eq_integral hu

/-- In the interior of the interval the distribution function has derivative `pdf`.

Proof sketch. On the neighbourhood `Ioo F.lo F.hi` of `u` the function `F.cdf` equals
`x ↦ ∫ y in F.lo..x, F.pdf y` (`cdf_eq_integral`, `Ioo_mem_nhds`,
`HasDerivAt.congr_of_eventuallyEq`).  Apply `intervalIntegral.integral_hasDerivAt_right` with
`intervalIntegrable_pdf`, `ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo` (for
`F.continuousOn_pdf.mono Ioo_subset_Icc_self`) and continuity of the density at `u`
(`ContinuousOn.continuousAt` with `Icc_mem_nhds`). -/
theorem hasDerivAt_cdf {u : ℝ} (hu : u ∈ Ioo F.lo F.hi) : HasDerivAt F.cdf (F.pdf u) u := by
  have heq : (fun x => ∫ y in F.lo..x, F.pdf y) =ᶠ[nhds u] F.cdf :=
    Filter.eventually_of_mem (Ioo_mem_nhds hu.1 hu.2) fun x hx =>
      (F.cdf_eq_integral (Ioo_subset_Icc_self hx)).symm
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq.symm
  exact intervalIntegral.integral_hasDerivAt_right
    (F.intervalIntegrable_pdf F.lo_mem_Icc (Ioo_subset_Icc_self hu))
    ((F.continuousOn_pdf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo u hu)
    (F.continuousOn_pdf.continuousAt (Icc_mem_nhds hu.1 hu.2))

/-- Every probability level is attained by the distribution function on the interval. -/
theorem exists_cdf_eq {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : ∃ u ∈ Icc F.lo F.hi, F.cdf u = p := by
  have h := intermediate_value_Icc F.lo_le_hi F.continuousOn_cdf
  rw [F.cdf_lo, F.cdf_hi] at h
  exact h hp

theorem cdf_pos {u : ℝ} (hu : u ∈ Ioc F.lo F.hi) : 0 < F.cdf u := by
  rw [← F.cdf_lo]
  exact F.strictMonoOn_cdf F.lo_mem_Icc (Ioc_subset_Icc_self hu) hu.1

theorem cdf_lt_one {u : ℝ} (hu : u ∈ Ico F.lo F.hi) : F.cdf u < 1 := by
  rw [← F.cdf_hi]
  exact F.strictMonoOn_cdf (Ico_subset_Icc_self hu) F.hi_mem_Icc hu.2

/-- The expected valuation is the top of the interval minus the integral of the distribution
function. -/
theorem mean_eq_sub_integral_cdf : F.mean = F.hi - ∫ u in F.lo..F.hi, F.cdf u :=
  integral_eq_sub_intervalIntegral_measureReal F.law measurable_id
    (F.ae_mem_Icc.mono fun _ h => h.1) (F.ae_mem_Icc.mono fun _ h => h.2)

/-- The uniform distribution on `[a, b]`. -/
noncomputable def uniform (a b : ℝ) (hab : a < b) : ValueDistribution where
  lo := a
  hi := b
  lo_lt_hi := hab
  pdf _ := (b - a)⁻¹
  continuousOn_pdf := continuousOn_const
  pdf_pos _ _ := inv_pos.mpr (sub_pos.mpr hab)
  integral_pdf := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_inv_cancel₀ (sub_pos.mpr hab).ne']

/-- The distribution function of the uniform distribution on `[a, b]`. -/
theorem cdf_uniform {a b : ℝ} (hab : a < b) {u : ℝ} (hu : u ∈ Icc a b) :
    (uniform a b hab).cdf u = (u - a) / (b - a) := by
  rw [cdf_eq_integral _ hu]
  simp [uniform, div_eq_mul_inv]

example : (uniform 0 1 one_pos).pdf (1 / 2) = 1 := by
  simp [uniform]

example : (uniform 0 1 one_pos).cdf (1 / 2) = 1 / 2 := by
  rw [cdf_uniform one_pos ⟨by norm_num, by norm_num⟩]
  norm_num

end ValueDistribution

end Auctions
