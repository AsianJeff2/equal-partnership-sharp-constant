/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.ValueDistribution

/-!
# Integrals against the law of a valuation

For a `ValueDistribution` `F` (continuous positive density on `[lo, hi]`):

* `ValueDistribution.integral_law`: `∫ u, g u ∂F.law = ∫ u in F.lo..F.hi, g u * F.pdf u`, for
  every `g` (both sides are the junk value `0` together when `g` is not integrable);
* `ValueDistribution.noAtoms_law`: the law has no atoms;
* `ValueDistribution.law_real_Iio`, `ValueDistribution.law_real_Ici`: the probabilities of the
  rays `(-∞, s)` and `[s, ∞)` are `F.cdf s` and `1 - F.cdf s`, at every `s`;
* `ValueDistribution.integral_uniform_law`: for the uniform distribution on `[0, 1]` the
  expectation is the interval integral over `0..1`.
-/

open MeasureTheory Set

namespace Auctions

namespace ValueDistribution

variable (F : ValueDistribution)

/-- The density, as a function into `ℝ≥0∞`, is almost everywhere measurable on the interval.

Proof sketch. `F.continuousOn_pdf.aemeasurable measurableSet_Icc` and
`AEMeasurable.ennreal_ofReal`. -/
theorem aemeasurable_ofReal_pdf :
    AEMeasurable (fun u => ENNReal.ofReal (F.pdf u)) (volume.restrict (Icc F.lo F.hi)) :=
  (F.continuousOn_pdf.aemeasurable measurableSet_Icc).ennreal_ofReal

/-- **Change of variables for the law.**  The expectation of `g` is the integral of `g` times
the density over the interval.  No assumption on `g`.

Proof sketch. Unfold `law`.  `integral_withDensity_eq_integral_toReal_smul₀` with
`aemeasurable_ofReal_pdf` and `ENNReal.ofReal_lt_top` (almost everywhere) gives
`∫ u in Icc F.lo F.hi, (ENNReal.ofReal (F.pdf u)).toReal • g u`.  On the interval
`ENNReal.toReal_ofReal (F.pdf_pos u hu).le` (use `setIntegral_congr_fun measurableSet_Icc`);
then `smul_eq_mul`, `mul_comm`, `integral_Icc_eq_integral_Ioc` and
`intervalIntegral.integral_of_le F.lo_le_hi`. -/
theorem integral_law (g : ℝ → ℝ) : ∫ u, g u ∂F.law = ∫ u in F.lo..F.hi, g u * F.pdf u := by
  rw [law, integral_withDensity_eq_integral_toReal_smul₀ F.aemeasurable_ofReal_pdf
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le F.lo_le_hi, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  simp only [ENNReal.toReal_ofReal (F.pdf_pos u hu).le, smul_eq_mul, mul_comm]

/-- The law gives measure zero to every point. -/
instance nullSingletonClass_law : NullSingletonClass F.law := by
  unfold law
  infer_instance

/-- The law is dominated by a constant multiple of Lebesgue measure. -/
theorem exists_law_le_mul_volume :
    ∃ C : ℝ, 0 < C ∧ ∀ A : Set ℝ, F.law A ≤ ENNReal.ofReal C * volume A := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn F.continuousOn_pdf
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun A => ?_⟩
  rw [law, withDensity_apply']
  calc ∫⁻ u in A, ENNReal.ofReal (F.pdf u) ∂volume.restrict (Icc F.lo F.hi)
      ≤ ∫⁻ _ in A, ENNReal.ofReal (max C 1) ∂volume.restrict (Icc F.lo F.hi) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_of_ae (ae_restrict_mem (μ := volume) measurableSet_Icc)]
          with u hu
        exact ENNReal.ofReal_le_ofReal
          ((le_abs_self _).trans ((hC u hu).trans (le_max_left _ _)))
    _ = ENNReal.ofReal (max C 1) * volume.restrict (Icc F.lo F.hi) A := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (max C 1) * volume A := mul_le_mul_right (Measure.restrict_apply_le _ _) _

/-- The law of a valuation has no atoms.

Here `NoAtoms` is the strong notion: every set of positive measure has a subset of strictly
smaller positive measure.  Proof: the law is at most `C` times Lebesgue measure
(`exists_law_le_mul_volume`).  Cover the line by intervals of length `r / C`, where
`0 < r < F.law s` (`iUnion_Ioc_add_zsmul`); some piece of `s` has positive measure, and its
measure is at most `r`. -/
instance noAtoms_law : NoAtoms F.law := by
  obtain ⟨C, hC, hle⟩ := F.exists_law_le_mul_volume
  refine NoAtoms.mk' fun s _ hs => ?_
  obtain ⟨r, -, hr0, hrs⟩ := ENNReal.lt_iff_exists_real_btwn.mp hs
  have hr : 0 < r := ENNReal.ofReal_pos.mp hr0
  have hδ : 0 < r / C := div_pos hr hC
  have hcover : s = ⋃ n : ℤ, s ∩ Ioc (0 + n • (r / C)) (0 + (n + 1) • (r / C)) := by
    rw [← inter_iUnion, iUnion_Ioc_add_zsmul hδ, inter_univ]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, F.law (s ∩ Ioc (0 + n • (r / C)) (0 + (n + 1) • (r / C))) ≠ 0 := by
    by_contra! h
    have := measure_iUnion_null h
    rw [← hcover] at this
    exact hs.ne' this
  refine ⟨_, inter_subset_left, pos_iff_ne_zero.mpr hn, ?_⟩
  calc F.law (s ∩ Ioc (0 + n • (r / C)) (0 + (n + 1) • (r / C)))
      ≤ F.law (Ioc (0 + n • (r / C)) (0 + (n + 1) • (r / C))) := measure_mono inter_subset_right
    _ ≤ ENNReal.ofReal C * volume (Ioc (0 + n • (r / C)) (0 + (n + 1) • (r / C))) := hle _
    _ = ENNReal.ofReal r := by
        rw [Real.volume_Ioc, ← ENNReal.ofReal_mul hC.le]
        congr 1
        simp only [zero_add, zsmul_eq_mul, Int.cast_add, Int.cast_one]
        field_simp
        ring
    _ < F.law s := hrs

/-- The probability of a valuation strictly below `s` is `F.cdf s`, at every real `s`.

Proof sketch. `Iic s = Iio s ∪ {s}` (`Iio_union_right`), and `F.law {s} = 0`
(`measure_singleton`), so `F.law (Iio s) = F.law (Iic s)` (`Iio_ae_eq_Iic` with `measure_congr`);
unfold `cdf` and `Measure.real`. -/
theorem law_real_Iio (s : ℝ) : F.law.real (Iio s) = F.cdf s := by
  rw [cdf, measureReal_def, measureReal_def, measure_congr Iio_ae_eq_Iic]

/-- The probability of a valuation at least `s` is `1 - F.cdf s`, at every real `s`.

Proof sketch. `Ici s = (Iio s)ᶜ` (`compl_Iio`), `measureReal_compl measurableSet_Iio`,
`probReal_univ` and `law_real_Iio`. -/
theorem law_real_Ici (s : ℝ) : F.law.real (Ici s) = 1 - F.cdf s := by
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ, law_real_Iio]

/-- Valuations below any point above the lowest valuation have positive probability.

Proof sketch. `F.law.real (Iio x) = F.cdf x ≥ F.cdf (min x F.hi) > 0` by `law_real_Iio`,
`monotone_cdf (min_le_left _ _)` and `cdf_pos` (`min x F.hi ∈ Ioc F.lo F.hi` by `lt_min hx
F.lo_lt_hi`); pass from `Measure.real` to the measure with `measureReal_def` and
`ENNReal.toReal_pos_iff`. -/
theorem law_Iio_pos {x : ℝ} (hx : F.lo < x) : 0 < F.law (Iio x) := by
  have hm : min x F.hi ∈ Ioc F.lo F.hi := ⟨lt_min hx F.lo_lt_hi, min_le_right _ _⟩
  have h : 0 < F.law.real (Iio x) :=
    (F.law_real_Iio x).symm ▸ (F.cdf_pos hm).trans_le (F.monotone_cdf (min_le_left _ _))
  rw [measureReal_def, ENNReal.toReal_pos_iff] at h
  exact h.1

/-- Valuations above any point below the highest valuation have positive probability.

Proof sketch. `F.law (Ioi y) = F.law (Ici y)` (`Ioi_ae_eq_Ici` with `measure_congr`, no atoms),
and `F.law.real (Ici y) = 1 - F.cdf y ≥ 1 - F.cdf (max y F.lo) > 0` by `law_real_Ici`,
`monotone_cdf (le_max_left _ _)` and `cdf_lt_one` (`max y F.lo ∈ Ico F.lo F.hi`). -/
theorem law_Ioi_pos {y : ℝ} (hy : y < F.hi) : 0 < F.law (Ioi y) := by
  have hm : max y F.lo ∈ Ico F.lo F.hi := ⟨le_max_right _ _, max_lt hy F.lo_lt_hi⟩
  have h : 0 < F.law.real (Ici y) := by
    rw [F.law_real_Ici y, sub_pos]
    exact (F.monotone_cdf (le_max_left _ _)).trans_lt (F.cdf_lt_one hm)
  rw [measureReal_def, ENNReal.toReal_pos_iff] at h
  rw [measure_congr Ioi_ae_eq_Ici]
  exact h.1

/-- For the uniform distribution on `[0, 1]` the expectation is the integral over `0..1`.

Proof sketch. `integral_law`; the density is `(1 - 0)⁻¹ = 1` (`simp [uniform]`). -/
theorem integral_uniform_law (g : ℝ → ℝ) :
    ∫ u, g u ∂(uniform 0 1 one_pos).law = ∫ u in (0 : ℝ)..1, g u := by
  rw [integral_law]
  simp [uniform]

end ValueDistribution

end Auctions
