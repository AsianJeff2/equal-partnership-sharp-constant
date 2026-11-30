/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.PublicGood.General.HazardLaw

/-!
# Densities that are bounded below

A `LowerBoundedDensity` is a measurable density `f` on an interval `[lo, hi]` that integrates
to one there and is at least some constant `κ > 0` on the interval.  The density need not be
continuous and need not be bounded above.  This is condition (ii) of Theorem 2 of Mailath and
Postlewaite (1990, p. 357) without the continuity that `ValueDistribution` asks for.

The law of the value is the measure with density `f` on `[lo, hi]`.  Its hazard term is
`s ↦ P(v ≥ s) / f s`, which is at most `1 / κ` on the interval, so it is square integrable, and
it turns integrals against the survival function into expectations
(`LowerBoundedDensity.integral_mul_survival`).  So every lower bounded density is a hazard law
(`LowerBoundedDensity.toHazardLaw`), and so is every `ValueDistribution`, with the same law
(`ValueDistribution.toLowerBoundedDensity`, `ValueDistribution.law_toLowerBoundedDensity`) and
the same variance of the virtual value
(`ValueDistribution.variance_virtualValue_toLowerBoundedDensity`).

## Main statements

* `LowerBoundedDensity.integral_law`: an expectation is the integral against the density.
* `LowerBoundedDensity.abs_hazard_le`: the hazard term is at most `1 / κ` on the interval.
* `LowerBoundedDensity.hi_sub_lo_le`: the interval has length at most `1 / κ`.
* `LowerBoundedDensity.variance_virtualValue_le`: the virtual value has variance at most
  `1 / κ ^ 2`.
-/

open MeasureTheory Function Set
open scoped ProbabilityTheory

namespace Auctions

/-- A measurable density on `[lo, hi]` that integrates to one there and is bounded below on the
interval by a positive constant. -/
structure LowerBoundedDensity where
  /-- The lowest value. -/
  lo : ℝ
  /-- The highest value. -/
  hi : ℝ
  /-- The interval of values is nondegenerate. -/
  lo_lt_hi : lo < hi
  /-- The density. -/
  pdf : ℝ → ℝ
  /-- The density is measurable. -/
  measurable_pdf : Measurable pdf
  /-- The density is bounded below on the interval by a positive constant. -/
  exists_pos_le_pdf : ∃ κ, 0 < κ ∧ ∀ u ∈ Icc lo hi, κ ≤ pdf u
  /-- The density integrates to one. -/
  integral_pdf : ∫ u in lo..hi, pdf u = 1

namespace LowerBoundedDensity

variable (F : LowerBoundedDensity)

/-- The law of the value: the measure with density `pdf` on `[lo, hi]`. -/
noncomputable def law : Measure ℝ :=
  (volume.restrict (Icc F.lo F.hi)).withDensity fun u => ENNReal.ofReal (F.pdf u)

/-- The lowest value is at most the highest value. -/
theorem lo_le_hi : F.lo ≤ F.hi :=
  F.lo_lt_hi.le

/-- The density is positive on the interval. -/
theorem pdf_pos {u : ℝ} (hu : u ∈ Icc F.lo F.hi) : 0 < F.pdf u := by
  obtain ⟨κ, hκ, h⟩ := F.exists_pos_le_pdf
  exact hκ.trans_le (h u hu)

/-- The density is integrable on the interval: its integral is not zero. -/
theorem integrableOn_pdf : IntegrableOn F.pdf (Icc F.lo F.hi) := by
  have h : IntervalIntegrable F.pdf volume F.lo F.hi :=
    intervalIntegral.intervalIntegrable_of_integral_ne_zero (by rw [F.integral_pdf]; exact one_ne_zero)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le F.lo_le_hi).1 h

/-- The lower integral of the density over the interval is one.

Proof sketch. `ofReal_integral_eq_lintegral_ofReal` (the density is nonnegative on the
interval), then `integral_Icc_eq_integral_Ioc`, `intervalIntegral.integral_of_le` and
`integral_pdf`. -/
theorem lintegral_Icc_pdf : ∫⁻ u in Icc F.lo F.hi, ENNReal.ofReal (F.pdf u) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal F.integrableOn_pdf
    ((ae_restrict_mem measurableSet_Icc).mono fun u hu => (F.pdf_pos hu).le),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le F.lo_le_hi, F.integral_pdf,
    ENNReal.ofReal_one]

/-- The law is a probability measure: the density integrates to one on the interval. -/
instance isProbabilityMeasure_law : IsProbabilityMeasure F.law := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, F.lintegral_Icc_pdf]

/-- The law is concentrated on the interval. -/
theorem law_Icc : F.law (Icc F.lo F.hi) = 1 := by
  rw [law, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_self, F.lintegral_Icc_pdf]

/-- Almost every value lies in the interval. -/
theorem ae_mem_Icc : ∀ᵐ u ∂F.law, u ∈ Icc F.lo F.hi :=
  (mem_ae_iff_prob_eq_one measurableSet_Icc).2 F.law_Icc

/-- **Change of variables for the law.**  The expectation of `g` is the integral of `g` times
the density over the interval.  No assumption on `g`. -/
theorem integral_law (g : ℝ → ℝ) : ∫ u, g u ∂F.law = ∫ u in F.lo..F.hi, g u * F.pdf u := by
  rw [law, integral_withDensity_eq_integral_toReal_smul F.measurable_pdf.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le F.lo_le_hi, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  simp only [ENNReal.toReal_ofReal (F.pdf_pos hu).le, smul_eq_mul, mul_comm]

/-- The hazard term `P(v ≥ s) / f s`. -/
noncomputable def hazard (s : ℝ) : ℝ :=
  F.law.real (Ici s) / F.pdf s

/-- The hazard term is measurable: the survival function is antitone and the density is
measurable. -/
theorem measurable_hazard : Measurable F.hazard := by
  have hS : Antitone fun s => F.law.real (Ici s) := fun _ _ h =>
    measureReal_mono (Ici_subset_Ici.2 h)
  exact hS.measurable.div F.measurable_pdf

/-- **The hazard term is at most `1 / κ`** on the interval, when the density is at least
`κ > 0` there. -/
theorem abs_hazard_le {κ : ℝ} (hκ : 0 < κ) (h : ∀ u ∈ Icc F.lo F.hi, κ ≤ F.pdf u) {s : ℝ}
    (hs : s ∈ Icc F.lo F.hi) : |F.hazard s| ≤ 1 / κ := by
  have hp := F.pdf_pos hs
  have h0 : 0 ≤ F.law.real (Ici s) := measureReal_nonneg
  have h1 : F.law.real (Ici s) ≤ 1 := measureReal_le_one
  rw [hazard, abs_of_nonneg (div_nonneg h0 hp.le), div_le_div_iff₀ hp hκ]
  nlinarith [h s hs]

/-- The hazard term is nonnegative. -/
theorem hazard_nonneg {s : ℝ} (hs : s ∈ Icc F.lo F.hi) : 0 ≤ F.hazard s :=
  div_nonneg measureReal_nonneg (F.pdf_pos hs).le

/-- The hazard term is square integrable: it is bounded almost surely by `1 / κ`. -/
theorem memLp_hazard : MemLp F.hazard 2 F.law := by
  obtain ⟨κ, hκ, h⟩ := F.exists_pos_le_pdf
  refine MemLp.of_bound F.measurable_hazard.aestronglyMeasurable (1 / κ) ?_
  filter_upwards [F.ae_mem_Icc] with s hs
  rw [Real.norm_eq_abs]
  exact F.abs_hazard_le hκ h hs

/-- **An integral against the survival function is an expectation against the hazard term.**
No assumption on `g`.

Proof sketch. `integral_law`, then on the interval `hazard s * pdf s = P(v ≥ s)`
(`div_mul_cancel₀`, the density being positive there). -/
theorem integral_mul_survival (g : ℝ → ℝ) :
    ∫ s in F.lo..F.hi, g s * F.law.real (Ici s) = ∫ s, g s * F.hazard s ∂F.law := by
  rw [integral_law]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le F.lo_le_hi] at hs
  simp only [hazard, mul_assoc, div_mul_cancel₀ _ (F.pdf_pos hs).ne']

/-- A lower bounded density is a hazard law, with hazard term `P(v ≥ s) / f s`. -/
noncomputable def toHazardLaw : HazardLaw where
  lo := F.lo
  hi := F.hi
  law := F.law
  isProbabilityMeasure_law := F.isProbabilityMeasure_law
  law_Icc := F.law_Icc
  hazard := F.hazard
  measurable_hazard := F.measurable_hazard
  memLp_hazard := F.memLp_hazard
  integral_mul_survival g _ _ := F.integral_mul_survival g

/-- The lowest value of the hazard law is `F.lo`. -/
@[simp] theorem toHazardLaw_lo : F.toHazardLaw.lo = F.lo := rfl
/-- The highest value of the hazard law is `F.hi`. -/
@[simp] theorem toHazardLaw_hi : F.toHazardLaw.hi = F.hi := rfl
/-- The hazard law has the law of `F`. -/
@[simp] theorem toHazardLaw_law : F.toHazardLaw.law = F.law := rfl
/-- The hazard term of the hazard law is `F.hazard`. -/
@[simp] theorem toHazardLaw_hazard : F.toHazardLaw.hazard = F.hazard := rfl

/-- If the density is at least `κ > 0` on the interval, the interval has length at most
`1 / κ`.

Proof sketch. `κ * (hi - lo)` is the integral of the constant `κ`, at most the integral of the
density (`intervalIntegral.integral_mono_on`), which is one. -/
theorem hi_sub_lo_le {κ : ℝ} (hκ : 0 < κ) (h : ∀ u ∈ Icc F.lo F.hi, κ ≤ F.pdf u) :
    F.hi - F.lo ≤ 1 / κ := by
  have h1 : ∫ _x in F.lo..F.hi, κ = κ * (F.hi - F.lo) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have h2 : ∫ _x in F.lo..F.hi, κ ≤ ∫ u in F.lo..F.hi, F.pdf u :=
    intervalIntegral.integral_mono_on F.lo_le_hi intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Icc_of_le F.lo_le_hi).2 F.integrableOn_pdf) h
  rw [h1, F.integral_pdf] at h2
  rw [le_div_iff₀ hκ]
  linarith

/-- On the interval the virtual value stays within `1 / κ` of the lowest value, when the
density is at least `κ > 0` there: `v - lo` and the hazard term both lie in `[0, 1 / κ]`. -/
theorem abs_virtualValue_sub_lo_le {κ : ℝ} (hκ : 0 < κ) (h : ∀ u ∈ Icc F.lo F.hi, κ ≤ F.pdf u)
    {v : ℝ} (hv : v ∈ Icc F.lo F.hi) : |F.toHazardLaw.virtualValue v - F.lo| ≤ 1 / κ := by
  have h1 := F.hi_sub_lo_le hκ h
  have h2 := F.abs_hazard_le hκ h hv
  have h3 := F.hazard_nonneg hv
  rw [abs_of_nonneg h3] at h2
  rw [HazardLaw.virtualValue_def, toHazardLaw_hazard, abs_le]
  constructor <;> linarith [hv.1, hv.2]

/-- **The variance of the virtual value is at most `1 / κ ^ 2`**, when the density is at least
`κ > 0` on the interval.

Proof sketch. `HazardLaw.variance_virtualValue` writes the variance as `E[(ψ - lo) ^ 2]`;
bound the integrand almost everywhere by `(1 / κ) ^ 2` (`abs_virtualValue_sub_lo_le`, `sq_abs`,
`pow_le_pow_left₀`) and integrate (`integral_mono_ae`, `integral_const`). -/
theorem variance_virtualValue_le {κ : ℝ} (hκ : 0 < κ) (h : ∀ u ∈ Icc F.lo F.hi, κ ≤ F.pdf u) :
    Var[F.toHazardLaw.virtualValue; F.law] ≤ 1 / κ ^ 2 := by
  have hv := F.toHazardLaw.variance_virtualValue
  simp only [toHazardLaw_law, toHazardLaw_lo] at hv
  rw [hv]
  have hb : ∀ᵐ v ∂F.law, (F.toHazardLaw.virtualValue v - F.lo) ^ 2 ≤ (1 / κ) ^ 2 := by
    filter_upwards [F.ae_mem_Icc] with v hv'
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (F.abs_virtualValue_sub_lo_le hκ h hv') 2
  calc ∫ v, (F.toHazardLaw.virtualValue v - F.lo) ^ 2 ∂F.law
      ≤ ∫ _v, (1 / κ) ^ 2 ∂F.law :=
        integral_mono_ae F.toHazardLaw.memLp_virtualValue_sub_lo.integrable_sq
          (integrable_const _) hb
    _ = 1 / κ ^ 2 := by rw [integral_const, probReal_univ, one_smul, div_pow, one_pow]

end LowerBoundedDensity

namespace ValueDistribution

variable (F : ValueDistribution)

/-- The density of `F`, set to `1` outside the interval so that it is measurable. -/
noncomputable def extendedPdf : ℝ → ℝ :=
  (Icc F.lo F.hi).piecewise F.pdf fun _ => 1

/-- On the interval the extended density is the density of `F`. -/
theorem extendedPdf_of_mem {u : ℝ} (hu : u ∈ Icc F.lo F.hi) : F.extendedPdf u = F.pdf u :=
  piecewise_eq_of_mem _ _ _ hu

/-- A value distribution has a density that is bounded below by a positive constant: the
minimum of the continuous density on the compact interval. -/
noncomputable def toLowerBoundedDensity : LowerBoundedDensity where
  lo := F.lo
  hi := F.hi
  lo_lt_hi := F.lo_lt_hi
  pdf := F.extendedPdf
  measurable_pdf := F.continuousOn_pdf.measurable_piecewise continuousOn_const measurableSet_Icc
  exists_pos_le_pdf := by
    obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 F.lo_le_hi)
      F.continuousOn_pdf
    exact ⟨F.pdf x, F.pdf_pos x hx, fun u hu => by
      rw [F.extendedPdf_of_mem hu]; exact hmin hu⟩
  integral_pdf := by
    rw [← F.integral_pdf]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le F.lo_le_hi] at hu
    exact F.extendedPdf_of_mem hu

/-- The lowest value of the lower bounded density of `F` is `F.lo`. -/
@[simp] theorem toLowerBoundedDensity_lo : F.toLowerBoundedDensity.lo = F.lo := rfl
/-- The highest value of the lower bounded density of `F` is `F.hi`. -/
@[simp] theorem toLowerBoundedDensity_hi : F.toLowerBoundedDensity.hi = F.hi := rfl

/-- The lower bounded density of `F` has the law of `F`. -/
theorem law_toLowerBoundedDensity : F.toLowerBoundedDensity.law = F.law := by
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  change ENNReal.ofReal (F.extendedPdf u) = ENNReal.ofReal (F.pdf u)
  rw [F.extendedPdf_of_mem hu]

/-- The virtual value of the lower bounded density of `F` agrees with `F.virtualValue 1`
almost surely. -/
theorem virtualValue_toLowerBoundedDensity_ae_eq :
    F.toLowerBoundedDensity.toHazardLaw.virtualValue =ᵐ[F.law] F.virtualValue 1 := by
  filter_upwards [F.ae_mem_Icc] with v hv
  rw [HazardLaw.virtualValue_def, ValueDistribution.virtualValue_def,
    LowerBoundedDensity.toHazardLaw_hazard, LowerBoundedDensity.hazard,
    law_toLowerBoundedDensity, F.law_real_Ici, F.upperHazard_of_mem hv, one_mul]
  change v - (1 - F.cdf v) / F.extendedPdf v = _
  rw [F.extendedPdf_of_mem hv]

/-- The virtual value of the lower bounded density of `F` has the variance of
`F.virtualValue 1`. -/
theorem variance_virtualValue_toLowerBoundedDensity :
    Var[F.toLowerBoundedDensity.toHazardLaw.virtualValue; F.toLowerBoundedDensity.law] =
      Var[F.virtualValue 1; F.law] := by
  rw [law_toLowerBoundedDensity]
  exact ProbabilityTheory.variance_congr F.virtualValue_toLowerBoundedDensity_ae_eq

end ValueDistribution

end Auctions
