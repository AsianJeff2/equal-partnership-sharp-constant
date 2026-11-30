/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.PublicGood.General.LowerBoundedDensity

/-!
# Laws that dominate a multiple of Lebesgue measure

A `LowerBoundedLaw` is a probability law on an interval `[lo, hi]` that gives every set at
least `κ` times its Lebesgue measure inside the interval, for some `κ > 0`.  The law need not
have a density: it may have atoms, for instance a positive mass at the lowest value, or a
singular part.  Every lower bounded density has a lower bounded law
(`LowerBoundedDensity.toLowerBoundedLaw`).

The survival function `S s = P(v ≥ s)` defines the finite measure
`ν = S(s) ds` on `[lo, hi]` (`LowerBoundedLaw.survivalMeasure`).  It is at most Lebesgue measure
on the interval, hence at most `1 / κ` times the law, so it has a Radon-Nikodym derivative
`h = dν / dlaw` with respect to the law, at most `1 / κ` almost surely
(`LowerBoundedLaw.hazard_le`).  By construction `∫ g * h ∂law = ∫ g dν`, which is the
integral of `g * S` over the interval (`LowerBoundedLaw.integral_mul_survival`).  So `h` is a
hazard term and the law is a hazard law (`LowerBoundedLaw.toHazardLaw`).  When the law has a
density `f` on the interval, `h` agrees almost surely with `S / f` by uniqueness of the
Radon-Nikodym derivative; this fact is not formalized or used here, and
`Auctions.LowerBoundedDensity` defines its hazard term as `S / f` directly.

## Main statements

* `LowerBoundedLaw.integral_mul_survival`: an integral against the survival function is an
  expectation against the hazard term.  No assumption on `g`.
* `LowerBoundedLaw.hi_sub_lo_le`: the interval has length at most `1 / κ`.
* `LowerBoundedLaw.variance_virtualValue_le`: the virtual value `v - h v` has variance at most
  `1 / κ ^ 2`.
-/

open MeasureTheory Function Set
open scoped ProbabilityTheory NNReal ENNReal

namespace Auctions

/-- A probability law on `[lo, hi]` that dominates `κ` times Lebesgue measure on the interval,
for some `κ > 0`. -/
structure LowerBoundedLaw where
  /-- The lowest value. -/
  lo : ℝ
  /-- The highest value. -/
  hi : ℝ
  /-- The law of the value. -/
  law : Measure ℝ
  /-- The law is a probability measure. -/
  isProbabilityMeasure_law : IsProbabilityMeasure law
  /-- The law is concentrated on the interval. -/
  law_Icc : law (Icc lo hi) = 1
  /-- The law dominates a positive multiple of Lebesgue measure on the interval. -/
  exists_smul_volume_le : ∃ κ : ℝ≥0, 0 < κ ∧ κ • volume.restrict (Icc lo hi) ≤ law

attribute [instance] LowerBoundedLaw.isProbabilityMeasure_law

namespace LowerBoundedLaw

variable (F : LowerBoundedLaw)

/-- The measure `P(v ≥ s) ds` on the interval. -/
noncomputable def survivalMeasure : Measure ℝ :=
  (volume.restrict (Icc F.lo F.hi)).withDensity fun s => ENNReal.ofReal (F.law.real (Ici s))

/-- The survival function is measurable: it is antitone. -/
theorem measurable_survival : Measurable fun s => F.law.real (Ici s) :=
  Antitone.measurable fun _ _ h => measureReal_mono (Ici_subset_Ici.2 h)

/-- The survival measure is at most Lebesgue measure on the interval: the survival function is
at most one. -/
theorem survivalMeasure_le : F.survivalMeasure ≤ volume.restrict (Icc F.lo F.hi) := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [survivalMeasure, withDensity_apply _ hs]
  calc ∫⁻ a in s, ENNReal.ofReal (F.law.real (Ici a)) ∂volume.restrict (Icc F.lo F.hi)
      ≤ ∫⁻ _ in s, 1 ∂volume.restrict (Icc F.lo F.hi) :=
        lintegral_mono fun _ => ENNReal.ofReal_le_one.2 measureReal_le_one
    _ = volume.restrict (Icc F.lo F.hi) s := by
        rw [setLIntegral_one]

instance isFiniteMeasure_survivalMeasure : IsFiniteMeasure F.survivalMeasure := by
  refine ⟨(F.survivalMeasure_le univ).trans_lt ?_⟩
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

/-- Lebesgue measure on the interval is absolutely continuous with respect to the law. -/
theorem volume_restrict_absolutelyContinuous : volume.restrict (Icc F.lo F.hi) ≪ F.law := by
  obtain ⟨κ, hκ, hle⟩ := F.exists_smul_volume_le
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  have h1 := Measure.le_iff.1 hle s hs
  rw [h0, Measure.coe_nnreal_smul_apply, nonpos_iff_eq_zero, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 (by simpa using hκ.ne')
  · exact h1

/-- The survival measure is absolutely continuous with respect to the law. -/
theorem survivalMeasure_absolutelyContinuous : F.survivalMeasure ≪ F.law :=
  (withDensity_absolutelyContinuous _ _).trans F.volume_restrict_absolutelyContinuous

/-- The hazard term: the Radon-Nikodym derivative of the survival measure with respect to the
law. -/
noncomputable def hazard (s : ℝ) : ℝ :=
  (F.survivalMeasure.rnDeriv F.law s).toReal

/-- The hazard term is measurable. -/
theorem measurable_hazard : Measurable F.hazard :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- The hazard term is nonnegative. -/
theorem hazard_nonneg (s : ℝ) : 0 ≤ F.hazard s :=
  ENNReal.toReal_nonneg

/-- **The hazard term is at most `1 / κ`** almost surely, when the law dominates `κ` times
Lebesgue measure on the interval.

Proof sketch. `κ • survivalMeasure ≤ κ • volume.restrict (Icc lo hi) ≤ law`, so the derivative
of `κ • survivalMeasure` is at most one (`Measure.rnDeriv_le_one_of_le`), and it is `κ` times
the derivative of the survival measure (`Measure.rnDeriv_smul_left`). -/
theorem hazard_le {κ : ℝ≥0} (hκ : 0 < κ) (hle : κ • volume.restrict (Icc F.lo F.hi) ≤ F.law) :
    ∀ᵐ s ∂F.law, F.hazard s ≤ 1 / κ := by
  have h1 : κ • F.survivalMeasure ≤ F.law := by
    refine Measure.le_iff.2 fun s hs => ?_
    refine le_trans ?_ (Measure.le_iff.1 hle s hs)
    simp only [Measure.coe_nnreal_smul_apply]
    exact mul_le_mul' le_rfl (Measure.le_iff.1 F.survivalMeasure_le s hs)
  filter_upwards [Measure.rnDeriv_le_one_of_le h1,
    Measure.rnDeriv_smul_left F.survivalMeasure F.law κ,
    Measure.rnDeriv_lt_top F.survivalMeasure F.law] with s hs hsmul htop
  rw [hsmul] at hs
  simp only [Pi.smul_apply, Pi.one_apply, ENNReal.smul_def, smul_eq_mul] at hs
  have hκ' : (0 : ℝ) < κ := hκ
  rw [hazard, le_div_iff₀ hκ', mul_comm]
  have h2 := ENNReal.toReal_mono ENNReal.one_ne_top hs
  rwa [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_one] at h2

/-- The hazard term is square integrable. -/
theorem memLp_hazard : MemLp F.hazard 2 F.law := by
  obtain ⟨κ, hκ, hle⟩ := F.exists_smul_volume_le
  refine MemLp.of_bound F.measurable_hazard.aestronglyMeasurable (1 / κ) ?_
  filter_upwards [F.hazard_le hκ hle] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (F.hazard_nonneg s)]
  exact hs

/-- **An integral against the survival function is an expectation against the hazard term.**
No assumption on `g`.

Proof sketch. `integral_toReal_rnDeriv_mul` with the absolute continuity of the survival
measure turns the right side into `∫ g ∂survivalMeasure`; unfold the survival measure with
`integral_withDensity_eq_integral_toReal_smul` and pass to the interval integral as in
`LowerBoundedDensity.integral_law`. -/
theorem integral_mul_survival (g : ℝ → ℝ) :
    ∫ s in F.lo..F.hi, g s * F.law.real (Ici s) = ∫ s, g s * F.hazard s ∂F.law := by
  have hab : F.lo ≤ F.hi := le_of_Icc_measure_eq_one F.law_Icc
  rw [show (fun s => g s * F.hazard s) =
      fun s => (F.survivalMeasure.rnDeriv F.law s).toReal * g s from
    funext fun s => mul_comm _ _]
  rw [integral_toReal_rnDeriv_mul F.survivalMeasure_absolutelyContinuous, survivalMeasure,
    integral_withDensity_eq_integral_toReal_smul F.measurable_survival.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
  simp only [ENNReal.toReal_ofReal measureReal_nonneg, smul_eq_mul, mul_comm]

/-- A lower bounded law is a hazard law, with hazard term the Radon-Nikodym derivative of
`P(v ≥ s) ds` with respect to the law. -/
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

/-- If the law dominates `κ > 0` times Lebesgue measure on the interval, the interval has
length at most `1 / κ`: its Lebesgue measure times `κ` is at most its probability, one. -/
theorem hi_sub_lo_le {κ : ℝ≥0} (hκ : 0 < κ)
    (hle : κ • volume.restrict (Icc F.lo F.hi) ≤ F.law) : F.hi - F.lo ≤ 1 / κ := by
  have hab : F.lo ≤ F.hi := le_of_Icc_measure_eq_one F.law_Icc
  have h1 := Measure.le_iff.1 hle (Icc F.lo F.hi) measurableSet_Icc
  rw [F.law_Icc, Measure.coe_nnreal_smul_apply, Measure.restrict_apply measurableSet_Icc,
    inter_self, Real.volume_Icc] at h1
  have hκ' : (0 : ℝ) < κ := hκ
  have h2 : ((κ : ℝ≥0∞) * ENNReal.ofReal (F.hi - F.lo)).toReal ≤ (1 : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top h1
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (sub_nonneg.2 hab),
    ENNReal.toReal_one] at h2
  rw [le_div_iff₀ hκ']
  linarith

/-- **The variance of the virtual value is at most `1 / κ ^ 2`**, when the law dominates
`κ > 0` times Lebesgue measure on the interval: almost surely `v - lo` and the hazard term
both lie in `[0, 1 / κ]`, so the virtual value is within `1 / κ` of its mean `lo`. -/
theorem variance_virtualValue_le {κ : ℝ≥0} (hκ : 0 < κ)
    (hle : κ • volume.restrict (Icc F.lo F.hi) ≤ F.law) :
    Var[F.toHazardLaw.virtualValue; F.law] ≤ 1 / (κ : ℝ) ^ 2 := by
  have hv := F.toHazardLaw.variance_virtualValue
  simp only [toHazardLaw_law, toHazardLaw_lo] at hv
  rw [hv]
  have hlen := F.hi_sub_lo_le hκ hle
  have hb : ∀ᵐ v ∂F.law, (F.toHazardLaw.virtualValue v - F.lo) ^ 2 ≤ (1 / (κ : ℝ)) ^ 2 := by
    filter_upwards [F.toHazardLaw.ae_mem_Icc, F.hazard_le hκ hle] with v hv' hh
    have h3 := F.hazard_nonneg v
    have habs : |F.toHazardLaw.virtualValue v - F.lo| ≤ 1 / κ := by
      rw [HazardLaw.virtualValue_def, toHazardLaw_hazard, abs_le]
      simp only [toHazardLaw_lo, toHazardLaw_hi] at hv'
      constructor <;> linarith [hv'.1, hv'.2]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc ∫ v, (F.toHazardLaw.virtualValue v - F.lo) ^ 2 ∂F.law
      ≤ ∫ _v, (1 / (κ : ℝ)) ^ 2 ∂F.law :=
        integral_mono_ae F.toHazardLaw.memLp_virtualValue_sub_lo.integrable_sq
          (integrable_const _) hb
    _ = 1 / (κ : ℝ) ^ 2 := by rw [integral_const, probReal_univ, one_smul, div_pow, one_pow]

end LowerBoundedLaw

namespace LowerBoundedDensity

variable (F : LowerBoundedDensity)

/-- A density that is at least `κ` on the interval gives a law that dominates `κ` times
Lebesgue measure there. -/
theorem smul_volume_le_law {κ : ℝ≥0} (h : ∀ u ∈ Icc F.lo F.hi, (κ : ℝ) ≤ F.pdf u) :
    κ • volume.restrict (Icc F.lo F.hi) ≤ F.law := by
  refine Measure.le_iff.2 fun s hs => ?_
  rw [law, withDensity_apply _ hs, Measure.coe_nnreal_smul_apply, ← setLIntegral_const]
  refine setLIntegral_mono_ae (F.measurable_pdf.ennreal_ofReal.aemeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu _
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (h u hu)

/-- A lower bounded density has a lower bounded law. -/
noncomputable def toLowerBoundedLaw : LowerBoundedLaw where
  lo := F.lo
  hi := F.hi
  law := F.law
  isProbabilityMeasure_law := F.isProbabilityMeasure_law
  law_Icc := F.law_Icc
  exists_smul_volume_le := by
    obtain ⟨κ, hκ, h⟩ := F.exists_pos_le_pdf
    exact ⟨⟨κ, hκ.le⟩, hκ, F.smul_volume_le_law h⟩

/-- The lower bounded law of `F` has the law of `F`. -/
@[simp] theorem toLowerBoundedLaw_law : F.toLowerBoundedLaw.law = F.law := rfl

end LowerBoundedDensity

end Auctions
