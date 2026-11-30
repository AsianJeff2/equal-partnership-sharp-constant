/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.MeasureTheory.PrimitiveExpectation
import Auctions.Probability.VirtualMoments

/-!
# Value laws with a square integrable hazard term

The free-rider bound for a public good uses three facts about the distribution of a value:
the law is a probability measure on an interval `[lo, hi]`; an integral against the survival
function `s ↦ P(v ≥ s)` over `[lo, hi]` is an expectation against a *hazard term* `h`; and `h`
is square integrable.  A `HazardLaw` packages exactly these data.  No density, no continuity
and no positivity is assumed; for a law with a density `f` and distribution function `F`, the
hazard term is `(1 - F) / f`.

## Main definitions

* `Auctions.HazardLaw`: the structure.
* `HazardLaw.virtualValue`: the virtual value `v - h v`.
* `ValueDistribution.toHazardLaw`: a value distribution with a continuous positive density
  is a hazard law, with the same law and the same virtual value
  (`ValueDistribution.virtualValue_toHazardLaw`).

## Main statements

* `HazardLaw.integral_hazard`: `E[h] = E[v] - lo`.
* `HazardLaw.integral_virtualValue`: the virtual value has mean `lo`.
* `HazardLaw.memLp_virtualValue`, `HazardLaw.variance_virtualValue`: it is square integrable,
  and its variance is its second moment about `lo`.
-/

open MeasureTheory Function Set
open scoped ProbabilityTheory

namespace Auctions

/-- The law of a value on an interval `[lo, hi]`, together with a square integrable hazard term
`hazard`: for every bounded measurable `g`, the integral of `g` times the survival function
`s ↦ law.real (Ici s)` over `[lo, hi]` is the expectation of `g * hazard`. -/
structure HazardLaw where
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
  /-- The hazard term, `(1 - F) / f` when the law has a density `f`. -/
  hazard : ℝ → ℝ
  /-- The hazard term is measurable. -/
  measurable_hazard : Measurable hazard
  /-- The hazard term is square integrable. -/
  memLp_hazard : MemLp hazard 2 law
  /-- An integral against the survival function is an expectation against the hazard term. -/
  integral_mul_survival : ∀ g : ℝ → ℝ, Measurable g → (∃ C, ∀ s, |g s| ≤ C) →
    ∫ s in lo..hi, g s * law.real (Ici s) = ∫ s, g s * hazard s ∂law

attribute [instance] HazardLaw.isProbabilityMeasure_law

namespace HazardLaw

variable (H : HazardLaw)

/-- The virtual value `v - h v` of a value `v`. -/
noncomputable def virtualValue (v : ℝ) : ℝ :=
  v - H.hazard v

/-- The virtual value unfolds to `v - hazard v`. -/
theorem virtualValue_def (v : ℝ) : H.virtualValue v = v - H.hazard v :=
  rfl

/-- The interval is not empty: it carries a probability measure. -/
theorem lo_le_hi : H.lo ≤ H.hi :=
  le_of_Icc_measure_eq_one H.law_Icc

/-- Almost every value lies in the interval. -/
theorem ae_mem_Icc : ∀ᵐ v ∂H.law, v ∈ Icc H.lo H.hi :=
  (mem_ae_iff_prob_eq_one measurableSet_Icc).2 H.law_Icc

/-- The value is square integrable: it is bounded almost surely. -/
theorem memLp_id : MemLp (fun v : ℝ => v) 2 H.law := by
  refine MemLp.of_bound measurable_id.aestronglyMeasurable (max |H.lo| |H.hi|) ?_
  filter_upwards [H.ae_mem_Icc] with v hv
  rw [Real.norm_eq_abs]
  exact abs_le_max_abs_abs hv.1 hv.2

/-- The value is integrable. -/
theorem integrable_id : Integrable (fun v : ℝ => v) H.law :=
  H.memLp_id.integrable one_le_two

/-- The hazard term is integrable. -/
theorem integrable_hazard : Integrable H.hazard H.law :=
  H.memLp_hazard.integrable one_le_two

/-- The virtual value is measurable. -/
theorem measurable_virtualValue : Measurable H.virtualValue :=
  measurable_id.sub H.measurable_hazard

/-- The virtual value is square integrable. -/
theorem memLp_virtualValue : MemLp H.virtualValue 2 H.law :=
  H.memLp_id.sub H.memLp_hazard

/-- The virtual value is integrable. -/
theorem integrable_virtualValue : Integrable H.virtualValue H.law :=
  H.memLp_virtualValue.integrable one_le_two

/-- **The expected hazard term** is the expected value minus the lowest value.

Proof sketch. `integral_mul_survival` with `g = 1` turns the left side into
`∫ s in lo..hi, law.real (Ici s)`, which `MeasureTheory.integral_primitive_left` with `Q = 1`
identifies with `∫ t, (t - lo) ∂law`. -/
theorem integral_hazard : ∫ v, H.hazard v ∂H.law = ∫ v, v ∂H.law - H.lo := by
  have h1 := H.integral_mul_survival (fun _ => 1) measurable_const ⟨1, fun _ => by simp⟩
  have h2 := integral_primitive_left (μ := H.law) (Q := fun _ => (1 : ℝ)) (C := 1) H.law_Icc
    measurable_const (fun _ _ => by simp)
  simp only [one_mul] at h1 h2
  rw [← h1, ← h2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [integral_sub H.integrable_id (integrable_const _), integral_const, probReal_univ,
    one_smul]

/-- **The virtual value has mean `lo`.** -/
theorem integral_virtualValue : ∫ v, H.virtualValue v ∂H.law = H.lo := by
  simp only [virtualValue_def]
  rw [integral_sub H.integrable_id H.integrable_hazard, integral_hazard]
  ring

/-- The virtual value centred at the lowest value has mean zero. -/
theorem integral_virtualValue_sub_lo : ∫ v, (H.virtualValue v - H.lo) ∂H.law = 0 := by
  rw [integral_sub H.integrable_virtualValue (integrable_const _), integral_virtualValue,
    integral_const, probReal_univ, one_smul, sub_self]

/-- The virtual value centred at the lowest value is square integrable. -/
theorem memLp_virtualValue_sub_lo : MemLp (fun v => H.virtualValue v - H.lo) 2 H.law :=
  H.memLp_virtualValue.sub (memLp_const _)

/-- **The variance of the virtual value** is its second moment about the lowest value. -/
theorem variance_virtualValue :
    Var[H.virtualValue; H.law] = ∫ v, (H.virtualValue v - H.lo) ^ 2 ∂H.law := by
  rw [ProbabilityTheory.variance_eq_integral H.measurable_virtualValue.aemeasurable,
    integral_virtualValue]

end HazardLaw

namespace ValueDistribution

variable (F : ValueDistribution)

/-- A value distribution with a continuous positive density is a hazard law: the same law,
with the hazard term `(1 - F) / f` (`ValueDistribution.upperHazard`). -/
noncomputable def toHazardLaw : HazardLaw where
  lo := F.lo
  hi := F.hi
  law := F.law
  isProbabilityMeasure_law := F.isProbabilityMeasure_law
  law_Icc := F.law_Icc
  hazard := F.upperHazard
  measurable_hazard := F.continuous_upperHazard.measurable
  memLp_hazard := by
    obtain ⟨B, hB⟩ := F.exists_abs_upperHazard_le
    exact MemLp.of_bound F.continuous_upperHazard.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun v => by rw [Real.norm_eq_abs]; exact hB v)
  integral_mul_survival g _ _ := by
    simp only [F.law_real_Ici]
    exact F.integral_mul_one_sub_cdf g

/-- The lowest value of the hazard law of `F` is `F.lo`. -/
@[simp] theorem toHazardLaw_lo : F.toHazardLaw.lo = F.lo := rfl
/-- The highest value of the hazard law of `F` is `F.hi`. -/
@[simp] theorem toHazardLaw_hi : F.toHazardLaw.hi = F.hi := rfl
/-- The hazard law of `F` has the law of `F`. -/
@[simp] theorem toHazardLaw_law : F.toHazardLaw.law = F.law := rfl
/-- The hazard term of the hazard law of `F` is `F.upperHazard`. -/
@[simp] theorem toHazardLaw_hazard : F.toHazardLaw.hazard = F.upperHazard := rfl

/-- The virtual value of the hazard law of `F` is the virtual value `F.virtualValue 1`. -/
@[simp]
theorem virtualValue_toHazardLaw : F.toHazardLaw.virtualValue = F.virtualValue 1 := by
  funext v
  simp [HazardLaw.virtualValue_def, ValueDistribution.virtualValue_def]

end ValueDistribution

end Auctions
