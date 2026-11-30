/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.Reflect
import Auctions.Probability.VirtualMoments

/-!
# The law of a reflected distribution

`ValueDistribution.reflect c` is the distribution of `c - v` when `v` has the distribution `F`
(`Auctions.Probability.Reflect` defines it through its density).  This file proves that
statement for the laws and transports expectations and variances.  With `c = 0` it is the
change of sign that turns a damage into a (negative) value, used for the settlement model in
`Auctions.PublicGood.Settlement.Basic`.

## Main statements

* `ValueDistribution.law_reflect`: `(F.reflect c).law = F.law.map (c - ·)`.
* `ValueDistribution.integral_law_reflect`, `ValueDistribution.mean_reflect`: expectations.
* `ValueDistribution.variance_virtualValue_reflect`: the virtual value of the reflected
  distribution has the variance of the virtual cost of the original one.
* `pi_law_reflect`: the product of the laws reflected at `0` is the image of the product of the
  laws under `x ↦ -x`.
-/

open MeasureTheory Set
open scoped ProbabilityTheory

namespace Auctions

namespace ValueDistribution

variable (F : ValueDistribution)

/-- The law of the reflected distribution is the image of the law under `v ↦ c - v`.

Proof sketch. Both sides are probability measures, so by `Measure.ext` and
`ENNReal.toReal_eq_toReal_iff'` it is enough to compare real measures of a measurable set `A`.
Write them as integrals of the indicator of `A` (`integral_indicator_one`,
`map_measureReal_apply`), turn both into interval integrals against the density with
`integral_law`, and change variables with `intervalIntegral.integral_comp_sub_left`. -/
theorem law_reflect (c : ℝ) : (F.reflect c).law = F.law.map (fun v => c - v) := by
  have hg : Measurable fun v : ℝ => c - v := measurable_const.sub measurable_id
  have : IsProbabilityMeasure (F.law.map fun v => c - v) :=
    (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance
  refine Measure.ext fun A hA => ?_
  have key : (F.reflect c).law.real A = (F.law.map fun v => c - v).real A := by
    rw [map_measureReal_apply hg hA, ← integral_indicator_one hA,
      ← integral_indicator_one (hg hA), integral_law, integral_law]
    simp only [reflect_lo, reflect_hi, reflect_pdf]
    rw [← intervalIntegral.integral_comp_sub_left (fun u => A.indicator 1 u * F.pdf (c - u)) c]
    simp [Set.indicator, sub_sub_cancel]
    rfl
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 key

/-- Expectations for the reflected distribution: `E[g (c - v)]`.  No measurability of `g` is
needed, since `v ↦ c - v` is a measurable equivalence.

Proof sketch. `law_reflect`, then `MeasureTheory.integral_map_equiv` for the measurable
equivalence `(MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft c)` (or, for the same
function, `MeasurableEmbedding.integral_map` with `(Homeomorph.subLeft c).measurableEmbedding`);
the two functions agree by `sub_eq_add_neg`. -/
theorem integral_law_reflect (c : ℝ) (g : ℝ → ℝ) :
    ∫ u, g u ∂(F.reflect c).law = ∫ v, g (c - v) ∂F.law := by
  rw [law_reflect]
  exact (Homeomorph.subLeft c).measurableEmbedding.integral_map g

/-- The mean of the reflected distribution.

Proof sketch. Unfold `mean`, apply `integral_law_reflect` with `g = id`, then
`integral_sub (integrable_const c) F.integrable_id_law`, `integral_const` and
`probReal_univ`. -/
theorem mean_reflect (c : ℝ) : (F.reflect c).mean = c - F.mean := by
  change ∫ u, u ∂(F.reflect c).law = c - ∫ v, v ∂F.law
  rw [integral_law_reflect F c fun u => u, integral_sub (integrable_const c) F.integrable_id_law,
    integral_const, probReal_univ, one_smul]

/-- The virtual value of the reflected distribution has the variance of the virtual cost of
the original distribution: for `u = c - v` the former is `c` minus the latter
(`virtualValue_reflect`).

Proof sketch. `law_reflect` and `ProbabilityTheory.variance_map`; on the interval the composed
function is `c - F.virtualCost α v` (`virtualValue_reflect`, `ae_mem_Icc`,
`ProbabilityTheory.variance_congr`); conclude with `ProbabilityTheory.variance_const_sub`. -/
theorem variance_virtualValue_reflect (c α : ℝ) :
    Var[(F.reflect c).virtualValue α; (F.reflect c).law] = Var[F.virtualCost α; F.law] := by
  have hg : Measurable fun v : ℝ => c - v := measurable_const.sub measurable_id
  rw [law_reflect, ProbabilityTheory.variance_map
    ((F.reflect c).measurable_virtualValue α).aemeasurable hg.aemeasurable]
  have h : ((F.reflect c).virtualValue α ∘ fun v => c - v) =ᵐ[F.law]
      fun v => c - F.virtualCost α v := by
    filter_upwards [F.ae_mem_Icc] with v hv
    have hu : c - v ∈ Icc (F.reflect c).lo (F.reflect c).hi :=
      mem_Icc_reflect_iff.mpr (by simpa using hv)
    simp [virtualValue_reflect α hu]
  rw [ProbabilityTheory.variance_congr h, ProbabilityTheory.variance_const_sub]
  exact (F.continuous_virtualCost.comp
    (Continuous.prodMk_right α)).measurable.aestronglyMeasurable

end ValueDistribution

/-- Independent values reflected at `0`: the product of the reflected laws is the image of the
product of the laws under `x ↦ -x`.

Proof sketch. Rewrite each factor with `ValueDistribution.law_reflect` and use
`MeasureTheory.Measure.pi_map_pi` (the maps `v ↦ 0 - v` are measurable); the product map is
`x ↦ -x` by `funext` and `zero_sub`. -/
theorem pi_law_reflect {ι : Type*} [Fintype ι] (G : ι → ValueDistribution) :
    Measure.pi (fun i => ((G i).reflect 0).law) =
      (Measure.pi fun i => (G i).law).map (fun x => -x) := by
  have h := Measure.pi_map_pi (μ := fun i => (G i).law) (f := fun _ (v : ℝ) => 0 - v)
    (fun i => (measurable_const.sub measurable_id).aemeasurable)
  simp only [ValueDistribution.law_reflect]
  rw [← h]
  congr 1
  funext x i
  simp

end Auctions
