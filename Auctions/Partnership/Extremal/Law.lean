/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Ratio
import Auctions.Partnership.Extremal.Closed

/-!
# An explicit family of pairs of value laws: the laws

For `0 < x < 1` and `0 < k`, `Extremal.buyerMeasure x k` is the measure on the real line with the
density `k * x ^ k * t ^ (-k - 1)` on `(x, 1)` and an atom of mass `x ^ k` at `1`.  It is a
probability measure carried by `[x, 1]`, with `P(v > t) = (x / t) ^ k` for `x ≤ t < 1`
(`Auctions.Partnership.Extremal.Cdf`).  `Extremal.sellerMeasure x k` is its image under
`v ↦ 1 - v`, carried by `[0, 1 - x]`: the density `k * x ^ k * (1 - t) ^ (-k - 1)` on
`(0, 1 - x)` and an atom of mass `x ^ k` at `0` (`integral_sellerMeasure_eq`).

## Main definitions

* `Extremal.density`, `Extremal.buyerMeasure`, `Extremal.sellerMeasure`.
* `Extremal.buyerLaw hx hx1 hk`, `Extremal.sellerLaw hx hx1 hk`: the two `ValueLaw`s, on
  `[x, 1]` and `[0, 1 - x]`.

## Main statements

* `Extremal.integral_buyerMeasure`, `Extremal.integral_sellerMeasure`,
  `Extremal.integral_sellerMeasure_eq`: integrals against the two laws.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

/-- The density `k * x ^ k * t ^ (-k - 1)` of the continuous part of partner `0`'s law. -/
noncomputable def density (x k t : ℝ) : ℝ :=
  k * x ^ k * t ^ (-k - 1)

/-- Partner `0`'s law: the density `density x k` on `(x, 1)` plus an atom of mass `x ^ k` at
`1`. -/
noncomputable def buyerMeasure (x k : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo x 1)).withDensity (fun t => ENNReal.ofReal (density x k t)) +
    ENNReal.ofReal (x ^ k) • Measure.dirac 1

/-- Partner `1`'s law: the image of partner `0`'s law under `v ↦ 1 - v`. -/
noncomputable def sellerMeasure (x k : ℝ) : Measure ℝ :=
  (buyerMeasure x k).map fun v => 1 - v

variable {x k : ℝ}

/-- On `(x, 1)` the density is nonnegative.

Proof sketch.  `mul_nonneg` twice with `Real.rpow_nonneg` (`0 ≤ x`, `0 ≤ t`). -/
theorem density_nonneg (hx : 0 < x) (hk : 0 < k) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ density x k t :=
  mul_nonneg (mul_nonneg hk.le (Real.rpow_nonneg hx.le _)) (Real.rpow_nonneg ht _)

/-- The density integrates to `1 - x ^ k` over `(x, 1)`.

Proof sketch.  `integral_Ioc_eq_integral_Ioo` and `intervalIntegral.integral_of_le` turn the set
integral into `∫ t in x..1, k * x ^ k * t ^ (-k - 1)`; pull out the constant
(`intervalIntegral.integral_const_mul`) and use `integral_rpow` (the exponent `-k - 1 < -1`
and `0 ∉ [x, 1]`): `∫ t in x..1, t ^ (-k - 1) = (1 - x ^ (-k)) / (-k)`.  Then
`x ^ k * x ^ (-k) = 1` (`Real.rpow_add hx`, `Real.rpow_zero`) and `field_simp`, `ring`. -/
theorem integral_density (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) :
    ∫ t in Ioo x 1, density x k t = 1 - x ^ k := by
  have hk0 : k ≠ 0 := hk.ne'
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hx1.le]
  simp only [density]
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by intro h; linarith, ?_⟩)]
  · have he : -k - 1 + 1 = -k := by ring
    have hxk0 : x ^ k ≠ 0 := (Real.rpow_pos_of_pos hx k).ne'
    rw [he, Real.one_rpow, Real.rpow_neg hx.le]
    field_simp
    ring
  · rw [Set.uIcc_of_le hx1.le]
    exact fun h => by linarith [h.1]

/-- The density is integrable on `(x, 1)`.

Proof sketch.  It is continuous on `[x, 1]` (`Real.continuousOn_rpow_const` away from `0`, or
`ContinuousOn.rpow_const` with `t ≠ 0`), so integrable on the compact interval
(`ContinuousOn.integrableOn_Icc`), then `IntegrableOn.mono_set Ioo_subset_Icc_self`. -/
theorem integrableOn_density (hx : 0 < x) (k : ℝ) : IntegrableOn (density x k) (Ioo x 1) := by
  have hc : ContinuousOn (density x k) (Icc x 1) := by
    unfold density
    exact continuousOn_const.mul (continuousOn_id.rpow_const fun t ht =>
      Or.inl (ne_of_gt (lt_of_lt_of_le hx ht.1)))
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

/-- Partner `0`'s law is a probability measure.

Proof sketch.  Unfold `buyerMeasure`; the total mass is
`∫⁻ t in Ioo x 1, ENNReal.ofReal (density x k t) + ENNReal.ofReal (x ^ k)`
(`add_apply`, `withDensity_apply _ MeasurableSet.univ`, `smul_apply`,
`Measure.dirac_apply_of_mem`).  The first term is `ENNReal.ofReal (1 - x ^ k)` by
`ofReal_integral_eq_lintegral_ofReal` (`integrableOn_density`, nonnegativity a.e. on the
restricted measure from `density_nonneg`) and `integral_density`.  Conclude with
`ENNReal.ofReal_add` (`x ^ k ≤ 1` by `Real.rpow_le_one`) and `ENNReal.ofReal_one`. -/
theorem isProbabilityMeasure_buyerMeasure (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) :
    IsProbabilityMeasure (buyerMeasure x k) := by
  constructor
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo x 1)] density x k :=
    (ae_restrict_iff' measurableSet_Ioo).2
      (Filter.Eventually.of_forall fun t ht => density_nonneg hx hk (hx.le.trans ht.1.le))
  rw [buyerMeasure, add_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_density hx k) hnn, integral_density hx hx1 hk,
    ← ENNReal.ofReal_add (sub_nonneg.2 (Real.rpow_le_one hx.le hx1.le hk.le))
      (Real.rpow_nonneg hx.le k), sub_add_cancel, ENNReal.ofReal_one]

/-- Partner `0`'s law gives mass one to `[x, 1]`.

Proof sketch.  The complement of `Icc x 1` is null for both parts: for the density part
`withDensity_absolutelyContinuous` and `Measure.restrict_apply` (the complement does not meet
`Ioo x 1`), for the atom `Measure.dirac_apply_of_mem`/`dirac_apply'` with `1 ∈ Icc x 1`.  Then
`prob_compl_eq_zero_iff measurableSet_Icc` with `isProbabilityMeasure_buyerMeasure`. -/
theorem buyerMeasure_Icc (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) :
    buyerMeasure x k (Icc x 1) = 1 := by
  have := isProbabilityMeasure_buyerMeasure hx hx1 hk
  rw [← prob_compl_eq_zero_iff measurableSet_Icc, buyerMeasure, add_apply]
  have h1 : (volume.restrict (Ioo x 1)) (Icc x 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl]
    have : (Icc x 1)ᶜ ∩ Ioo x 1 = ∅ := by
      ext t
      constructor
      · rintro ⟨h, h'⟩
        exact absurd ⟨h'.1.le, h'.2.le⟩ h
      · simp
    rw [this, measure_empty]
  have h2 : Measure.dirac (1 : ℝ) (Icc x 1)ᶜ = 0 := by
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [hx1.le]
  rw [withDensity_absolutelyContinuous _ _ h1, smul_apply, h2, smul_zero, add_zero]

/-- Integrals against partner `0`'s law: the density part plus the atom.

Proof sketch.  `integral_add_measure` (`hg.left_of_add_measure`, `hg.right_of_add_measure`
after unfolding `buyerMeasure`).  The atom: `integral_smul_measure`, `integral_dirac`,
`ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le k)`, `smul_eq_mul`.  The density part:
`integral_withDensity_eq_integral_toReal_smul` (or `integral_withDensity_eq_integral_smul` with
`Real.toNNReal`), with the density measurable (`Measurable.ennreal_ofReal`, `measurability`)
and finite; on `Ioo x 1` `(ENNReal.ofReal (density x k t)).toReal = density x k t` by
`density_nonneg`; finish with `setIntegral_congr_fun measurableSet_Ioo` and `mul_comm`. -/
theorem integral_buyerMeasure (hx : 0 < x) (hk : 0 < k) {g : ℝ → ℝ}
    (hg : Integrable g (buyerMeasure x k)) :
    ∫ t, g t ∂buyerMeasure x k = (∫ t in Ioo x 1, g t * density x k t) + x ^ k * g 1 := by
  unfold buyerMeasure at hg ⊢
  rw [integral_add_measure hg.left_of_add_measure hg.right_of_add_measure, integral_smul_measure,
    integral_dirac, ENNReal.toReal_ofReal (Real.rpow_nonneg hx.le k), smul_eq_mul]
  congr 1
  have hm : Measurable fun t => ENNReal.ofReal (density x k t) := by
    unfold density
    exact Measurable.ennreal_ofReal (by fun_prop)
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (density_nonneg hx hk (hx.le.trans ht.1.le)), mul_comm]

/-- Integrals against partner `1`'s law are integrals of the reflected function against partner
`0`'s law, for every function.

Proof sketch.  `v ↦ 1 - v` is a measurable embedding
(`(Homeomorph.subLeft (1 : ℝ)).measurableEmbedding`, or `MeasurableEquiv.subLeft`), so
`MeasurableEmbedding.integral_map` applies without any assumption on `g`. -/
theorem integral_sellerMeasure (x k : ℝ) (g : ℝ → ℝ) :
    ∫ t, g t ∂sellerMeasure x k = ∫ v, g (1 - v) ∂buyerMeasure x k := by
  exact (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding.integral_map g

/-- Partner `1`'s law gives mass one to `[0, 1 - x]`.

Proof sketch.  `Measure.map_apply (by fun_prop : Measurable fun v : ℝ => 1 - v) measurableSet_Icc`; the
preimage of `Icc 0 (1 - x)` under `v ↦ 1 - v` is `Icc x 1` (`Set.ext`, `constructor`,
`linarith`); `buyerMeasure_Icc`. -/
theorem sellerMeasure_Icc (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) :
    sellerMeasure x k (Icc 0 (1 - x)) = 1 := by
  rw [sellerMeasure, Measure.map_apply (by fun_prop : Measurable fun v : ℝ => 1 - v) measurableSet_Icc]
  convert buyerMeasure_Icc hx hx1 hk using 2
  ext v
  simp only [mem_preimage, mem_Icc]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Integrals against partner `1`'s law in the form "density plus atom": the density is
`density x k (1 - t)` on `(0, 1 - x)` and the atom has mass `x ^ k` at `0`.

Proof sketch.  `integral_sellerMeasure`, then `integral_buyerMeasure` for `v ↦ g (1 - v)`
(integrable: `hg` is integrability for the image measure, use
`(integrable_map_measure hg.aestronglyMeasurable (measurable_const.sub measurable_id).aemeasurable).1`).
Substitute `t = 1 - v` in the set integral: write both sides as interval integrals
(`integral_Ioc_eq_integral_Ioo`, `intervalIntegral.integral_of_le`) and use
`intervalIntegral.integral_comp_sub_left` (`∫ v in x..1, f (1 - v) = ∫ t in 0..1 - x, f t`);
`sub_self`, `sub_zero`. -/
theorem integral_sellerMeasure_eq (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) {g : ℝ → ℝ}
    (hg : Integrable g (sellerMeasure x k)) :
    ∫ t, g t ∂sellerMeasure x k =
      (∫ t in Ioo 0 (1 - x), g t * density x k (1 - t)) + x ^ k * g 0 := by
  have hg' : Integrable (fun v => g (1 - v)) (buyerMeasure x k) :=
    ((Homeomorph.subLeft (1 : ℝ)).measurableEmbedding.integrable_map_iff).1 hg
  rw [integral_sellerMeasure, integral_buyerMeasure hx hk hg', sub_self]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx1.le,
    ← intervalIntegral.integral_of_le (sub_nonneg.2 hx1.le)]
  have := intervalIntegral.integral_comp_sub_left (fun t => g t * density x k (1 - t)) (a := x)
    (b := 1) (1 : ℝ)
  simp only [sub_sub_cancel, sub_self] at this
  exact this

/-- Partner `0`'s law of the family, on `[x, 1]`: `P(v > t) = (x / t) ^ k` for `x ≤ t < 1` and
an atom of mass `x ^ k` at `1`. -/
noncomputable def buyerLaw (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) : ValueLaw where
  lo := x
  hi := 1
  law := buyerMeasure x k
  isProbabilityMeasure_law := isProbabilityMeasure_buyerMeasure hx hx1 hk
  law_Icc := buyerMeasure_Icc hx hx1 hk

/-- Partner `1`'s law of the family, on `[0, 1 - x]`: the law of `1 - v` for `v` with the law
`buyerLaw`. -/
noncomputable def sellerLaw (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) : ValueLaw where
  lo := 0
  hi := 1 - x
  law := sellerMeasure x k
  isProbabilityMeasure_law :=
    (Measure.isProbabilityMeasure_map_iff (measurable_const.sub measurable_id).aemeasurable).2
      (isProbabilityMeasure_buyerMeasure hx hx1 hk)
  law_Icc := sellerMeasure_Icc hx hx1 hk

section

variable (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k)

@[simp] theorem buyerLaw_lo : (buyerLaw hx hx1 hk).lo = x := rfl

@[simp] theorem buyerLaw_hi : (buyerLaw hx hx1 hk).hi = 1 := rfl

@[simp] theorem buyerLaw_law : (buyerLaw hx hx1 hk).law = buyerMeasure x k := rfl

@[simp] theorem sellerLaw_lo : (sellerLaw hx hx1 hk).lo = 0 := rfl

@[simp] theorem sellerLaw_hi : (sellerLaw hx hx1 hk).hi = 1 - x := rfl

@[simp] theorem sellerLaw_law : (sellerLaw hx hx1 hk).law = sellerMeasure x k := rfl

/-- Sanity check: the type sets of the dissolution problem for the family are `[x, 1]` and
`[0, 1 - x]`, at every share. -/
example (q : ℝ) :
    (LawTwoPartner.env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).typeSet 0 = Icc x 1 ∧
      (LawTwoPartner.env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).typeSet 1 =
        Icc 0 (1 - x) :=
  ⟨rfl, rfl⟩

end

/-- Sanity check: the density at `t = 1` is `k * x ^ k`. -/
example (x k : ℝ) : density x k 1 = k * x ^ k := by
  simp [density]

end Extremal

end Auctions
