/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Anchored

/-!
# The budget surplus of a reallocation rule with the cheapest transfers: definitions

Fix a share `r`, two value laws `L₀`, `L₁` and a reallocation rule `y` (partner `0`'s final
share).  Write `Qᵢ` for the interim slope of partner `i`.

* The *envelope* of partner `i` is `t ↦ ∫ u in loᵢ..t, Qᵢ u`: in an incentive compatible
  mechanism with the rule `y`, the truthful utility of the type `t` is the utility of the lowest
  type plus the envelope at `t`.
* The *least rent* `minRent` of partner `i` is the expected envelope minus the infimum of the
  envelope over the type interval: the expected utility of partner `i` when the utility of the
  worst-off type of the interval is `0`.
* The *surplus* of `y` is its gains minus the two least rents: the ex ante budget surplus of
  `y` with the cheapest transfers.

For a measurable rule the envelope is continuous, so the infimum is attained at a type of the
interval (a worst-off type), and, in terms of the rents of `Auctions.Partnership.Law.Anchored`,
the least rent is the largest of the rents `rent r L₀ L₁ y m i` over the anchors `m` of the
type interval.

## Main definitions

* `LawTwoPartner.IsInterimMonotone`, `LawTwoPartner.envelope`, `LawTwoPartner.minRent`,
  `LawTwoPartner.surplus`.

## Main statements

* `LawTwoPartner.continuous_envelope`, `LawTwoPartner.exists_envelope_eq_sInf`,
  `LawTwoPartner.integrable_envelope`.
* `LawTwoPartner.rent_le_minRent`, `LawTwoPartner.exists_rent_eq_minRent`.
* `LawTwoPartner.minRent_nonneg`, `LawTwoPartner.surplus_le_gains`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (r : ℝ) (L₀ L₁ : ValueLaw) (y y' z : (Fin 2 → ℝ) → unitInterval)

/-- The interim slopes of the rule `y` are monotone on the type intervals. -/
def IsInterimMonotone : Prop :=
  ∀ i, MonotoneOn ((env r L₀ L₁).interimSlope y i) ((env r L₀ L₁).typeSet i)

/-- The envelope of partner `i` under the rule `y`: the integral of the interim slope from the
lowest type to `t`. -/
noncomputable def envelope (i : Fin 2) (t : ℝ) : ℝ :=
  ∫ u in (env r L₀ L₁).lo i..t, (env r L₀ L₁).interimSlope y i u

/-- The least rent of partner `i` under the rule `y`: the expected envelope minus the infimum of
the envelope over the type interval. -/
noncomputable def minRent (i : Fin 2) : ℝ :=
  ∫ t, envelope r L₀ L₁ y i t ∂(laws L₀ L₁ i).law
    - sInf (envelope r L₀ L₁ y i '' (env r L₀ L₁).typeSet i)

/-- The budget surplus of the rule `y` with the cheapest transfers: the gains minus the two
least rents. -/
noncomputable def surplus : ℝ :=
  gains r L₀ L₁ y - (minRent r L₀ L₁ y 0 + minRent r L₀ L₁ y 1)

/-! ### The envelope -/

/-- The envelope vanishes at the lowest type. -/
@[simp] theorem envelope_lo (i : Fin 2) :
    envelope r L₀ L₁ y i ((env r L₀ L₁).lo i) = 0 :=
  intervalIntegral.integral_same

variable {y} in
/-- The envelope of a measurable rule is continuous. -/
theorem continuous_envelope (hy : Measurable y) (i : Fin 2) :
    Continuous (envelope r L₀ L₁ y i) :=
  intervalIntegral.continuous_primitive ((env r L₀ L₁).intervalIntegrable_interimSlope hy i) _

/-- The envelope is bounded below on the type interval (no measurability is needed). -/
theorem bddBelow_envelope_image (i : Fin 2) :
    BddBelow (envelope r L₀ L₁ y i '' (env r L₀ L₁).typeSet i) := by
  obtain ⟨B, hB⟩ := (env r L₀ L₁).exists_abs_integral_interimSlope_le y i ((env r L₀ L₁).lo i)
  refine ⟨-B, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact (abs_le.1 (hB t ht)).1

variable {r L₀ L₁ y} in
/-- The infimum of the envelope over the type interval is at most each of its values there. -/
theorem sInf_envelope_le {i : Fin 2} {t : ℝ} (ht : t ∈ (env r L₀ L₁).typeSet i) :
    sInf (envelope r L₀ L₁ y i '' (env r L₀ L₁).typeSet i) ≤ envelope r L₀ L₁ y i t :=
  csInf_le (bddBelow_envelope_image r L₀ L₁ y i) (mem_image_of_mem _ ht)

/-- The infimum of the envelope over the type interval is at most `0`, its value at the lowest
type. -/
theorem sInf_envelope_nonpos (i : Fin 2) :
    sInf (envelope r L₀ L₁ y i '' (env r L₀ L₁).typeSet i) ≤ 0 := by
  have h := sInf_envelope_le (y := y) ((env r L₀ L₁).lo_mem_typeSet i)
  rwa [envelope_lo] at h

variable {y} in
/-- The envelope of a measurable rule attains its infimum over the type interval: there is a
worst-off type.

Proof sketch.  The image of the compact type interval (`Environment.isCompact_typeSet`) under
the continuous envelope (`continuous_envelope`, `Continuous.continuousOn`) is compact
(`IsCompact.image_of_continuousOn`) and nonempty (`Environment.typeSet_nonempty`,
`Set.Nonempty.image`), so it contains its infimum (`IsCompact.sInf_mem`). -/
theorem exists_envelope_eq_sInf (hy : Measurable y) (i : Fin 2) :
    ∃ m ∈ (env r L₀ L₁).typeSet i,
      envelope r L₀ L₁ y i m = sInf (envelope r L₀ L₁ y i '' (env r L₀ L₁).typeSet i) := by
  have hc := (continuous_envelope r L₀ L₁ hy i).continuousOn (s := (env r L₀ L₁).typeSet i)
  have hK := ((env r L₀ L₁).isCompact_typeSet i).image_of_continuousOn hc
  have hne := ((env r L₀ L₁).typeSet_nonempty i).image (envelope r L₀ L₁ y i)
  obtain ⟨m, hm, hmeq⟩ := hK.sInf_mem hne
  exact ⟨m, hm, hmeq⟩

variable {y} in
/-- The envelope of a measurable rule is integrable for the law of the partner.

Proof sketch.  `MeasureTheory.integrable_primitive_left` of
`Auctions.MeasureTheory.PrimitiveExpectation` with `(laws L₀ L₁ i).law_Icc`,
`Environment.measurable_interimSlope hy i` and the bound of
`Environment.exists_abs_interimSlope_le y i`; the lowest type of `env r L₀ L₁` is
`(laws L₀ L₁ i).lo` by `rfl`.  (Alternatively: the envelope is continuous, hence measurable, and
bounded on the type interval by `Environment.exists_abs_integral_interimSlope_le`, which has
full measure: `Environment.ae_mem_typeSet`, `Integrable.of_bound`.) -/
theorem integrable_envelope (hy : Measurable y) (i : Fin 2) :
    Integrable (envelope r L₀ L₁ y i) (laws L₀ L₁ i).law := by
  obtain ⟨B, hB⟩ :=
    (env r L₀ L₁).exists_abs_integral_interimSlope_le y i ((env r L₀ L₁).lo i)
  refine Integrable.of_bound (C := B)
    (continuous_envelope r L₀ L₁ hy i).measurable.aestronglyMeasurable ?_
  filter_upwards [(env r L₀ L₁).ae_mem_typeSet i] with t ht
  rw [Real.norm_eq_abs]
  exact hB t ht

/-! ### Rents with an anchor and the least rent -/

variable {y} in
/-- The rent with anchor `m` is the expected envelope minus the envelope at the anchor.

Proof sketch.  For every `t`, `∫ u in m..t, Q u = envelope t - envelope m`
(`intervalIntegral.integral_interval_sub_left` with
`Environment.intervalIntegrable_interimSlope hy i`).  Unfold `rent`, rewrite the integrand
(`integral_congr_ae` or `simp_rw`), then `integral_sub (integrable_envelope ..)
(integrable_const _)`, `integral_const`, `probReal_univ`, `one_smul`. -/
theorem rent_eq_integral_envelope_sub (hy : Measurable y) (m : ℝ) (i : Fin 2) :
    rent r L₀ L₁ y m i =
      ∫ t, envelope r L₀ L₁ y i t ∂(laws L₀ L₁ i).law - envelope r L₀ L₁ y i m := by
  unfold rent
  have h : ∀ t, (∫ u in m..t, (env r L₀ L₁).interimSlope y i u) =
      envelope r L₀ L₁ y i t - envelope r L₀ L₁ y i m := fun t => by
    unfold envelope
    rw [intervalIntegral.integral_interval_sub_left
      ((env r L₀ L₁).intervalIntegrable_interimSlope hy i _ _)
      ((env r L₀ L₁).intervalIntegrable_interimSlope hy i _ _)]
  simp_rw [h]
  rw [integral_sub (integrable_envelope r L₀ L₁ hy i) (integrable_const _), integral_const,
    probReal_univ, one_smul]

variable {y} in
/-- The rent with an anchor of the type interval is at most the least rent. -/
theorem rent_le_minRent (hy : Measurable y) (i : Fin 2) {m : ℝ}
    (hm : m ∈ (env r L₀ L₁).typeSet i) :
    rent r L₀ L₁ y m i ≤ minRent r L₀ L₁ y i := by
  rw [rent_eq_integral_envelope_sub r L₀ L₁ hy m i, minRent]
  exact sub_le_sub_left (sInf_envelope_le hm) _

variable {y} in
/-- The least rent is the rent with some anchor of the type interval: a worst-off type. -/
theorem exists_rent_eq_minRent (hy : Measurable y) (i : Fin 2) :
    ∃ m ∈ (env r L₀ L₁).typeSet i, rent r L₀ L₁ y m i = minRent r L₀ L₁ y i := by
  obtain ⟨m, hm, hmin⟩ := exists_envelope_eq_sInf r L₀ L₁ hy i
  exact ⟨m, hm, by rw [rent_eq_integral_envelope_sub r L₀ L₁ hy m i, minRent, hmin]⟩

variable {y} in
/-- The least rent is the expectation of the envelope measured from its infimum.

Proof sketch.  Unfold `minRent`; `integral_sub (integrable_envelope r L₀ L₁ hy i)
(integrable_const _)`, `integral_const`, `probReal_univ`, `one_smul`. -/
theorem minRent_eq_integral (hy : Measurable y) (i : Fin 2) :
    minRent r L₀ L₁ y i =
      ∫ t, (envelope r L₀ L₁ y i t - sInf (envelope r L₀ L₁ y i '' (env r L₀ L₁).typeSet i))
        ∂(laws L₀ L₁ i).law := by
  rw [minRent, integral_sub (integrable_envelope r L₀ L₁ hy i) (integrable_const _),
    integral_const, probReal_univ, one_smul]

variable {y} in
/-- The least rent of a measurable rule is nonnegative.

Proof sketch.  `minRent_eq_integral` and `integral_nonneg_of_ae`: for almost every `t` the type
`t` lies in the type interval (`Environment.ae_mem_typeSet (env r L₀ L₁) i`, whose measure is
`(laws L₀ L₁ i).law` by `rfl`), and there `sub_nonneg.2 (sInf_envelope_le ht)`. -/
theorem minRent_nonneg (hy : Measurable y) (i : Fin 2) : 0 ≤ minRent r L₀ L₁ y i := by
  rw [minRent_eq_integral r L₀ L₁ hy i]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(env r L₀ L₁).ae_mem_typeSet i] with t ht
  exact sub_nonneg.2 (sInf_envelope_le ht)

variable {y} in
/-- The surplus of a measurable rule is at most its gains. -/
theorem surplus_le_gains (hy : Measurable y) : surplus r L₀ L₁ y ≤ gains r L₀ L₁ y := by
  have h0 := minRent_nonneg r L₀ L₁ hy 0
  have h1 := minRent_nonneg r L₀ L₁ hy 1
  rw [surplus]
  linarith

/-! ### Sanity checks -/

/-- Sanity check: interim monotonicity unfolds to monotonicity of the two interim slopes on the
intervals of the two laws. -/
example : IsInterimMonotone r L₀ L₁ y ↔
    MonotoneOn ((env r L₀ L₁).interimSlope y 0) (Icc L₀.lo L₀.hi) ∧
      MonotoneOn ((env r L₀ L₁).interimSlope y 1) (Icc L₁.lo L₁.hi) :=
  Fin.forall_fin_two

/-- Sanity check: the envelope of partner `0` is the integral from the lowest value of `L₀` of
the interim expectation of the net share `y - r`. -/
example (t : ℝ) : envelope r L₀ L₁ y 0 t =
    ∫ u in L₀.lo..t, interim (env r L₀ L₁).μ (fun θ => (y θ : ℝ) - r) 0 u := by
  simp [envelope, Environment.interimSlope]
  rfl

/-- Sanity check: the surplus is the gains minus the expected envelopes plus the two infima. -/
example : surplus r L₀ L₁ y =
    gains r L₀ L₁ y
      - (∫ t, envelope r L₀ L₁ y 0 t ∂L₀.law - sInf (envelope r L₀ L₁ y 0 '' Icc L₀.lo L₀.hi))
      - (∫ t, envelope r L₀ L₁ y 1 t ∂L₁.law - sInf (envelope r L₀ L₁ y 1 '' Icc L₁.lo L₁.hi)) := by
  rw [surplus, minRent, minRent]
  simp only [laws_zero, laws_one]
  rw [sub_add_eq_sub_sub]
  rfl

end LawTwoPartner

end Auctions
