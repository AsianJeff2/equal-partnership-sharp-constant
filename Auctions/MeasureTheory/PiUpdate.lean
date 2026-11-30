/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Interim expectations on a product of probability spaces

Let `μ i` be a probability measure on `α i` for each `i` in a finite type `ι`, and let
`Measure.pi μ` be the product measure on profiles `θ : ∀ i, α i`.  For a function `f` of the
profile, a coordinate `i` and a point `s : α i`, the *interim expectation*

`Auctions.interim μ f i s = ∫ θ, f (Function.update θ i s) ∂Measure.pi μ`

integrates out every coordinate except the `i`-th, which is frozen at `s`.  Because the
coordinates are independent this is a version of the conditional expectation of `f` given
`θ i = s`; unlike a conditional expectation it is defined at *every* `s`, not just almost every
`s`, and it needs no "profile of the other agents" type.

## Main definitions

* `Auctions.interim`: the interim expectation.

## Main statements

* `MeasureTheory.measurePreserving_update_prod_pi`: the map `(s, θ) ↦ Function.update θ i s`
  pushes `(μ i).prod (Measure.pi μ)` forward to `Measure.pi μ`.
* `Auctions.integral_interim`: the tower property
  `∫ s, interim μ f i s ∂μ i = ∫ θ, f θ ∂Measure.pi μ` for integrable `f`.
* `Auctions.stronglyMeasurable_interim`, `Auctions.measurable_interim`,
  `Auctions.integrable_interim`: regularity of `s ↦ interim μ f i s`.

The remaining lemmas are algebraic rules (`interim_add`, `interim_const_mul`, ...) that unfold
to the corresponding rules for the Bochner integral.
-/

open MeasureTheory Function Set

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

omit [Fintype ι] in
/-- The map `(s, θ) ↦ Function.update θ i s` is measurable. -/
theorem measurable_update_prod (i : ι) :
    Measurable fun p : α i × (∀ j, α j) => update p.2 i p.1 :=
  measurable_update'.comp measurable_swap

/-- Resampling one coordinate of a product of probability measures does not change the product:
the map `(s, θ) ↦ Function.update θ i s` pushes `(μ i).prod (Measure.pi μ)` forward to
`Measure.pi μ`.

Proof sketch. Measurability is `measurable_update_prod`.  For the push-forward use
`MeasureTheory.Measure.pi_eq`: for measurable sets `t j`, the preimage of the box
`Set.univ.pi t` is `t i ×ˢ Set.univ.pi (Function.update t i Set.univ)`, whose measure is
`μ i (t i) * ∏ j, μ j (update t i univ j)` by `MeasureTheory.Measure.prod_prod` and
`MeasureTheory.Measure.pi_pi`.  Split off the factor `j = i`
(`Finset.prod_update_of_mem` or `Finset.mul_prod_erase`), which is `μ i univ = 1`. -/
theorem measurePreserving_update_prod_pi (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun p : α i × (∀ j, α j) => update p.2 i p.1)
      ((μ i).prod (Measure.pi μ)) (Measure.pi μ) := by
  refine ⟨measurable_update_prod i, (Measure.pi_eq fun t ht => ?_).symm⟩
  have hpre : (fun p : α i × (∀ j, α j) => update p.2 i p.1) ⁻¹' Set.univ.pi t =
      t i ×ˢ Set.univ.pi (update t i Set.univ) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      rcases eq_or_ne j i with rfl | hj
      · simpa using h1
      · simpa [hj] using h2 j
  rw [Measure.map_apply (measurable_update_prod i) (MeasurableSet.univ_pi ht), hpre,
    Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => μ j (t j)) (Finset.mem_univ i)]
  simp only [update_self, measure_univ, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Under a product of probability measures, two distinct coordinates almost surely differ if
one of them has an atomless law.

Proof sketch. By `measurePreserving_update_prod_pi μ i` the measure of
`{θ | θ i = θ j}` under `Measure.pi μ` is the measure of `{p | p.1 = p.2 j}` under
`(μ i).prod (Measure.pi μ)` (the `j`-th coordinate of `update p.2 i p.1` is `p.2 j` because
`j ≠ i`).  The set is measurable (`measurableSet_eq_fun`), and by
`MeasureTheory.Measure.prod_apply` (or `measure_prod_null` in the swapped order) its measure is
`∫⁻ θ, μ i {θ j} ∂Measure.pi μ = 0`, as singletons are null (`measure_singleton`). -/
theorem ae_pi_apply_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {i j : ι} (hij : i ≠ j) [NoAtoms (μ i)] :
    ∀ᵐ θ ∂Measure.pi μ, θ i ≠ θ j := by
  have hm : MeasurableSet {θ : ι → ℝ | θ i = θ j} :=
    measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)
  rw [ae_iff]
  simp only [ne_eq, not_not]
  rw [← (measurePreserving_update_prod_pi μ i).measure_preimage hm.nullMeasurableSet]
  have hpre : (fun p : ℝ × (ι → ℝ) => update p.2 i p.1) ⁻¹' {θ | θ i = θ j} =
      {p | p.1 = p.2 j} := by
    ext p
    simp [update_of_ne hij.symm]
  have hm' : MeasurableSet {p : ℝ × (ι → ℝ) | p.1 = p.2 j} :=
    measurableSet_eq_fun measurable_fst ((measurable_pi_apply j).comp measurable_snd)
  rw [hpre, Measure.prod_apply_symm hm']
  have h0 : ∀ x : ℝ, μ i {x} = 0 := fun x => by
    have h := NoAtoms.not_isAtom (μ := μ i) {x}
    rw [Measure.isAtom_singleton_iff] at h
    simpa using h
  exact (lintegral_congr fun y : ι → ℝ => h0 (y j)).trans lintegral_zero

/-- Under a product of atomless probability measures on the line, almost every profile has
pairwise distinct coordinates. -/
theorem ae_injective_pi {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NoAtoms (μ i)] :
    ∀ᵐ θ ∂Measure.pi μ, Injective θ := by
  have h : ∀ᵐ θ ∂Measure.pi μ, ∀ i j, i ≠ j → θ i ≠ θ j := by
    simp_rw [ae_all_iff]
    exact fun i j hij => ae_pi_apply_ne μ hij
  exact h.mono fun θ hθ i j hθij => by_contra fun hij => hθ i j hij hθij

end MeasureTheory

namespace Auctions

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The interim expectation of `f` for coordinate `i` at the point `s`: the integral of `f` over
all profiles `θ` with the `i`-th coordinate replaced by `s`.  For independent coordinates this is
the conditional expectation of `f` given `θ i = s`, defined at every `s`. -/
noncomputable def interim (μ : ∀ i, Measure (α i)) (f : (∀ i, α i) → G) (i : ι) (s : α i) : G :=
  ∫ θ, f (update θ i s) ∂Measure.pi μ

variable (μ : ∀ i, Measure (α i)) {f g : (∀ i, α i) → G} {i : ι} {s : α i}

theorem interim_def (f : (∀ i, α i) → G) (i : ι) (s : α i) :
    interim μ f i s = ∫ θ, f (update θ i s) ∂Measure.pi μ :=
  rfl

/-- Changing `f` at profiles whose `i`-th coordinate is not `s` does not change the interim
expectation at `s`. -/
theorem interim_congr (h : ∀ θ, f (update θ i s) = g (update θ i s)) :
    interim μ f i s = interim μ g i s := by
  simp only [interim, h]

/-- The interim expectation only sees `f` on profiles whose `i`-th coordinate is `s`, so inside
`f` the `i`-th coordinate may be replaced by `s`. -/
theorem interim_comp_update (f : (∀ i, α i) → G) (i : ι) (s : α i) :
    interim μ (fun θ => f (update θ i s)) i s = interim μ f i s := by
  simp only [interim, update_idem]

/-- The interim expectation of a function of the `i`-th coordinate alone is that function. -/
theorem interim_eval [CompleteSpace G] [∀ i, IsProbabilityMeasure (μ i)] (h : α i → G) (s : α i) :
    interim μ (fun θ => h (θ i)) i s = h s := by
  simp [interim]

theorem interim_const [CompleteSpace G] [∀ i, IsProbabilityMeasure (μ i)] (c : G) (i : ι)
    (s : α i) :
    interim μ (fun _ => c) i s = c := by
  simp [interim]

/-- If `f` does not depend on the `i`-th coordinate, its interim expectation is its integral. -/
theorem interim_of_update_eq (h : ∀ θ, f (update θ i s) = f θ) :
    interim μ f i s = ∫ θ, f θ ∂Measure.pi μ := by
  simp only [interim, h]

theorem interim_add (hf : Integrable (fun θ => f (update θ i s)) (Measure.pi μ))
    (hg : Integrable (fun θ => g (update θ i s)) (Measure.pi μ)) :
    interim μ (fun θ => f θ + g θ) i s = interim μ f i s + interim μ g i s :=
  integral_add hf hg

theorem interim_sub (hf : Integrable (fun θ => f (update θ i s)) (Measure.pi μ))
    (hg : Integrable (fun θ => g (update θ i s)) (Measure.pi μ)) :
    interim μ (fun θ => f θ - g θ) i s = interim μ f i s - interim μ g i s :=
  integral_sub hf hg

theorem interim_neg (f : (∀ i, α i) → G) (i : ι) (s : α i) :
    interim μ (fun θ => -f θ) i s = -interim μ f i s :=
  integral_neg _

theorem interim_const_mul (c : ℝ) (f : (∀ i, α i) → ℝ) (i : ι) (s : α i) :
    interim μ (fun θ => c * f θ) i s = c * interim μ f i s :=
  integral_const_mul _ _

theorem interim_mul_const (f : (∀ i, α i) → ℝ) (c : ℝ) (i : ι) (s : α i) :
    interim μ (fun θ => f θ * c) i s = interim μ f i s * c :=
  integral_mul_const _ _

theorem interim_finset_sum {κ : Type*} (t : Finset κ) {F : κ → (∀ i, α i) → G}
    (hF : ∀ k ∈ t, Integrable (fun θ => F k (update θ i s)) (Measure.pi μ)) :
    interim μ (fun θ => ∑ k ∈ t, F k θ) i s = ∑ k ∈ t, interim μ (F k) i s :=
  integral_finsetSum t hF

/-- Monotonicity of the interim expectation; the inequality is only needed almost everywhere. -/
theorem interim_mono {f g : (∀ i, α i) → ℝ}
    (hf : Integrable (fun θ => f (update θ i s)) (Measure.pi μ))
    (hg : Integrable (fun θ => g (update θ i s)) (Measure.pi μ))
    (h : ∀ᵐ θ ∂Measure.pi μ, f (update θ i s) ≤ g (update θ i s)) :
    interim μ f i s ≤ interim μ g i s :=
  integral_mono_ae hf hg h

section Regularity

variable [∀ i, IsProbabilityMeasure (μ i)]

/-- The interim expectation `s ↦ interim μ f i s` of a strongly measurable function is strongly
measurable.

Proof sketch. `fun p : α i × (∀ j, α j) => f (update p.2 i p.1)` is strongly measurable
(`StronglyMeasurable.comp_measurable` with `MeasureTheory.measurable_update_prod`); apply
`MeasureTheory.StronglyMeasurable.integral_prod_right'`. -/
theorem stronglyMeasurable_interim (hf : StronglyMeasurable f) (i : ι) :
    StronglyMeasurable (interim μ f i) :=
  (hf.comp_measurable (measurable_update_prod i)).integral_prod_right'

/-- The interim expectation of a measurable real function is measurable. -/
theorem measurable_interim {f : (∀ i, α i) → ℝ} (hf : Measurable f) (i : ι) :
    Measurable (interim μ f i) :=
  (stronglyMeasurable_interim μ hf.stronglyMeasurable i).measurable

omit [NormedSpace ℝ G] in
/-- If `f` is integrable for the product measure, so is `(s, θ) ↦ f (update θ i s)` for
`(μ i).prod (Measure.pi μ)`.

Proof sketch. `MeasureTheory.MeasurePreserving.integrable_comp_of_integrable` applied to
`MeasureTheory.measurePreserving_update_prod_pi`. -/
theorem integrable_comp_update_prod (hf : Integrable f (Measure.pi μ)) (i : ι) :
    Integrable (fun p : α i × (∀ j, α j) => f (update p.2 i p.1))
      ((μ i).prod (Measure.pi μ)) :=
  (measurePreserving_update_prod_pi μ i).integrable_comp_of_integrable hf

/-- The interim expectation of an integrable function is integrable.

Proof sketch. `MeasureTheory.Integrable.integral_prod_left` applied to
`integrable_comp_update_prod`. -/
theorem integrable_interim (hf : Integrable f (Measure.pi μ)) (i : ι) :
    Integrable (interim μ f i) (μ i) :=
  (integrable_comp_update_prod μ hf i).integral_prod_left

/-- **Tower property.** Averaging the interim expectation over the frozen coordinate gives the
full expectation.

Proof sketch. By `MeasureTheory.MeasurePreserving.integral_comp'` or
`MeasureTheory.integral_map` with `MeasureTheory.measurePreserving_update_prod_pi`,
`∫ θ, f θ ∂Measure.pi μ = ∫ p, f (update p.2 i p.1) ∂(μ i).prod (Measure.pi μ)`; then
`MeasureTheory.integral_prod` with `integrable_comp_update_prod`.  The integrability hypothesis
cannot be dropped: without it the right side is the junk value `0` while the left side need not
be. -/
theorem integral_interim (hf : Integrable f (Measure.pi μ)) (i : ι) :
    ∫ s, interim μ f i s ∂μ i = ∫ θ, f θ ∂Measure.pi μ := by
  have hmp := measurePreserving_update_prod_pi μ i
  calc ∫ s, interim μ f i s ∂μ i
      = ∫ p, f (update p.2 i p.1) ∂(μ i).prod (Measure.pi μ) :=
        (integral_prod _ (integrable_comp_update_prod μ hf i)).symm
    _ = ∫ θ, f θ ∂Measure.map (fun p : α i × (∀ j, α j) => update p.2 i p.1)
          ((μ i).prod (Measure.pi μ)) :=
        (integral_map hmp.measurable.aemeasurable
          (by rw [hmp.map_eq]; exact hf.aestronglyMeasurable)).symm
    _ = ∫ θ, f θ ∂Measure.pi μ := by rw [hmp.map_eq]

omit [NormedSpace ℝ G] in
/-- For an integrable `f`, the section `θ ↦ f (update θ i s)` is integrable for almost every
`s`.

Proof sketch. `MeasureTheory.Integrable.prod_right_ae` applied to
`integrable_comp_update_prod`. -/
theorem ae_integrable_comp_update (hf : Integrable f (Measure.pi μ)) (i : ι) :
    ∀ᵐ s ∂μ i, Integrable (fun θ => f (update θ i s)) (Measure.pi μ) :=
  (integrable_comp_update_prod μ hf i).prod_right_ae

end Regularity

end Auctions
