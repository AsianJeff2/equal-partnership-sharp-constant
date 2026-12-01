/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Basic
import Auctions.Probability.FiniteSupport

/-!
# Rounding valuations down to a grid

For a base point `a` and `N : ℕ` the grid is `a + ℤ / (N + 1)`; its cells are the intervals
`[a + k / (N + 1), a + (k + 1) / (N + 1))`, of width `1 / (N + 1)`.  The map `gridFloor a N`
sends a real number to the left end point of its cell: it is nondecreasing, measurable, at most
the identity and above the identity minus the width, and it maps `[a, b]` into itself with a
finite image.

For a value law `L` on `[lo, hi]` the *coarsened law* `L.coarsen N` is the law of the valuation
rounded down to the grid based at `lo`.  It is a value law on the same interval `[lo, hi]` and
has finite support.  For two laws, `LawTwoPartner.coarseMap L₀ L₁ N` rounds both coordinates of
a profile, and the prior of the two coarsened laws is the image of the prior of `L₀`, `L₁` under
this map.

## Main definitions

* `gridFloor`, `ValueLaw.coarsen`, `LawTwoPartner.coarseMap`.

## Main statements

* `gridFloor_le`, `sub_lt_gridFloor`, `gridFloor_mem_Icc`, `finite_gridFloor_image`.
* `ValueLaw.hasFiniteSupport_coarsen`, `ValueLaw.integral_coarsen`.
* `LawTwoPartner.prior_coarsen`, `LawTwoPartner.integral_prior_coarsen`,
  `LawTwoPartner.integrable_prior_coarsen`.
-/

open MeasureTheory Function Set

namespace Auctions

/-! ### The grid map -/

/-- The left end point of the cell of the grid `a + ℤ / (N + 1)` that contains `u`: the largest
grid point that is at most `u`. -/
noncomputable def gridFloor (a : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  a + ⌊(u - a) * ((N : ℝ) + 1)⌋ / ((N : ℝ) + 1)

/-- Rounding down does not increase a number. -/
theorem gridFloor_le (a : ℝ) (N : ℕ) (u : ℝ) : gridFloor a N u ≤ u := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : (⌊(u - a) * ((N : ℝ) + 1)⌋ : ℝ) / ((N : ℝ) + 1) ≤ u - a := by
    rw [div_le_iff₀ hN]
    exact Int.floor_le _
  unfold gridFloor
  linarith

/-- Rounding down lowers a number by less than the width of a cell. -/
theorem sub_lt_gridFloor (a : ℝ) (N : ℕ) (u : ℝ) : u - 1 / ((N : ℝ) + 1) < gridFloor a N u := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h2 : u - a - 1 / ((N : ℝ) + 1) < (⌊(u - a) * ((N : ℝ) + 1)⌋ : ℝ) / ((N : ℝ) + 1) := by
    rw [lt_div_iff₀ hN]
    have e : (u - a - 1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1) = (u - a) * ((N : ℝ) + 1) - 1 := by
      field_simp
    rw [e]
    exact Int.sub_one_lt_floor _
  unfold gridFloor
  linarith

/-- The distance between a number and its rounded value is at most the width of a cell. -/
theorem abs_sub_gridFloor_le (a : ℝ) (N : ℕ) (u : ℝ) :
    |u - gridFloor a N u| ≤ 1 / ((N : ℝ) + 1) := by
  rw [abs_of_nonneg (sub_nonneg.2 (gridFloor_le a N u))]
  linarith [sub_lt_gridFloor a N u]

/-- A number above the base point is rounded to a point above the base point. -/
theorem le_gridFloor {a u : ℝ} (h : a ≤ u) (N : ℕ) : a ≤ gridFloor a N u := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h0 : (0 : ℤ) ≤ ⌊(u - a) * ((N : ℝ) + 1)⌋ :=
    Int.floor_nonneg.2 (mul_nonneg (sub_nonneg.2 h) hN.le)
  have h1 : (0 : ℝ) ≤ (⌊(u - a) * ((N : ℝ) + 1)⌋ : ℝ) / ((N : ℝ) + 1) :=
    div_nonneg (by exact_mod_cast h0) hN.le
  unfold gridFloor
  linarith

/-- The grid map is nondecreasing. -/
theorem monotone_gridFloor (a : ℝ) (N : ℕ) : Monotone (gridFloor a N) := by
  intro u v huv
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h : ⌊(u - a) * ((N : ℝ) + 1)⌋ ≤ ⌊(v - a) * ((N : ℝ) + 1)⌋ :=
    Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith) hN.le)
  have h' : (⌊(u - a) * ((N : ℝ) + 1)⌋ : ℝ) ≤ ⌊(v - a) * ((N : ℝ) + 1)⌋ := by exact_mod_cast h
  have h'' := div_le_div_of_nonneg_right h' hN.le
  unfold gridFloor
  linarith

/-- The grid map is measurable. -/
theorem measurable_gridFloor (a : ℝ) (N : ℕ) : Measurable (gridFloor a N) := by
  have h : Measurable fun u : ℝ => ⌊(u - a) * ((N : ℝ) + 1)⌋ :=
    ((measurable_id.sub_const a).mul_const _).floor
  have hc : Measurable fun z : ℤ => (z : ℝ) := Measurable.of_discrete
  exact measurable_const.add ((hc.comp h).div_const _)

/-- The grid map based at `a` maps the interval `[a, b]` into itself. -/
theorem gridFloor_mem_Icc {a b u : ℝ} (hu : u ∈ Icc a b) (N : ℕ) : gridFloor a N u ∈ Icc a b :=
  ⟨le_gridFloor hu.1 N, (gridFloor_le a N u).trans hu.2⟩

/-- The base point is a grid point. -/
@[simp] theorem gridFloor_self (a : ℝ) (N : ℕ) : gridFloor a N a = a := by
  simp [gridFloor]

/-- The grid map takes finitely many values on a bounded interval.

Proof sketch.  For `u ∈ [a, b]` the integer `⌊(u - a) * (N + 1)⌋` lies in
`Icc 0 ⌊(b - a) * (N + 1)⌋` (`Int.floor_nonneg`, `Int.floor_mono`), so the image is contained in
the image of this finite set of integers (`Set.finite_Icc`) under `k ↦ a + k / (N + 1)`
(`Set.Finite.image`, `Set.Finite.subset`). -/
theorem finite_gridFloor_image (a b : ℝ) (N : ℕ) : (gridFloor a N '' Icc a b).Finite := by
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  refine ((Set.finite_Icc (0 : ℤ) ⌊(b - a) * ((N : ℝ) + 1)⌋).image
    (fun k : ℤ => a + (k : ℝ) / ((N : ℝ) + 1))).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨⌊(u - a) * ((N : ℝ) + 1)⌋, ⟨?_, ?_⟩, rfl⟩
  · exact Int.floor_nonneg.2 (mul_nonneg (sub_nonneg.2 hu.1) hN.le)
  · exact Int.floor_mono (mul_le_mul_of_nonneg_right (by linarith [hu.2]) hN.le)

/-- Sanity check: with base point `0` and `N = 0` the grid is `ℤ` and the map is the integer
part. -/
example : gridFloor 0 0 (5 / 2) = 2 := by
  have h : ⌊(5 / 2 : ℝ)⌋ = 2 := by
    rw [Int.floor_eq_iff]
    norm_num
  simp [gridFloor, h]

/-- Sanity check: with `N = 1` the cells have width `1 / 2`, and `7 / 4` is rounded to `3 / 2`
on the grid based at `1`. -/
example : gridFloor 1 1 (7 / 4) = 3 / 2 := by
  have h : ⌊((7 / 4 : ℝ) - 1) * ((1 : ℕ) + 1)⌋ = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
  rw [gridFloor, h]
  norm_num

/-! ### The coarsened law -/

namespace ValueLaw

/-- The law of the valuation rounded down to the grid of width `1 / (N + 1)` based at the lowest
valuation, as a value law on the same interval. -/
noncomputable def coarsen (L : ValueLaw) (N : ℕ) : ValueLaw where
  lo := L.lo
  hi := L.hi
  law := L.law.map (gridFloor L.lo N)
  isProbabilityMeasure_law :=
    (Measure.isProbabilityMeasure_map_iff (measurable_gridFloor L.lo N).aemeasurable).2
      L.isProbabilityMeasure_law
  law_Icc := by
    rw [Measure.map_apply (measurable_gridFloor L.lo N) measurableSet_Icc]
    refine le_antisymm prob_le_one ?_
    rw [← L.law_Icc]
    exact measure_mono fun u hu => gridFloor_mem_Icc hu N

variable (L : ValueLaw) (N : ℕ)

@[simp] theorem coarsen_lo : (L.coarsen N).lo = L.lo := rfl

@[simp] theorem coarsen_hi : (L.coarsen N).hi = L.hi := rfl

theorem coarsen_law : (L.coarsen N).law = L.law.map (gridFloor L.lo N) := rfl

/-- The coarsened law has finite support.

Proof sketch.  Take the finite set `s := (finite_gridFloor_image L.lo L.hi N).toFinset`.  By
`coarsen_law` and `Measure.map_apply (measurable_gridFloor _ _) s.measurableSet.compl` (or
`Finset.measurableSet`), the mass of the complement of `s` is the mass under `L.law` of the set
of `u` with `gridFloor L.lo N u ∉ s`, which is contained in the complement of `Icc L.lo L.hi`
(`Set.Finite.mem_toFinset`, `Set.mem_image_of_mem`); that complement is null by `L.law_Icc`
(`prob_compl_eq_zero_iff measurableSet_Icc`), so `measure_mono_null` closes the goal. -/
theorem hasFiniteSupport_coarsen : (L.coarsen N).HasFiniteSupport := by
  refine ⟨(finite_gridFloor_image L.lo L.hi N).toFinset, ?_⟩
  rw [coarsen_law, Measure.map_apply (measurable_gridFloor L.lo N)
    (Finset.measurableSet _).compl]
  have hnull : L.law (Icc L.lo L.hi)ᶜ = 0 :=
    (prob_compl_eq_zero_iff measurableSet_Icc).2 L.law_Icc
  refine measure_mono_null (fun u hu => ?_) hnull
  intro huI
  apply hu
  simp only [Set.Finite.coe_toFinset]
  exact Set.mem_image_of_mem _ huI

/-- Integrals for the coarsened law are integrals of the function at the rounded valuation. -/
theorem integral_coarsen {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ t, f t ∂(L.coarsen N).law = ∫ t, f (gridFloor L.lo N t) ∂L.law :=
  integral_map (measurable_gridFloor L.lo N).aemeasurable hf.aestronglyMeasurable

/-- A measurable function is integrable for the coarsened law exactly when its composition with
the grid map is integrable for the law. -/
theorem integrable_coarsen_iff {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable f (L.coarsen N).law ↔ Integrable (fun t => f (gridFloor L.lo N t)) L.law :=
  integrable_map_measure hf.aestronglyMeasurable (measurable_gridFloor L.lo N).aemeasurable

/-- Sanity check: the mean of the coarsened law is the expected rounded valuation. -/
example : (L.coarsen N).mean = ∫ t, gridFloor L.lo N t ∂L.law :=
  integral_coarsen L N measurable_id

end ValueLaw

/-! ### Two laws -/

namespace LawTwoPartner

variable (L₀ L₁ : ValueLaw) (N : ℕ)

/-- Both valuations of a profile rounded down, each to the grid based at the lowest valuation of
its law. -/
noncomputable def coarseMap (θ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i => gridFloor (laws L₀ L₁ i).lo N (θ i)

@[simp] theorem coarseMap_zero (θ : Fin 2 → ℝ) :
    coarseMap L₀ L₁ N θ 0 = gridFloor L₀.lo N (θ 0) := rfl

@[simp] theorem coarseMap_one (θ : Fin 2 → ℝ) :
    coarseMap L₀ L₁ N θ 1 = gridFloor L₁.lo N (θ 1) := rfl

/-- The two coarsened laws as a family. -/
theorem laws_coarsen (i : Fin 2) :
    laws (L₀.coarsen N) (L₁.coarsen N) i = (laws L₀ L₁ i).coarsen N := by
  fin_cases i <;> rfl

theorem measurable_coarseMap : Measurable (coarseMap L₀ L₁ N) :=
  measurable_pi_iff.2 fun i => (measurable_gridFloor _ N).comp (measurable_pi_apply i)

/-- Rounding commutes with replacing one coordinate of a profile. -/
theorem coarseMap_update (θ : Fin 2 → ℝ) (i : Fin 2) (t : ℝ) :
    coarseMap L₀ L₁ N (update θ i t) =
      update (coarseMap L₀ L₁ N θ) i (gridFloor (laws L₀ L₁ i).lo N t) := by
  funext j
  exact apply_update (fun k (u : ℝ) => gridFloor (laws L₀ L₁ k).lo N u) θ i t j

/-- The prior of the two coarsened laws is the image of the prior of the two laws under the
rounding of both coordinates. -/
theorem prior_coarsen :
    prior (L₀.coarsen N) (L₁.coarsen N) = (prior L₀ L₁).map (coarseMap L₀ L₁ N) := by
  unfold prior
  have h : (fun i => (laws (L₀.coarsen N) (L₁.coarsen N) i).law) =
      fun i => ((laws L₀ L₁ i).law).map (gridFloor (laws L₀ L₁ i).lo N) := by
    funext i
    rw [laws_coarsen]
    rfl
  rw [h]
  have inst : ∀ i,
      IsProbabilityMeasure (((laws L₀ L₁ i).law).map (gridFloor (laws L₀ L₁ i).lo N)) :=
    fun i => (Measure.isProbabilityMeasure_map_iff (measurable_gridFloor _ N).aemeasurable).2
      inferInstance
  exact (Measure.pi_map_pi fun i => (measurable_gridFloor _ N).aemeasurable).symm

/-- Integrals for the prior of the coarsened laws are integrals of the function at the rounded
profile. -/
theorem integral_prior_coarsen {F : (Fin 2 → ℝ) → ℝ} (hF : Measurable F) :
    ∫ θ, F θ ∂prior (L₀.coarsen N) (L₁.coarsen N) =
      ∫ θ, F (coarseMap L₀ L₁ N θ) ∂prior L₀ L₁ := by
  rw [prior_coarsen]
  exact integral_map (measurable_coarseMap L₀ L₁ N).aemeasurable hF.aestronglyMeasurable

/-- A measurable function that is integrable for the prior of the coarsened laws is, at the
rounded profile, integrable for the prior of the laws. -/
theorem integrable_prior_coarsen {F : (Fin 2 → ℝ) → ℝ} (hF : Measurable F)
    (hint : Integrable F (prior (L₀.coarsen N) (L₁.coarsen N))) :
    Integrable (fun θ => F (coarseMap L₀ L₁ N θ)) (prior L₀ L₁) := by
  rw [prior_coarsen] at hint
  exact (integrable_map_measure hF.aestronglyMeasurable
    (measurable_coarseMap L₀ L₁ N).aemeasurable).1 hint

/-- Each coordinate of the rounded profile is at most the coordinate of the profile. -/
theorem coarseMap_apply_le (θ : Fin 2 → ℝ) (i : Fin 2) : coarseMap L₀ L₁ N θ i ≤ θ i :=
  gridFloor_le _ N _

/-- Each coordinate of the rounded profile is above the coordinate of the profile minus the
width of a cell. -/
theorem sub_lt_coarseMap_apply (θ : Fin 2 → ℝ) (i : Fin 2) :
    θ i - 1 / ((N : ℝ) + 1) < coarseMap L₀ L₁ N θ i :=
  sub_lt_gridFloor _ N _

/-- Sanity check: the rounded profile, coordinate by coordinate. -/
example (θ : Fin 2 → ℝ) :
    coarseMap L₀ L₁ N θ = ![gridFloor L₀.lo N (θ 0), gridFloor L₁.lo N (θ 1)] := by
  funext i
  fin_cases i <;> rfl

/-- Sanity check: the type intervals of the coarsened laws are those of the laws. -/
example (r : ℝ) (i : Fin 2) :
    (env r (L₀.coarsen N) (L₁.coarsen N)).typeSet i = (env r L₀ L₁).typeSet i := by
  fin_cases i <;> rfl

end LawTwoPartner

end Auctions
