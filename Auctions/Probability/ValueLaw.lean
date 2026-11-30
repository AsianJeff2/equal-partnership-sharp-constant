/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.MaxExpectation

/-!
# Value laws without a density

A `ValueLaw` is a probability law of a valuation on a compact interval `[lo, hi]`, with no
further assumption: atoms are allowed and the interval may be a point.  A `ValueDistribution`
(continuous positive density) gives one, with the same distribution function and mean
(`ValueDistribution.toValueLaw`).

The file records what the theory of partnerships needs from such a law: the distribution
function is monotone with values in `[0, 1]` and equals `1` at `hi`, the mean is `hi` minus the
integral of the distribution function, and the expected highest of independent valuations is
expressed by powers of the distribution function.  These are the statements of
`Auctions.Probability.MaxExpectation`, whose proofs never use the density.

## Main definitions

* `Auctions.ValueLaw`, `ValueLaw.cdf`, `ValueLaw.mean`.
* `ValueDistribution.toValueLaw`.

## Main statements

* `ValueLaw.integral_iSup`: the expected highest of `n` independent valuations is
  `hi - ∫ u in lo..hi, cdf u ^ n`.
* `ValueLaw.integral_iSup_update`: the same when one valuation is fixed at `s`.
* `ValueLaw.continuous_cdf`: without atoms the distribution function is continuous.
-/

open MeasureTheory Function Set

namespace Auctions

/-- The law of a valuation on the interval `[lo, hi]`.  No density is assumed. -/
structure ValueLaw where
  /-- The lowest valuation. -/
  lo : ℝ
  /-- The highest valuation. -/
  hi : ℝ
  /-- The law of the valuation. -/
  law : Measure ℝ
  /-- The law is a probability measure. -/
  [isProbabilityMeasure_law : IsProbabilityMeasure law]
  /-- The law gives mass one to the interval. -/
  law_Icc : law (Icc lo hi) = 1

namespace ValueLaw

attribute [instance] isProbabilityMeasure_law

variable (L : ValueLaw)

/-- The distribution function `u ↦ law (Iic u)`. -/
noncomputable def cdf (u : ℝ) : ℝ :=
  L.law.real (Iic u)

/-- The expected valuation. -/
noncomputable def mean : ℝ :=
  ∫ u, u ∂L.law

/-- Almost every valuation lies in the interval. -/
theorem ae_mem_Icc : ∀ᵐ u ∂L.law, u ∈ Icc L.lo L.hi :=
  (mem_ae_iff_prob_eq_one measurableSet_Icc).2 L.law_Icc

/-- The interval is not empty, because it carries mass one. -/
theorem lo_le_hi : L.lo ≤ L.hi := by
  obtain ⟨u, hu⟩ := L.ae_mem_Icc.exists
  exact hu.1.trans hu.2

theorem cdf_nonneg (u : ℝ) : 0 ≤ L.cdf u :=
  measureReal_nonneg

theorem cdf_le_one (u : ℝ) : L.cdf u ≤ 1 :=
  measureReal_le_one

theorem monotone_cdf : Monotone L.cdf := fun _ _ h =>
  measureReal_mono (Iic_subset_Iic.2 h)

/-- The distribution function is the one of mathlib. -/
theorem cdf_eq_cdf (u : ℝ) : L.cdf u = ProbabilityTheory.cdf L.law u :=
  (ProbabilityTheory.cdf_eq_real L.law u).symm

/-- At and above the highest valuation the distribution function is `1`.

Proof sketch. `Icc L.lo L.hi ⊆ Iic u`, so `1 = law (Icc lo hi) ≤ law (Iic u) ≤ 1`
(`measure_mono`, `prob_le_one`); pass to `Measure.real` with `ENNReal.toReal_one`. -/
theorem cdf_of_hi_le {u : ℝ} (hu : L.hi ≤ u) : L.cdf u = 1 := by
  have h : L.law (Iic u) = 1 := by
    refine le_antisymm prob_le_one ?_
    calc (1 : ENNReal) = L.law (Icc L.lo L.hi) := L.law_Icc.symm
      _ ≤ L.law (Iic u) := measure_mono fun x hx => hx.2.trans hu
  simp [cdf, measureReal_def, h]

/-- Below the lowest valuation the distribution function is `0`.

Proof sketch. `Iic u` is disjoint from `Icc L.lo L.hi`, whose complement is null
(`L.ae_mem_Icc`); `measure_mono_null`, then `Measure.real` and `ENNReal.toReal_zero`. -/
theorem cdf_of_lt_lo {u : ℝ} (hu : u < L.lo) : L.cdf u = 0 := by
  have hsub : Iic u ⊆ {x | x ∉ Icc L.lo L.hi} := fun x hx hx' =>
    not_le.2 (lt_of_le_of_lt (mem_Iic.1 hx) hu) hx'.1
  have h : L.law (Iic u) = 0 := measure_mono_null hsub (ae_iff.1 L.ae_mem_Icc)
  simp [cdf, measureReal_def, h]

/-- The mean is `hi` minus the integral of the distribution function. -/
theorem mean_eq_sub_integral_cdf : L.mean = L.hi - ∫ u in L.lo..L.hi, L.cdf u :=
  integral_eq_sub_intervalIntegral_measureReal L.law measurable_id
    (L.ae_mem_Icc.mono fun _ h => h.1) (L.ae_mem_Icc.mono fun _ h => h.2)

/-- Without atoms every valuation has probability zero: a point carrying positive mass would
be an atom, since its only subsets are itself and the empty set. -/
theorem law_singleton [NoAtoms L.law] (a : ℝ) : L.law {a} = 0 := by
  by_contra h
  obtain ⟨t, hts, -, ht0, htlt⟩ :=
    NoAtoms.exists_measurable_subset_lt (measurableSet_singleton a) (pos_iff_ne_zero.2 h)
  rcases subset_singleton_iff_eq.1 hts with rfl | rfl
  · simp at ht0
  · exact lt_irrefl _ htlt

/-- Without atoms the distribution function is continuous.

Proof sketch. By `cdf_eq_cdf` the function is the Stieltjes function `ProbabilityTheory.cdf
L.law`, monotone and right continuous, with `(ProbabilityTheory.cdf L.law).measure = L.law`
(`ProbabilityTheory.measure_cdf`).  By `StieltjesFunction.measure_singleton` and
`measure_singleton` (no atoms), `leftLim` of the function at `a` equals its value, so it is
also left continuous: `Monotone.continuousAt_iff_leftLim_eq_rightLim`. -/
theorem continuous_cdf [NoAtoms L.law] : Continuous L.cdf := by
  have hfun : L.cdf = ProbabilityTheory.cdf L.law := funext L.cdf_eq_cdf
  rw [hfun, continuous_iff_continuousAt]
  intro a
  set f := ProbabilityTheory.cdf L.law
  rw [f.mono.continuousAt_iff_leftLim_eq_rightLim, f.rightLim_eq]
  have h := f.measure_singleton a
  rw [ProbabilityTheory.measure_cdf, L.law_singleton, eq_comm, ENNReal.ofReal_eq_zero,
    sub_nonpos] at h
  exact le_antisymm (f.mono.leftLim_le le_rfl) h

/-- Without atoms the distribution function vanishes at the lowest valuation.

Proof sketch. `Iic L.lo` meets `Icc L.lo L.hi` in `{L.lo}` only, which is null
(`measure_singleton`); the rest of `Iic L.lo` is null by `L.ae_mem_Icc`. -/
theorem cdf_lo [NoAtoms L.law] : L.cdf L.lo = 0 := by
  have hsub : Iic L.lo ⊆ {L.lo} ∪ {x | x ∉ Icc L.lo L.hi} := by
    intro x hx
    by_cases h : x = L.lo
    · exact Or.inl h
    · exact Or.inr fun hx' => h (le_antisymm hx hx'.1)
  have h : L.law (Iic L.lo) = 0 :=
    measure_mono_null hsub (measure_union_null (L.law_singleton _) (ae_iff.1 L.ae_mem_Icc))
  simp [cdf, measureReal_def, h]

section Max

variable {ι : Type*} [Fintype ι]

/-- Almost every profile of independent valuations has all coordinates in the interval. -/
theorem ae_forall_mem_Icc :
    ∀ᵐ θ ∂Measure.pi fun _ : ι => L.law, ∀ j, θ j ∈ Icc L.lo L.hi := by
  rw [ae_all_iff]
  intro j
  exact (Measure.quasiMeasurePreserving_eval (fun _ : ι => L.law) j).ae L.ae_mem_Icc

/-- The probability that the valuations with index in `s` are all at most `u`.

Proof sketch. As `ValueDistribution.pi_law_real_forall_le`: the set is
`Set.univ.pi fun j => if j ∈ s then Iic u else univ`; `Measure.pi_pi`, then
`Finset.prod_ite_mem`-type rewriting, `measure_univ`, `Finset.prod_const` and
`ENNReal.toReal_pow`. -/
theorem pi_law_real_forall_le (s : Finset ι) (u : ℝ) :
    (Measure.pi fun _ : ι => L.law).real {θ | ∀ j ∈ s, θ j ≤ u} = L.cdf u ^ s.card := by
  classical
  have hset : {θ : ι → ℝ | ∀ j ∈ s, θ j ≤ u} =
      Set.univ.pi fun j => if j ∈ s then Iic u else univ := by
    ext θ
    simp only [mem_ofPred_eq, mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases hj : j ∈ s <;> simp [hj]
  have hprod : ∀ j, L.law (if j ∈ s then Iic u else univ) = if j ∈ s then L.law (Iic u) else 1 :=
    fun j => by by_cases hj : j ∈ s <;> simp [hj]
  rw [measureReal_def, hset, Measure.pi_pi, Finset.prod_congr rfl fun j _ => hprod j,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ENNReal.toReal_pow]
  rfl

/-- The expected highest of independent valuations.

Proof sketch. As `ValueDistribution.integral_iSup`:
`integral_eq_sub_intervalIntegral_measureReal` for `X θ = ⨆ j, θ j` (bounds from
`ae_forall_mem_Icc`, `le_ciSup`, `ciSup_le`), and `{θ | X θ ≤ u} = {θ | ∀ j ∈ univ, θ j ≤ u}`
(`ciSup_le_iff`), of probability `L.cdf u ^ Fintype.card ι` by `pi_law_real_forall_le`. -/
theorem integral_iSup [Nonempty ι] :
    ∫ θ, ⨆ j, θ j ∂Measure.pi (fun _ : ι => L.law) =
      L.hi - ∫ u in L.lo..L.hi, L.cdf u ^ Fintype.card ι := by
  have hX : Measurable fun θ : ι → ℝ => ⨆ j, θ j := Measurable.iSup fun j => measurable_pi_apply j
  have hae := L.ae_forall_mem_Icc (ι := ι)
  rw [integral_eq_sub_intervalIntegral_measureReal _ hX (a := L.lo) (b := L.hi) ?_ ?_]
  · congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hset : {θ : ι → ℝ | ⨆ j, θ j ≤ u} = {θ | ∀ j ∈ Finset.univ, θ j ≤ u} := by
      ext θ
      simp [ciSup_le_iff (Finite.bddAbove_range _)]
    rw [hset, pi_law_real_forall_le, Finset.card_univ]
  · filter_upwards [hae] with θ hθ
    obtain ⟨j⟩ := ‹Nonempty ι›
    exact (hθ j).1.trans (le_ciSup (Finite.bddAbove_range _) j)
  · filter_upwards [hae] with θ hθ
    exact ciSup_le fun j => (hθ j).2

/-- The expected highest valuation when the valuation of `i` is fixed at `s`.

Proof sketch. As `ValueDistribution.integral_iSup_update`:
`integral_max_eq_sub_intervalIntegral_measureReal`-type layer cake on `[s, hi]`, with
`iSup_update_le_iff` and `pi_law_real_forall_le` for the set `Finset.univ.erase i`, of
cardinality `Fintype.card ι - 1` (`Finset.card_erase_of_mem`). -/
theorem integral_iSup_update [DecidableEq ι] (i : ι) {s : ℝ} (hs : s ∈ Icc L.lo L.hi) :
    ∫ θ, ⨆ j, update θ i s j ∂Measure.pi (fun _ : ι => L.law) =
      L.hi - ∫ u in s..L.hi, L.cdf u ^ (Fintype.card ι - 1) := by
  have : Nonempty ι := ⟨i⟩
  have hX : Measurable fun θ : ι → ℝ => ⨆ j, update θ i s j :=
    Measurable.iSup fun j => (measurable_pi_apply j).comp measurable_update_left
  have hle : ∀ θ : ι → ℝ, s ≤ ⨆ j, update θ i s j := fun θ => by
    simpa using le_ciSup (Finite.bddAbove_range fun j => update θ i s j) i
  have hXb : ∀ᵐ θ ∂Measure.pi (fun _ : ι => L.law), ⨆ j, update θ i s j ≤ L.hi := by
    filter_upwards [L.ae_forall_mem_Icc (ι := ι)] with θ hθ
    refine ciSup_le fun j => ?_
    by_cases hj : j = i
    · subst hj
      simpa using hs.2
    · rw [update_of_ne hj]
      exact (hθ j).2
  calc ∫ θ, ⨆ j, update θ i s j ∂Measure.pi (fun _ : ι => L.law)
      = ∫ θ, max s (⨆ j, update θ i s j) ∂Measure.pi (fun _ : ι => L.law) := by
        congr with θ
        exact (max_eq_right (hle θ)).symm
    _ = L.hi - ∫ u in s..L.hi,
          (Measure.pi fun _ : ι => L.law).real {θ | ⨆ j, update θ i s j ≤ u} :=
        integral_max_eq_sub_intervalIntegral_measureReal _ hX hs.2 hXb
    _ = L.hi - ∫ u in s..L.hi, L.cdf u ^ (Fintype.card ι - 1) := by
        congr 1
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le hs.2] at hu
        have hset : {θ : ι → ℝ | ⨆ j, update θ i s j ≤ u} =
            {θ | ∀ j ∈ Finset.univ.erase i, θ j ≤ u} := by
          ext θ
          exact iSup_update_le_iff θ i hu.1
        rw [hset, pi_law_real_forall_le, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ]

theorem integral_eval (j : ι) : ∫ θ, θ j ∂Measure.pi (fun _ : ι => L.law) = L.mean := by
  rw [MeasureTheory.integral_eval]
  rfl

end Max

end ValueLaw

/-- A value distribution with a density, as a value law. -/
noncomputable def ValueDistribution.toValueLaw (F : ValueDistribution) : ValueLaw where
  lo := F.lo
  hi := F.hi
  law := F.law
  law_Icc := F.law_Icc

@[simp]
theorem ValueDistribution.toValueLaw_cdf (F : ValueDistribution) (u : ℝ) :
    F.toValueLaw.cdf u = F.cdf u :=
  rfl

@[simp]
theorem ValueDistribution.toValueLaw_mean (F : ValueDistribution) : F.toValueLaw.mean = F.mean :=
  rfl

end Auctions
