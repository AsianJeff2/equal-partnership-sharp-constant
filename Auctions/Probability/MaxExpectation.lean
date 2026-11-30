/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.MaxDistribution

/-!
# The highest of independent valuations: expectations on the product space

Let the valuations `θ j`, `j : ι`, be independent with the common value distribution `F`, so
that profiles `θ : ι → ℝ` follow the product measure `Measure.pi fun _ => F.law`.

## Main statements

* `ValueDistribution.pi_law_real_forall_le`: the probability that all valuations indexed by a
  finset `s` are at most `u` is `F.maxCdf s.card u = F.cdf u ^ s.card`.
* `ValueDistribution.integral_iSup`: the expected highest valuation is
  `hi - ∫ u in lo..hi, F.maxCdf (card ι) u`.
* `Auctions.iSup_update_le_iff`: with one coordinate fixed at `s ≤ u`, the highest coordinate
  is at most `u` exactly when the other coordinates are.
* `ValueDistribution.integral_iSup_update`: when the valuation of `i` is fixed at `s`, the
  expected highest valuation is `hi - ∫ u in s..hi, F.maxCdf (card ι - 1) u`.

No density appears in these formulas; `ValueDistribution.integral_id_mul_maxPdf` converts them
to integrals against the density `F.maxPdf`.
-/

open MeasureTheory Function Set

namespace Auctions

/-- When the coordinate `i` is replaced by `s ≤ u`, the highest coordinate is at most `u`
exactly when every other coordinate is.

Proof sketch. `ciSup_le_iff (Finite.bddAbove_range _)` (the index type is nonempty because of
`i`); for `j = i` the coordinate is `s ≤ u` (`Function.update_self`), for `j ≠ i` it is `θ j`
(`Function.update_of_ne`, `Finset.mem_erase`). -/
theorem iSup_update_le_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ι → ℝ) (i : ι)
    {s u : ℝ} (hsu : s ≤ u) :
    ⨆ j, update θ i s j ≤ u ↔ ∀ j ∈ Finset.univ.erase i, θ j ≤ u := by
  have : Nonempty ι := ⟨i⟩
  rw [ciSup_le_iff (Finite.bddAbove_range _)]
  constructor
  · intro h j hj
    simpa [update_of_ne (Finset.ne_of_mem_erase hj)] using h j
  · intro h j
    by_cases hj : j = i
    · subst hj
      simpa using hsu
    · rw [update_of_ne hj]
      exact h j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)

namespace ValueDistribution

variable (F : ValueDistribution) {ι : Type*} [Fintype ι]

/-- Almost every profile of independent valuations has all coordinates in the interval.

Proof sketch. The set is `Set.univ.pi fun _ => Icc F.lo F.hi`, which has measure
`∏ _j, F.law (Icc F.lo F.hi) = 1` by `MeasureTheory.Measure.pi_pi`, `F.law_Icc` and
`Finset.prod_const_one`; conclude with `MeasureTheory.mem_ae_iff_prob_eq_one`
(`MeasurableSet.univ_pi`).  Alternatively use `MeasureTheory.ae_all_iff` and, for each `j`,
`MeasureTheory.Measure.quasiMeasurePreserving_eval` applied to `F.ae_mem_Icc`. -/
theorem ae_forall_mem_Icc :
    ∀ᵐ θ ∂Measure.pi fun _ : ι => F.law, ∀ j, θ j ∈ Icc F.lo F.hi := by
  rw [ae_all_iff]
  intro j
  exact (Measure.quasiMeasurePreserving_eval (fun _ : ι => F.law) j).ae F.ae_mem_Icc

/-- The valuations indexed by a finset `s` are all at most `u` with probability
`F.cdf u ^ s.card`.

Proof sketch. The event is `Set.univ.pi fun j => if j ∈ s then Iic u else univ`.  By
`MeasureTheory.Measure.pi_pi` its measure is the product over `j` of `F.law (Iic u)` for
`j ∈ s` and of `1` otherwise (`MeasureTheory.measure_univ`), that is
`F.law (Iic u) ^ s.card` (`Finset.prod_ite_mem`, `Finset.univ_inter`, `Finset.prod_const`).
Take `ENNReal.toReal` (`MeasureTheory.measureReal_def`, `ENNReal.toReal_pow`). -/
theorem pi_law_real_forall_le (s : Finset ι) (u : ℝ) :
    (Measure.pi fun _ : ι => F.law).real {θ | ∀ j ∈ s, θ j ≤ u} = F.maxCdf s.card u := by
  classical
  have hset : {θ : ι → ℝ | ∀ j ∈ s, θ j ≤ u} =
      Set.univ.pi fun j => if j ∈ s then Iic u else univ := by
    ext θ
    simp only [mem_ofPred_eq, mem_univ_pi]
    refine forall_congr' fun j => ?_
    by_cases hj : j ∈ s <;> simp [hj]
  have hprod : ∀ j, F.law (if j ∈ s then Iic u else univ) = if j ∈ s then F.law (Iic u) else 1 :=
    fun j => by by_cases hj : j ∈ s <;> simp [hj]
  rw [measureReal_def, hset, Measure.pi_pi, Finset.prod_congr rfl fun j _ => hprod j,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, ENNReal.toReal_pow]
  rfl

/-- The expected highest valuation among all agents.

Proof sketch. `integral_eq_sub_intervalIntegral_measureReal` with `X θ = ⨆ j, θ j`, which is
measurable (`Measurable.iSup`, `measurable_pi_apply`) and almost surely between `F.lo` and
`F.hi` (`ae_forall_mem_Icc`, `le_ciSup`, `ciSup_le`).  Then rewrite the distribution function:
`{θ | ⨆ j, θ j ≤ u} = {θ | ∀ j ∈ Finset.univ, θ j ≤ u}` by `ciSup_le_iff` and
`Finite.bddAbove_range`, whose probability is
`F.maxCdf (Fintype.card ι) u` by `pi_law_real_forall_le` and `Finset.card_univ`. -/
theorem integral_iSup [Nonempty ι] :
    ∫ θ, ⨆ j, θ j ∂Measure.pi (fun _ : ι => F.law) =
      F.hi - ∫ u in F.lo..F.hi, F.maxCdf (Fintype.card ι) u := by
  have hX : Measurable fun θ : ι → ℝ => ⨆ j, θ j := Measurable.iSup fun j => measurable_pi_apply j
  have hae := F.ae_forall_mem_Icc (ι := ι)
  rw [integral_eq_sub_intervalIntegral_measureReal _ hX (a := F.lo) (b := F.hi) ?_ ?_]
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

/-- The expected highest valuation when the valuation of agent `i` is fixed at `s`.

Proof sketch. Let `X θ = ⨆ j, update θ i s j`; it is measurable (`Measurable.iSup`,
`measurable_update_left`), at least `s` everywhere (`le_ciSup` at `j = i`), so
`max s (X θ) = X θ`, and almost surely at most `F.hi` (`ae_forall_mem_Icc`, `hs.2`,
`ciSup_le`).  `integral_max_eq_sub_intervalIntegral_measureReal` gives
`F.hi - ∫ u in s..F.hi, (Measure.pi _).real {θ | X θ ≤ u}`.  For `u ∈ Icc s F.hi`
(`intervalIntegral.integral_congr`, `Set.uIcc_of_le hs.2`), `iSup_update_le_iff` and
`pi_law_real_forall_le` with `Finset.card_erase_of_mem`, `Finset.card_univ` identify the
integrand with `F.maxCdf (Fintype.card ι - 1) u`. -/
theorem integral_iSup_update [DecidableEq ι] (i : ι) {s : ℝ} (hs : s ∈ Icc F.lo F.hi) :
    ∫ θ, ⨆ j, update θ i s j ∂Measure.pi (fun _ : ι => F.law) =
      F.hi - ∫ u in s..F.hi, F.maxCdf (Fintype.card ι - 1) u := by
  have : Nonempty ι := ⟨i⟩
  have hX : Measurable fun θ : ι → ℝ => ⨆ j, update θ i s j :=
    Measurable.iSup fun j => (measurable_pi_apply j).comp measurable_update_left
  have hle : ∀ θ : ι → ℝ, s ≤ ⨆ j, update θ i s j := fun θ => by
    simpa using le_ciSup (Finite.bddAbove_range fun j => update θ i s j) i
  have hXb : ∀ᵐ θ ∂Measure.pi (fun _ : ι => F.law), ⨆ j, update θ i s j ≤ F.hi := by
    filter_upwards [F.ae_forall_mem_Icc (ι := ι)] with θ hθ
    refine ciSup_le fun j => ?_
    by_cases hj : j = i
    · subst hj
      simpa using hs.2
    · rw [update_of_ne hj]
      exact (hθ j).2
  calc ∫ θ, ⨆ j, update θ i s j ∂Measure.pi (fun _ : ι => F.law)
      = ∫ θ, max s (⨆ j, update θ i s j) ∂Measure.pi (fun _ : ι => F.law) := by
        congr with θ
        exact (max_eq_right (hle θ)).symm
    _ = F.hi - ∫ u in s..F.hi,
          (Measure.pi fun _ : ι => F.law).real {θ | ⨆ j, update θ i s j ≤ u} :=
        integral_max_eq_sub_intervalIntegral_measureReal _ hX hs.2 hXb
    _ = F.hi - ∫ u in s..F.hi, F.maxCdf (Fintype.card ι - 1) u := by
        congr 1
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [uIcc_of_le hs.2] at hu
        have hset : {θ : ι → ℝ | ⨆ j, update θ i s j ≤ u} =
            {θ | ∀ j ∈ Finset.univ.erase i, θ j ≤ u} := by
          ext θ
          exact iSup_update_le_iff θ i hu.1
        rw [hset, pi_law_real_forall_le, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ]

/-- The expectation of one coordinate of a profile of independent valuations is the mean.

Proof sketch. `MeasureTheory.measurePreserving_eval` shows that `Function.eval j` is measure
preserving from the product to `F.law`; `MeasureTheory.MeasurePreserving.integral_comp'` or
`MeasureTheory.integral_map` then gives `∫ u, u ∂F.law = F.mean`. -/
theorem integral_eval (j : ι) : ∫ θ, θ j ∂Measure.pi (fun _ : ι => F.law) = F.mean := by
  rw [MeasureTheory.integral_eval]
  rfl

end ValueDistribution

end Auctions
