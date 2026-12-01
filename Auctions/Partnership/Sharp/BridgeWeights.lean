/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Finite.Cum

/-!
# Row weights for the values outside the support of a finite instance

One side of a finite instance (`Auctions.FinPartnership`): values `v` (strictly increasing),
interim net shares `X` and interim utilities `u` with the incentive constraints
`u i' + X i' * (v i - v i') ≤ u i` between every pair of types.

A value `t` of the real line that is not a type of the instance is given a mixture of the rows
of the rule: the weights `rowWeight v X u t` on the types.

* At a type `v i` the weight is `1` on `i`.
* Strictly between two consecutive types `h`, `h + 1` the weight is `1 - mixWeight v X u h` on
  `h` and `mixWeight v X u h` on `h + 1`, where the mixture is chosen so that the mixed net share
  is the slope `chordSlope v u h` of the utilities between the two types (which lies between
  `X h` and `X (h + 1)` by the two incentive constraints of the pair).
* Below the lowest type the weight is `1` on the lowest type if its net share is nonpositive,
  and the zero vector otherwise; above the highest type it is `1` on the highest type if its net
  share is nonnegative, and the zero vector otherwise.  (The weight that is missing from `1`
  goes to the rule that leaves the shares unchanged, whose net share is `0`.)

`bridgeSlope v X u t` is the net share of the mixture at `t`.

## Main definitions

* `FinPartnership.chordSlope`, `FinPartnership.mixWeight`, `FinPartnership.rowWeight`,
  `FinPartnership.bridgeSlope`.

## Main statements

* `FinPartnership.monotone_of_ic`: the incentive constraints make the net shares nondecreasing.
* `FinPartnership.chordSlope_mem`, `FinPartnership.mixWeight_mem`,
  `FinPartnership.mixWeight_combo`: the slope of the utilities between two consecutive types
  lies between their net shares and is their mixture with the weight `mixWeight`.
* `FinPartnership.exists_position`: a real number is below the lowest type, above the highest
  type, a type, or strictly between two consecutive types.
* `FinPartnership.rowWeight_nonneg`, `FinPartnership.measurable_rowWeight`.
-/

open Finset MeasureTheory

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- The slope of the utilities `u` between the types `h` and `h + 1`:
`(u (h + 1) - u h) / (v (h + 1) - v h)`.  It is used for `h + 1 < N` only. -/
noncomputable def chordSlope (v u : Fin N → ℝ) (h : ℕ) : ℝ :=
  (ext u (h + 1) - ext u h) / (ext v (h + 1) - ext v h)

/-- The weight of the row `h + 1` in the mixture of the rows `h` and `h + 1` whose net share is
`chordSlope v u h`.  If the two net shares are equal the weight is `0` (division by zero). -/
noncomputable def mixWeight (v X u : Fin N → ℝ) (h : ℕ) : ℝ :=
  (chordSlope v u h - ext X h) / (ext X (h + 1) - ext X h)

/-- The weight of the row `i` in the mixture of rows given to the value `t`: a sum of five
indicators (`t` is the type `i`; `t` is strictly between the types `i` and `i + 1`; strictly
between the types `i - 1` and `i`; below the lowest type `i`, whose net share is nonpositive;
above the highest type `i`, whose net share is nonnegative).  At most one of them is not zero
when `v` is strictly increasing. -/
noncomputable def rowWeight (v X u : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  (if t = v i then 1 else 0) +
    (if (i : ℕ) + 1 < N ∧ v i < t ∧ t < ext v ((i : ℕ) + 1) then
      1 - mixWeight v X u i else 0) +
    (if 0 < (i : ℕ) ∧ ext v ((i : ℕ) - 1) < t ∧ t < v i then
      mixWeight v X u ((i : ℕ) - 1) else 0) +
    (if (i : ℕ) = 0 ∧ t < v i ∧ X i ≤ 0 then 1 else 0) +
    (if (i : ℕ) + 1 = N ∧ v i < t ∧ 0 ≤ X i then 1 else 0)

/-- The net share of the mixture of rows given to the value `t`. -/
noncomputable def bridgeSlope (v X u : Fin N → ℝ) (t : ℝ) : ℝ :=
  ∑ i, rowWeight v X u t i * X i

/-! ### Order of the values -/

/-- For strictly increasing values, `ext v h < v i` exactly when `h < i`. -/
theorem ext_lt_apply_iff {v : Fin N → ℝ} (hv : StrictMono v) {h : ℕ} (hh : h < N) (i : Fin N) :
    ext v h < v i ↔ h < (i : ℕ) := by
  rw [ext_of_lt v hh]
  exact hv.lt_iff_lt

/-- For strictly increasing values, `v i < ext v h` exactly when `i < h`, for `h < N`. -/
theorem apply_lt_ext_iff {v : Fin N → ℝ} (hv : StrictMono v) {h : ℕ} (hh : h < N) (i : Fin N) :
    v i < ext v h ↔ (i : ℕ) < h := by
  rw [ext_of_lt v hh]
  exact hv.lt_iff_lt

/-- For strictly increasing values, a real number is below the lowest type, above the highest
type, equal to a type, or strictly between two consecutive types.

Proof sketch.  If `t < ext v 0` or `ext v (N - 1) < t`, done.  Otherwise the set
`s := univ.filter fun i => v i ≤ t` contains `⟨0, hN⟩` (`ext_of_lt`); take `j ∈ s` with `v j`
largest (`Finset.exists_max_image s v`).  If `v j = t`, third case.  Otherwise `v j < t`, and
`(j : ℕ) + 1 < N` (else `j = ⟨N - 1, _⟩` and `t ≤ v j`); the type `⟨j + 1, _⟩` is not in `s`
(its value is larger than `v j` by `hv`), so `t < ext v (j + 1)`: fourth case with `h = j`
(`ext_val`, `ext_of_lt`). -/
theorem exists_position {v : Fin N → ℝ} (hv : StrictMono v) (hN : 0 < N) (t : ℝ) :
    t < ext v 0 ∨ ext v (N - 1) < t ∨ (∃ j, t = v j) ∨
      ∃ h, h + 1 < N ∧ ext v h < t ∧ t < ext v (h + 1) := by
  by_cases h0 : t < ext v 0
  · exact Or.inl h0
  by_cases h1 : ext v (N - 1) < t
  · exact Or.inr (Or.inl h1)
  push Not at h0 h1
  right; right
  rw [ext_of_lt v hN] at h0
  have hs : (univ.filter fun i : Fin N => v i ≤ t).Nonempty := ⟨⟨0, hN⟩, by simp [h0]⟩
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image _ v hs
  simp only [mem_filter, mem_univ, true_and] at hj hjmax
  rcases hj.lt_or_eq with hlt | heq
  · right
    have hjN : (j : ℕ) + 1 < N := by
      by_contra hc
      have hN1 : N - 1 = (j : ℕ) := by omega
      rw [hN1, ext_val] at h1
      linarith
    refine ⟨j, hjN, by rw [ext_val]; exact hlt, ?_⟩
    rw [ext_of_lt v hjN]
    by_contra hc
    push Not at hc
    have h2 := hjmax ⟨(j : ℕ) + 1, hjN⟩ hc
    have h3 : v j < v ⟨(j : ℕ) + 1, hjN⟩ := hv (Fin.lt_def.2 (by simp))
    linarith
  · left
    exact ⟨j, heq.symm⟩

/-! ### The slope of the utilities between two consecutive types -/

/-- The incentive constraints between every pair of types make the net shares nondecreasing.

Proof sketch.  For `i < i'` add `hIC i i'` and `hIC i' i`:
`(X i - X i') * (v i' - v i) ≤ 0`, and `0 < v i' - v i` by `hv` (`nlinarith` or
`le_of_mul_le_mul_right`). -/
theorem monotone_of_ic {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) : Monotone X := by
  intro i i' hii'
  rcases hii'.lt_or_eq with hlt | rfl
  · have h1 := hIC i i'
    have h2 := hIC i' i
    have hd : 0 < v i' - v i := sub_pos.2 (hv hlt)
    by_contra hc
    push Not at hc
    nlinarith [mul_pos (sub_pos.2 hc) hd]
  · exact le_rfl

/-- The slope of the utilities times the distance of two consecutive types is the difference of
the utilities.

Proof sketch.  `chordSlope` is a quotient whose denominator `ext v (h + 1) - ext v h` is
positive (`ext_of_lt`, `hv`, `Fin.mk_lt_mk`, `sub_pos`); `div_mul_cancel₀`. -/
theorem chordSlope_mul {v : Fin N → ℝ} (hv : StrictMono v) (u : Fin N → ℝ) {h : ℕ}
    (hh : h + 1 < N) :
    chordSlope v u h * (ext v (h + 1) - ext v h) = ext u (h + 1) - ext u h := by
  have hd : ext v h < ext v (h + 1) := by
    rw [ext_of_lt v (by omega : h < N), ext_of_lt v hh]
    exact hv (Fin.lt_def.2 (by simp))
  unfold chordSlope
  exact div_mul_cancel₀ _ (sub_pos.2 hd).ne'

/-- The slope of the utilities between two consecutive types lies between their net shares.

Proof sketch.  Rewrite the four `ext` with `ext_of_lt`.  With `d := v ⟨h + 1, _⟩ - v ⟨h, _⟩ > 0`
(`hv`), `hIC ⟨h + 1, _⟩ ⟨h, _⟩` reads `u h + X h * d ≤ u (h + 1)` and `hIC ⟨h, _⟩ ⟨h + 1, _⟩`
reads `u (h + 1) - X (h + 1) * d ≤ u h`; conclude with `le_div_iff₀` and `div_le_iff₀`. -/
theorem chordSlope_mem {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) {h : ℕ} (hh : h + 1 < N) :
    ext X h ≤ chordSlope v u h ∧ chordSlope v u h ≤ ext X (h + 1) := by
  have hm := chordSlope_mul hv u hh
  have hh0 : h < N := by omega
  rw [ext_of_lt v hh0, ext_of_lt v hh, ext_of_lt u hh0, ext_of_lt u hh] at hm
  rw [ext_of_lt X hh0, ext_of_lt X hh]
  have hd : 0 < v ⟨h + 1, hh⟩ - v ⟨h, hh0⟩ := sub_pos.2 (hv (Fin.lt_def.2 (by simp)))
  have h1 := hIC ⟨h + 1, hh⟩ ⟨h, hh0⟩
  have h2 := hIC ⟨h, hh0⟩ ⟨h + 1, hh⟩
  constructor
  · refine le_of_mul_le_mul_right ?_ hd
    rw [hm]
    linarith
  · refine le_of_mul_le_mul_right ?_ hd
    rw [hm]
    nlinarith

/-- The mixing weight between two consecutive types lies in `[0, 1]`.

Proof sketch.  By `chordSlope_mem` the numerator of `mixWeight` is nonnegative and at most the
denominator, which is nonnegative: `div_nonneg` and `div_le_one_of_le₀`. -/
theorem mixWeight_mem {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) {h : ℕ} (hh : h + 1 < N) :
    mixWeight v X u h ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := chordSlope_mem hv hIC hh
  unfold mixWeight
  exact ⟨div_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h1.trans h2)),
    div_le_one_of_le₀ (by linarith) (sub_nonneg.2 (h1.trans h2))⟩

/-- The mixture of the net shares of two consecutive types with the weight `mixWeight` is the
slope of the utilities between them.

Proof sketch.  If `ext X (h + 1) = ext X h`, then `chordSlope v u h = ext X h` by
`chordSlope_mem` and `le_antisymm`, and `mixWeight` is `0` (`sub_self`, `div_zero`).  Otherwise
unfold `mixWeight`, `field_simp` with `sub_ne_zero`, and `ring`. -/
theorem mixWeight_combo {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) {h : ℕ} (hh : h + 1 < N) :
    (1 - mixWeight v X u h) * ext X h + mixWeight v X u h * ext X (h + 1) =
      chordSlope v u h := by
  obtain ⟨h1, h2⟩ := chordSlope_mem hv hIC hh
  by_cases heq : ext X (h + 1) = ext X h
  · have hc : chordSlope v u h = ext X h := le_antisymm (heq ▸ h2) h1
    simp [mixWeight, heq, hc]
  · have hne : ext X (h + 1) - ext X h ≠ 0 := sub_ne_zero.2 heq
    unfold mixWeight
    field_simp
    ring

/-! ### The row weights -/

/-- The row weights are nonnegative.

Proof sketch.  Unfold `rowWeight`; each of the five terms is nonnegative: `split_ifs` in each,
and in the second and third terms `mixWeight_mem hv hIC` at the index of the condition
(`(i : ℕ) + 1 < N` in the second; `(i : ℕ) - 1 + 1 < N` from `0 < (i : ℕ)` and `i.isLt` in the
third) gives `0 ≤ mixWeight` and `mixWeight ≤ 1`. -/
theorem rowWeight_nonneg {v X u : Fin N → ℝ} (hv : StrictMono v)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) (t : ℝ) (i : Fin N) :
    0 ≤ rowWeight v X u t i := by
  have key : ∀ k, k + 1 < N → 0 ≤ mixWeight v X u k ∧ mixWeight v X u k ≤ 1 :=
    fun k hk => mixWeight_mem hv hIC hk
  unfold rowWeight
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_
  · split_ifs <;> norm_num
  · split_ifs with hc
    · linarith [(key _ hc.1).2]
    · exact le_rfl
  · split_ifs with hc
    · exact (key _ (by have := i.isLt; omega)).1
    · exact le_rfl
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

/-- Each row weight is a measurable function of the value.

Proof sketch.  Unfold `rowWeight`: a sum of five functions `fun t => if p t then c else 0` with
constants `c`, each measurable by `Measurable.ite _ measurable_const measurable_const`.  The
sets are measurable: `{t | t = v i}` is a singleton (`measurableSet_singleton`, or
`measurableSet_eq_fun measurable_id measurable_const`), and the others are intersections
(`MeasurableSet.inter`, `MeasurableSet.const`) of sets `{t | c < t}` and `{t | t < c}`
(`measurableSet_lt measurable_const measurable_id`, `measurableSet_Ioi`, `measurableSet_Iio`);
`Measurable.add` four times. -/
theorem measurable_rowWeight (v X u : Fin N → ℝ) (i : Fin N) :
    Measurable fun t => rowWeight v X u t i := by
  have hlt : ∀ c : ℝ, MeasurableSet {t : ℝ | c < t} := fun c => measurableSet_Ioi
  have hgt : ∀ c : ℝ, MeasurableSet {t : ℝ | t < c} := fun c => measurableSet_Iio
  unfold rowWeight
  refine Measurable.add (Measurable.add (Measurable.add (Measurable.add ?_ ?_) ?_) ?_) ?_
  · exact Measurable.ite (measurableSet_singleton _) measurable_const measurable_const
  · exact Measurable.ite ((MeasurableSet.const _).inter ((hlt _).inter (hgt _)))
      measurable_const measurable_const
  · exact Measurable.ite ((MeasurableSet.const _).inter ((hlt _).inter (hgt _)))
      measurable_const measurable_const
  · exact Measurable.ite ((MeasurableSet.const _).inter ((hgt _).inter (MeasurableSet.const _)))
      measurable_const measurable_const
  · exact Measurable.ite ((MeasurableSet.const _).inter ((hlt _).inter (MeasurableSet.const _)))
      measurable_const measurable_const

/-! ### Sanity checks -/

/-- Sanity check: with one type, the type itself gets the weight `1`. -/
example (v X u : Fin 1 → ℝ) : rowWeight v X u (v 0) 0 = 1 := by
  simp [rowWeight]

/-- Sanity check: with one type, a value below it gets the weight `1` if the net share of the
type is nonpositive and `0` otherwise. -/
example (v X u : Fin 1 → ℝ) (t : ℝ) (ht : t < v 0) :
    rowWeight v X u t 0 = if X 0 ≤ 0 then 1 else 0 := by
  simp [rowWeight, ht, ht.ne, not_lt.2 ht.le]

/-- Sanity check: the slope of the utilities between the two types of a side with two types. -/
example (v u : Fin 2 → ℝ) : chordSlope v u 0 = (u 1 - u 0) / (v 1 - v 0) := by
  simp [chordSlope, ext]

/-- Sanity check: the net share of the mixture is the weighted sum of the net shares. -/
example (v X u : Fin 2 → ℝ) (t : ℝ) :
    bridgeSlope v X u t = rowWeight v X u t 0 * X 0 + rowWeight v X u t 1 * X 1 := by
  simp [bridgeSlope, Fin.sum_univ_two]

end FinPartnership

end Auctions
