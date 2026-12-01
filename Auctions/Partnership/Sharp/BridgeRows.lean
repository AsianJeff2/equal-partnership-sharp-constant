/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Sharp.BridgeWeights

/-!
# The row weights in the four positions of a value

For strictly increasing values `v`, a real number `t` is a type, lies strictly between two
consecutive types, lies below the lowest type or lies above the highest type
(`FinPartnership.exists_position`).  This file evaluates the row weights
`FinPartnership.rowWeight v X u t` in each of the four positions, and the sums
`∑ i, rowWeight v X u t i * f i` for an arbitrary function `f` of the type.

## Main statements

* `FinPartnership.rowWeight_atom`, `FinPartnership.rowWeight_gap`,
  `FinPartnership.rowWeight_below`, `FinPartnership.rowWeight_above`: the weights.
* `FinPartnership.rowWeight_gap_of_le`, `FinPartnership.rowWeight_gap_of_ge`: the two halves of
  `FinPartnership.rowWeight_gap`, for the types up to `h` and from `h + 1` on.
* `FinPartnership.sum_rowWeight_mul_atom`, `FinPartnership.sum_rowWeight_mul_gap`,
  `FinPartnership.sum_rowWeight_mul_below`, `FinPartnership.sum_rowWeight_mul_above`: the
  weighted sums.
-/

open Finset

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-! ### The weights -/

/-- At a type the row weight is `1` on that type and `0` elsewhere.

Proof sketch.  Unfold `rowWeight` at `t = v j`.  First term: `v j = v i ↔ j = i`
(`hv.injective.eq_iff`).  The other four conditions are false: `v i < v j ∧ v j < ext v (i + 1)`
would give `i < j < i + 1` (`hv.lt_iff_lt`, `apply_lt_ext_iff hv`), and
`ext v (i - 1) < v j ∧ v j < v i` would give `i - 1 < j < i` (`ext_lt_apply_iff hv`);
`(i : ℕ) = 0 ∧ v j < v i` and `(i : ℕ) + 1 = N ∧ v i < v j` contradict `j.isLt` and
`Nat.zero_le` (`Fin.lt_def`, `omega`).  Rewrite each `if` with `ite_eq_right`, `ite_eq_left`,
as in `rowWeight_gap_of_le`. -/
theorem rowWeight_atom {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) (j i : Fin N) :
    rowWeight v X u (v j) i = if i = j then 1 else 0 := by
  have c2 : ¬ ((i : ℕ) + 1 < N ∧ v i < v j ∧ v j < ext v ((i : ℕ) + 1)) := by
    rintro ⟨hi1, a, b⟩
    rw [hv.lt_iff_lt, Fin.lt_def] at a
    rw [apply_lt_ext_iff hv hi1] at b
    omega
  have c3 : ¬ (0 < (i : ℕ) ∧ ext v ((i : ℕ) - 1) < v j ∧ v j < v i) := by
    rintro ⟨hi0, a, b⟩
    rw [ext_lt_apply_iff hv (by omega)] at a
    rw [hv.lt_iff_lt, Fin.lt_def] at b
    omega
  have c4 : ¬ ((i : ℕ) = 0 ∧ v j < v i ∧ X i ≤ 0) := by
    rintro ⟨hi0, a, -⟩
    rw [hv.lt_iff_lt, Fin.lt_def] at a
    omega
  have c5 : ¬ ((i : ℕ) + 1 = N ∧ v i < v j ∧ 0 ≤ X i) := by
    rintro ⟨hi0, a, -⟩
    rw [hv.lt_iff_lt, Fin.lt_def] at a
    have := j.isLt
    omega
  rw [rowWeight, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5]
  by_cases e : i = j
  · subst e
    simp
  · rw [ite_eq_right e, ite_eq_right (fun c => e (hv.injective c).symm)]
    ring

/-- Strictly between the types `h` and `h + 1`, the row weight of a type `i` with `i ≤ h` is
`1 - mixWeight v X u h` if `i = h` and `0` otherwise. -/
theorem rowWeight_gap_of_le {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) {h : ℕ}
    (hh : h + 1 < N) {t : ℝ} (h1 : ext v h < t) (h2 : t < ext v (h + 1)) {i : Fin N}
    (hi : (i : ℕ) ≤ h) :
    rowWeight v X u t i = if (i : ℕ) = h then 1 - mixWeight v X u h else 0 := by
  rw [ext_of_lt v (Nat.lt_of_succ_lt hh)] at h1
  have hlt : v i < t := (hv.monotone (Fin.le_def.2 hi)).trans_lt h1
  have c1 : ¬ t = v i := hlt.ne'
  have c3 : ¬ (0 < (i : ℕ) ∧ ext v ((i : ℕ) - 1) < t ∧ t < v i) := fun c => lt_asymm hlt c.2.2
  have c4 : ¬ ((i : ℕ) = 0 ∧ t < v i ∧ X i ≤ 0) := fun c => lt_asymm hlt c.2.1
  have c5 : ¬ ((i : ℕ) + 1 = N ∧ v i < t ∧ 0 ≤ X i) := fun c => by omega
  rw [rowWeight, ite_eq_right c1, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5]
  by_cases e : (i : ℕ) = h
  · have c2 : (i : ℕ) + 1 < N ∧ v i < t ∧ t < ext v ((i : ℕ) + 1) :=
      ⟨by omega, hlt, by rw [e]; exact h2⟩
    rw [ite_eq_left c2, ite_eq_left e, e]
    ring
  · have c2 : ¬ ((i : ℕ) + 1 < N ∧ v i < t ∧ t < ext v ((i : ℕ) + 1)) := by
      rintro ⟨hi1, -, c⟩
      rw [ext_of_lt v hi1] at c
      have hih : (i : ℕ) + 1 ≤ h := by omega
      exact not_le.2 (h1.trans c) (hv.monotone (Fin.mk_le_mk.2 hih))
    rw [ite_eq_right c2, ite_eq_right e]
    ring

/-- Strictly between the types `h` and `h + 1`, the row weight of a type `i` with `h + 1 ≤ i`
is `mixWeight v X u h` if `i = h + 1` and `0` otherwise. -/
theorem rowWeight_gap_of_ge {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) {h : ℕ}
    (hh : h + 1 < N) {t : ℝ} (h1 : ext v h < t) (h2 : t < ext v (h + 1)) {i : Fin N}
    (hi : h + 1 ≤ (i : ℕ)) :
    rowWeight v X u t i = if (i : ℕ) = h + 1 then mixWeight v X u h else 0 := by
  rw [ext_of_lt v hh] at h2
  have hlt : t < v i := h2.trans_le (hv.monotone (Fin.le_def.2 hi))
  have c1 : ¬ t = v i := hlt.ne
  have c2 : ¬ ((i : ℕ) + 1 < N ∧ v i < t ∧ t < ext v ((i : ℕ) + 1)) :=
    fun c => lt_asymm hlt c.2.1
  have c4 : ¬ ((i : ℕ) = 0 ∧ t < v i ∧ X i ≤ 0) := fun c => by omega
  have c5 : ¬ ((i : ℕ) + 1 = N ∧ v i < t ∧ 0 ≤ X i) := fun c => lt_asymm hlt c.2.1
  rw [rowWeight, ite_eq_right c1, ite_eq_right c2, ite_eq_right c4, ite_eq_right c5]
  by_cases e : (i : ℕ) = h + 1
  · have e' : (i : ℕ) - 1 = h := by omega
    have c3 : 0 < (i : ℕ) ∧ ext v ((i : ℕ) - 1) < t ∧ t < v i :=
      ⟨by omega, by rw [e']; exact h1, hlt⟩
    rw [ite_eq_left c3, ite_eq_left e, e']
    ring
  · have c3 : ¬ (0 < (i : ℕ) ∧ ext v ((i : ℕ) - 1) < t ∧ t < v i) := by
      rintro ⟨-, c, -⟩
      have hi1 : (i : ℕ) - 1 < N := by omega
      rw [ext_of_lt v hi1] at c
      have hih : h + 1 ≤ (i : ℕ) - 1 := by omega
      exact not_le.2 (c.trans h2) (hv.monotone (Fin.mk_le_mk.2 hih))
    rw [ite_eq_right c3, ite_eq_right e]
    ring

/-- Strictly between the types `h` and `h + 1` the row weight is `1 - mixWeight v X u h` on
`h`, `mixWeight v X u h` on `h + 1` and `0` elsewhere. -/
theorem rowWeight_gap {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) {h : ℕ}
    (hh : h + 1 < N) {t : ℝ} (h1 : ext v h < t) (h2 : t < ext v (h + 1)) (i : Fin N) :
    rowWeight v X u t i =
      if (i : ℕ) = h then 1 - mixWeight v X u h
      else if (i : ℕ) = h + 1 then mixWeight v X u h else 0 := by
  rcases Nat.lt_or_ge h (i : ℕ) with hi | hi
  · have hne : ¬ (i : ℕ) = h := by omega
    rw [rowWeight_gap_of_ge hv X u hh h1 h2 hi, ite_eq_right hne]
  · have hne : ¬ (i : ℕ) = h + 1 := by omega
    rw [rowWeight_gap_of_le hv X u hh h1 h2 hi, ite_eq_right hne]

/-- Below the lowest type the row weight is `1` on the lowest type if its net share is
nonpositive, and `0` otherwise.

Proof sketch.  Unfold `rowWeight`.  Every type has `t < v i` (`ht`, `ext_of_lt v hN`,
`hv.monotone`, `Fin.zero_le`-style bound `⟨0, hN⟩ ≤ i`), so the conditions `t = v i`,
`v i < t` (twice) and `ext v (i - 1) < t` (for `0 < (i : ℕ)`, `ext_of_lt`) fail, and the fourth
condition reduces to `(i : ℕ) = 0 ∧ X i ≤ 0`. -/
theorem rowWeight_below {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) (hN : 0 < N)
    {t : ℝ} (ht : t < ext v 0) (i : Fin N) :
    rowWeight v X u t i = if (i : ℕ) = 0 ∧ X i ≤ 0 then 1 else 0 := by
  rw [ext_of_lt v hN] at ht
  have hlt : t < v i := ht.trans_le (hv.monotone (Fin.le_def.2 (Nat.zero_le _)))
  have c1 : ¬ t = v i := hlt.ne
  have c2 : ¬ ((i : ℕ) + 1 < N ∧ v i < t ∧ t < ext v ((i : ℕ) + 1)) :=
    fun c => lt_asymm hlt c.2.1
  have c3 : ¬ (0 < (i : ℕ) ∧ ext v ((i : ℕ) - 1) < t ∧ t < v i) := by
    rintro ⟨hi0, c, -⟩
    have hi1 : (i : ℕ) - 1 < N := by omega
    rw [ext_of_lt v hi1] at c
    exact not_le.2 (c.trans ht) (hv.monotone (Fin.le_def.2 (Nat.zero_le _)))
  have c5 : ¬ ((i : ℕ) + 1 = N ∧ v i < t ∧ 0 ≤ X i) := fun c => lt_asymm hlt c.2.1
  rw [rowWeight, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c5]
  simp only [hlt, true_and, zero_add, add_zero]

/-- Above the highest type the row weight is `1` on the highest type if its net share is
nonnegative, and `0` otherwise.

Proof sketch.  As `rowWeight_below`: every type has `v i < t` (`ht`,
`ext_of_lt v (Nat.sub_lt hN one_pos)`, `hv.monotone`, `(i : ℕ) ≤ N - 1`), so the conditions
`t = v i`, `t < v i` (twice) and `t < ext v (i + 1)` (for `(i : ℕ) + 1 < N`) fail, and the fifth
condition reduces to `(i : ℕ) + 1 = N ∧ 0 ≤ X i`. -/
theorem rowWeight_above {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) (hN : 0 < N)
    {t : ℝ} (ht : ext v (N - 1) < t) (i : Fin N) :
    rowWeight v X u t i = if (i : ℕ) + 1 = N ∧ 0 ≤ X i then 1 else 0 := by
  rw [ext_of_lt v (Nat.sub_lt hN one_pos)] at ht
  have hiN := i.isLt
  have hlt : v i < t :=
    (hv.monotone (Fin.le_def.2 (show (i : ℕ) ≤ N - 1 by omega))).trans_lt ht
  have c1 : ¬ t = v i := hlt.ne'
  have c2 : ¬ ((i : ℕ) + 1 < N ∧ v i < t ∧ t < ext v ((i : ℕ) + 1)) := by
    rintro ⟨hi1, -, c⟩
    rw [ext_of_lt v hi1] at c
    exact not_le.2 (ht.trans c) (hv.monotone (Fin.le_def.2 (show (i : ℕ) + 1 ≤ N - 1 by omega)))
  have c3 : ¬ (0 < (i : ℕ) ∧ ext v ((i : ℕ) - 1) < t ∧ t < v i) :=
    fun c => lt_asymm hlt c.2.2
  have c4 : ¬ ((i : ℕ) = 0 ∧ t < v i ∧ X i ≤ 0) := fun c => lt_asymm hlt c.2.1
  rw [rowWeight, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4]
  simp only [hlt, true_and, zero_add]

/-! ### Weighted sums -/

/-- At a type the weighted sum is the value at that type.

Proof sketch.  `simp_rw [rowWeight_atom hv X u j, ite_mul, one_mul, zero_mul]`, then
`Finset.sum_ite_eq'` and `Finset.mem_univ`. -/
theorem sum_rowWeight_mul_atom {v : Fin N → ℝ} (hv : StrictMono v) (X u f : Fin N → ℝ)
    (j : Fin N) : ∑ i, rowWeight v X u (v j) i * f i = f j := by
  simp_rw [rowWeight_atom hv X u j, ite_mul, one_mul, zero_mul]
  simp

/-- Strictly between the types `h` and `h + 1` the weighted sum is the mixture of the values
at the two types.

Proof sketch.  Rewrite with `rowWeight_gap hv X u hh h1 h2`.  With `a := ⟨h, _⟩` and
`b := ⟨h + 1, hh⟩` (two different types), the summand is
`(if i = a then (1 - λ) * f a else 0) + (if i = b then λ * f b else 0)` (split on `i = a`,
`i = b`, using `Fin.ext_iff`); `Finset.sum_add_distrib` and `Finset.sum_ite_eq'` twice, then
`ext_of_lt` for `ext f h`, `ext f (h + 1)`. -/
theorem sum_rowWeight_mul_gap {v : Fin N → ℝ} (hv : StrictMono v) (X u f : Fin N → ℝ) {h : ℕ}
    (hh : h + 1 < N) {t : ℝ} (h1 : ext v h < t) (h2 : t < ext v (h + 1)) :
    ∑ i, rowWeight v X u t i * f i =
      (1 - mixWeight v X u h) * ext f h + mixWeight v X u h * ext f (h + 1) := by
  have ha : h < N := by omega
  rw [ext_of_lt f ha, ext_of_lt f hh]
  have key : ∀ i : Fin N, rowWeight v X u t i * f i =
      (if i = ⟨h, ha⟩ then (1 - mixWeight v X u h) * f ⟨h, ha⟩ else 0) +
        (if i = ⟨h + 1, hh⟩ then mixWeight v X u h * f ⟨h + 1, hh⟩ else 0) := by
    intro i
    rw [rowWeight_gap hv X u hh h1 h2 i]
    by_cases ea : (i : ℕ) = h
    · have e1 : i = ⟨h, ha⟩ := Fin.ext ea
      have e2 : i ≠ ⟨h + 1, hh⟩ := fun c => by
        have := congrArg Fin.val c
        dsimp at this
        omega
      rw [ite_eq_left ea, ite_eq_left e1, ite_eq_right e2, e1]
      ring
    · have e1 : i ≠ ⟨h, ha⟩ := fun c => ea (by rw [c])
      rw [ite_eq_right ea, ite_eq_right e1, zero_add]
      by_cases eb : (i : ℕ) = h + 1
      · have e2 : i = ⟨h + 1, hh⟩ := Fin.ext eb
        rw [ite_eq_left eb, ite_eq_left e2, e2]
      · rw [ite_eq_right eb, ite_eq_right (fun c => eb (by rw [c])), zero_mul]
  rw [Finset.sum_congr rfl (fun i _ => key i), Finset.sum_add_distrib]
  simp

/-- Below the lowest type the weighted sum is the value at the lowest type if its net share is
nonpositive, and `0` otherwise.

Proof sketch.  Rewrite with `rowWeight_below hv X u hN ht`.  With `a := ⟨0, hN⟩`, the condition
`(i : ℕ) = 0 ∧ X i ≤ 0` is `i = a ∧ X a ≤ 0` (`Fin.ext_iff`), and `ext X 0 = X a`,
`ext f 0 = f a` (`ext_of_lt`).  Split on `X a ≤ 0`: the sum is `∑ i, if i = a then f i else 0`
(`Finset.sum_ite_eq'`) or a sum of zeros. -/
theorem sum_rowWeight_mul_below {v : Fin N → ℝ} (hv : StrictMono v) (X u f : Fin N → ℝ)
    (hN : 0 < N) {t : ℝ} (ht : t < ext v 0) :
    ∑ i, rowWeight v X u t i * f i = if ext X 0 ≤ 0 then ext f 0 else 0 := by
  rw [ext_of_lt X hN, ext_of_lt f hN]
  simp_rw [rowWeight_below hv X u hN ht]
  by_cases hx : X ⟨0, hN⟩ ≤ 0
  · rw [ite_eq_left hx]
    have key : ∀ i : Fin N, (if (i : ℕ) = 0 ∧ X i ≤ 0 then (1 : ℝ) else 0) * f i =
        if i = ⟨0, hN⟩ then f ⟨0, hN⟩ else 0 := by
      intro i
      by_cases e : i = ⟨0, hN⟩
      · subst e
        simp [hx]
      · have c : ¬ ((i : ℕ) = 0 ∧ X i ≤ 0) := fun c => e (Fin.ext c.1)
        rw [ite_eq_right c, ite_eq_right e, zero_mul]
    rw [Finset.sum_congr rfl (fun i _ => key i)]
    simp
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun i _ => ?_
    have c : ¬ ((i : ℕ) = 0 ∧ X i ≤ 0) := fun c => hx (by
      have e : i = ⟨0, hN⟩ := Fin.ext c.1
      rw [← e]
      exact c.2)
    rw [ite_eq_right c, zero_mul]

/-- Above the highest type the weighted sum is the value at the highest type if its net share
is nonnegative, and `0` otherwise.

Proof sketch.  As `sum_rowWeight_mul_below`, with `rowWeight_above hv X u hN ht` and
`a := ⟨N - 1, Nat.sub_lt hN one_pos⟩`: `(i : ℕ) + 1 = N ↔ i = a` (`Fin.ext_iff`, `omega`). -/
theorem sum_rowWeight_mul_above {v : Fin N → ℝ} (hv : StrictMono v) (X u f : Fin N → ℝ)
    (hN : 0 < N) {t : ℝ} (ht : ext v (N - 1) < t) :
    ∑ i, rowWeight v X u t i * f i = if 0 ≤ ext X (N - 1) then ext f (N - 1) else 0 := by
  have ha : N - 1 < N := Nat.sub_lt hN one_pos
  rw [ext_of_lt X ha, ext_of_lt f ha]
  simp_rw [rowWeight_above hv X u hN ht]
  have iff : ∀ i : Fin N, (i : ℕ) + 1 = N ↔ i = ⟨N - 1, ha⟩ := fun i => by
    rw [Fin.ext_iff]
    dsimp
    omega
  by_cases hx : 0 ≤ X ⟨N - 1, ha⟩
  · rw [ite_eq_left hx]
    have key : ∀ i : Fin N, (if (i : ℕ) + 1 = N ∧ 0 ≤ X i then (1 : ℝ) else 0) * f i =
        if i = ⟨N - 1, ha⟩ then f ⟨N - 1, ha⟩ else 0 := by
      intro i
      by_cases e : i = ⟨N - 1, ha⟩
      · have c : (i : ℕ) + 1 = N ∧ 0 ≤ X i := ⟨(iff i).2 e, by rw [e]; exact hx⟩
        rw [ite_eq_left c, ite_eq_left e, one_mul, e]
      · have c : ¬ ((i : ℕ) + 1 = N ∧ 0 ≤ X i) := fun c => e ((iff i).1 c.1)
        rw [ite_eq_right c, ite_eq_right e, zero_mul]
    rw [Finset.sum_congr rfl (fun i _ => key i)]
    simp
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun i _ => ?_
    have c : ¬ ((i : ℕ) + 1 = N ∧ 0 ≤ X i) := fun c => hx (by
      rw [← (iff i).1 c.1]
      exact c.2)
    rw [ite_eq_right c, zero_mul]

/-! ### Sanity checks -/

/-- Sanity check: at a type the weights add up to one. -/
example {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) (j : Fin N) :
    ∑ i, rowWeight v X u (v j) i = 1 := by
  simpa using sum_rowWeight_mul_atom hv X u (fun _ => 1) j

/-- Sanity check: strictly between two consecutive types the weights add up to one. -/
example {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) {h : ℕ} (hh : h + 1 < N) {t : ℝ}
    (h1 : ext v h < t) (h2 : t < ext v (h + 1)) : ∑ i, rowWeight v X u t i = 1 := by
  have e := sum_rowWeight_mul_gap hv X u (fun _ => 1) hh h1 h2
  simp only [mul_one] at e
  rw [e, ext_of_lt _ hh, ext_of_lt _ (Nat.lt_of_succ_lt hh)]
  ring

end FinPartnership

end Auctions
