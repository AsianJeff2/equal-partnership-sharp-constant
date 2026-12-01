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
`Nat.zero_le` (`Fin.lt_def`, `omega`).  Rewrite each `if` with `if_neg`, `if_pos`. -/
theorem rowWeight_atom {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) (j i : Fin N) :
    rowWeight v X u (v j) i = if i = j then 1 else 0 := by
  sorry

/-- Strictly between the types `h` and `h + 1` the row weight is `1 - mixWeight v X u h` on
`h`, `mixWeight v X u h` on `h + 1` and `0` elsewhere.

Proof sketch.  Unfold `rowWeight`.  From `h1`, `h2` and `hv` (`ext_lt_apply_iff`,
`apply_lt_ext_iff`, `ext_of_lt`): `v i < t → (i : ℕ) ≤ h` and `t < v i → h + 1 ≤ (i : ℕ)`; so
`t ≠ v i`, the second condition holds exactly when `(i : ℕ) = h`, the third exactly when
`(i : ℕ) = h + 1` (then `(i : ℕ) - 1 = h`), and the last two fail (`t < v i` with `(i : ℕ) = 0`,
and `v i < t` with `(i : ℕ) + 1 = N`, are impossible).  Split on `(i : ℕ) = h` and
`(i : ℕ) = h + 1` and simplify. -/
theorem rowWeight_gap {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) {h : ℕ}
    (hh : h + 1 < N) {t : ℝ} (h1 : ext v h < t) (h2 : t < ext v (h + 1)) (i : Fin N) :
    rowWeight v X u t i =
      if (i : ℕ) = h then 1 - mixWeight v X u h
      else if (i : ℕ) = h + 1 then mixWeight v X u h else 0 := by
  sorry

/-- Below the lowest type the row weight is `1` on the lowest type if its net share is
nonpositive, and `0` otherwise.

Proof sketch.  Unfold `rowWeight`.  Every type has `t < v i` (`ht`, `ext_of_lt v hN`,
`hv.monotone`, `Fin.zero_le`-style bound `⟨0, hN⟩ ≤ i`), so the conditions `t = v i`,
`v i < t` (twice) and `ext v (i - 1) < t` (for `0 < (i : ℕ)`, `ext_of_lt`) fail, and the fourth
condition reduces to `(i : ℕ) = 0 ∧ X i ≤ 0`. -/
theorem rowWeight_below {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) (hN : 0 < N)
    {t : ℝ} (ht : t < ext v 0) (i : Fin N) :
    rowWeight v X u t i = if (i : ℕ) = 0 ∧ X i ≤ 0 then 1 else 0 := by
  sorry

/-- Above the highest type the row weight is `1` on the highest type if its net share is
nonnegative, and `0` otherwise.

Proof sketch.  As `rowWeight_below`: every type has `v i < t` (`ht`,
`ext_of_lt v (Nat.sub_lt hN one_pos)`, `hv.monotone`, `(i : ℕ) ≤ N - 1`), so the conditions
`t = v i`, `t < v i` (twice) and `t < ext v (i + 1)` (for `(i : ℕ) + 1 < N`) fail, and the fifth
condition reduces to `(i : ℕ) + 1 = N ∧ 0 ≤ X i`. -/
theorem rowWeight_above {v : Fin N → ℝ} (hv : StrictMono v) (X u : Fin N → ℝ) (hN : 0 < N)
    {t : ℝ} (ht : ext v (N - 1) < t) (i : Fin N) :
    rowWeight v X u t i = if (i : ℕ) + 1 = N ∧ 0 ≤ X i then 1 else 0 := by
  sorry

/-! ### Weighted sums -/

/-- At a type the weighted sum is the value at that type.

Proof sketch.  `simp_rw [rowWeight_atom hv X u j, ite_mul, one_mul, zero_mul]`, then
`Finset.sum_ite_eq'` and `Finset.mem_univ`. -/
theorem sum_rowWeight_mul_atom {v : Fin N → ℝ} (hv : StrictMono v) (X u f : Fin N → ℝ)
    (j : Fin N) : ∑ i, rowWeight v X u (v j) i * f i = f j := by
  sorry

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
  sorry

/-- Below the lowest type the weighted sum is the value at the lowest type if its net share is
nonpositive, and `0` otherwise.

Proof sketch.  Rewrite with `rowWeight_below hv X u hN ht`.  With `a := ⟨0, hN⟩`, the condition
`(i : ℕ) = 0 ∧ X i ≤ 0` is `i = a ∧ X a ≤ 0` (`Fin.ext_iff`), and `ext X 0 = X a`,
`ext f 0 = f a` (`ext_of_lt`).  Split on `X a ≤ 0`: the sum is `∑ i, if i = a then f i else 0`
(`Finset.sum_ite_eq'`) or a sum of zeros. -/
theorem sum_rowWeight_mul_below {v : Fin N → ℝ} (hv : StrictMono v) (X u f : Fin N → ℝ)
    (hN : 0 < N) {t : ℝ} (ht : t < ext v 0) :
    ∑ i, rowWeight v X u t i * f i = if ext X 0 ≤ 0 then ext f 0 else 0 := by
  sorry

/-- Above the highest type the weighted sum is the value at the highest type if its net share
is nonnegative, and `0` otherwise.

Proof sketch.  As `sum_rowWeight_mul_below`, with `rowWeight_above hv X u hN ht` and
`a := ⟨N - 1, Nat.sub_lt hN one_pos⟩`: `(i : ℕ) + 1 = N ↔ i = a` (`Fin.ext_iff`, `omega`). -/
theorem sum_rowWeight_mul_above {v : Fin N → ℝ} (hv : StrictMono v) (X u f : Fin N → ℝ)
    (hN : 0 < N) {t : ℝ} (ht : ext v (N - 1) < t) :
    ∑ i, rowWeight v X u t i * f i = if 0 ≤ ext X (N - 1) then ext f (N - 1) else 0 := by
  sorry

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
