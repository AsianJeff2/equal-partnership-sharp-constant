/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Threshold

/-!
# Index bookkeeping for the stretch of a threshold

Elementary facts used by `Positive.lean` and `Negative.lean` to pass between the types
`Fin N` of one side and the natural indices of a stretch:

* `sum_univ_eq_sum_range_add_sum_Ico_add_sum_Ico`: a sum over the types, split at two indices;
* `sum_Ico_ext_eq_one_sub_cum`, `sum_Ico_ext_eq_cum_sub_cum`: the probability of the types above
  an index, and of the types between two indices;
* `sum_Ico_reflect_sub`, `prod_Ico_reflect_sub`: a sum or a product over an interval read
  downwards from an index `n`;
* `ext_pos`, `ext_gap_le_ext_gap_add`: positivity of the probabilities and the step of the gaps
  (the second of the bounds (25)) on natural indices.
-/

namespace Auctions

namespace FinPartnership

variable {N : ℕ} {w M : Fin N → ℝ}

/-- A sum over the types of a sequence on the natural numbers, split at `a ≤ b ≤ N`. -/
theorem sum_univ_eq_sum_range_add_sum_Ico_add_sum_Ico (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (hbN : b ≤ N) :
    ∑ i : Fin N, f i =
      ∑ h ∈ Finset.range a, f h + ∑ h ∈ Finset.Ico a b, f h + ∑ h ∈ Finset.Ico b N, f h := by
  rw [Fin.sum_univ_eq_sum_range f N, Finset.range_eq_Ico, Finset.range_eq_Ico,
    Finset.sum_Ico_consecutive f (Nat.zero_le a) hab,
    Finset.sum_Ico_consecutive f (Nat.zero_le b) hbN]

/-- The probabilities of the types above `j` add up to `1 - cum w j`. -/
theorem sum_Ico_ext_eq_one_sub_cum (w : Fin N → ℝ) (hw1 : ∑ i, w i = 1) (j : Fin N) :
    ∑ h ∈ Finset.Ico ((j : ℕ) + 1) N, ext w h = 1 - cum w j := by
  have h := Finset.sum_Ico_consecutive (ext w) (Nat.zero_le ((j : ℕ) + 1))
    (Nat.succ_le_of_lt j.2)
  rw [← Finset.range_eq_Ico, ← cum_eq_sum_range, ← Finset.range_eq_Ico, ← sum_eq_sum_range_ext,
    hw1] at h
  linarith

/-- The probabilities of the types in `(i, j]` add up to `cum w j - cum w i`. -/
theorem sum_Ico_ext_eq_cum_sub_cum (w : Fin N → ℝ) {i j : Fin N} (hij : i ≤ j) :
    ∑ h ∈ Finset.Ico ((i : ℕ) + 1) (j + 1), ext w h = cum w j - cum w i := by
  have hij' : (i : ℕ) + 1 ≤ (j : ℕ) + 1 := Nat.succ_le_succ hij
  have h := Finset.sum_Ico_consecutive (ext w) (Nat.zero_le ((i : ℕ) + 1)) hij'
  rw [← Finset.range_eq_Ico, ← cum_eq_sum_range, ← Finset.range_eq_Ico, ← cum_eq_sum_range] at h
  linarith

/-- A sum over `[n - i, n - j)` read downwards from `n` is the sum over `(j, i]`. -/
theorem sum_Ico_reflect_sub (f : ℕ → ℝ) {j i n : ℕ} (hji : j ≤ i) (hin : i ≤ n) :
    ∑ l ∈ Finset.Ico (n - i) (n - j), f (n - l) = ∑ h ∈ Finset.Ico (j + 1) (i + 1), f h := by
  rw [Finset.sum_Ico_reflect f (n - i) (by omega : n - j ≤ n + 1)]
  congr 2 <;> omega

/-- A product over `[n - i, n - j)` read downwards from `n` is the product over `(j, i]`. -/
theorem prod_Ico_reflect_sub (f : ℕ → ℝ) {j i n : ℕ} (hji : j ≤ i) (hin : i ≤ n) :
    ∏ l ∈ Finset.Ico (n - i) (n - j), f (n - l) = ∏ h ∈ Finset.Ico (j + 1) (i + 1), f h := by
  rw [Finset.prod_Ico_reflect f (n - i) (by omega : n - j ≤ n + 1)]
  congr 2 <;> omega

/-- Positive probabilities, on natural indices. -/
theorem ext_pos (hw : ∀ i, 0 < w i) {h : ℕ} (hh : h < N) : 0 < ext w h := by
  rw [ext_of_lt w hh]
  exact hw _

/-- The gap decreases by at most the probability of the next type, on natural indices. -/
theorem ext_gap_le_ext_gap_add (hM : M ∈ anchors N) {h : ℕ} (hh : h + 1 < N) :
    ext (gap w M) h ≤ ext (gap w M) (h + 1) + ext w (h + 1) := by
  rw [ext_of_lt _ (Nat.lt_of_succ_lt hh), ext_of_lt _ hh, ext_of_lt _ hh]
  exact gap_le_gap_add hM rfl

/-! ### Sanity checks -/

/-- With `i = n` and `j = 0` the reflected sum is the sum over `[1, n]`. -/
example (f : ℕ → ℝ) (n : ℕ) :
    ∑ l ∈ Finset.Ico 0 n, f (n - l) = ∑ h ∈ Finset.Ico 1 (n + 1), f h := by
  simpa using sum_Ico_reflect_sub f (Nat.zero_le n) le_rfl

/-- The probabilities above the last type add up to zero. -/
example (w : Fin (N + 1) → ℝ) (hw1 : ∑ i, w i = 1) : cum w (Fin.last N) = 1 := by
  have h := sum_Ico_ext_eq_one_sub_cum w hw1 (Fin.last N)
  simp at h
  linarith

end FinPartnership

end Auctions
