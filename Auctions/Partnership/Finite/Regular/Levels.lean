/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Interval.Finset.Fin

/-!
# Level indicators of a finite sequence

For a sequence `f : Fin N → ℝ` and a level `t`, `level f t` is the indicator of the types with
`t < f i`.  For two numbers `x`, `y`, `levelDiff x y t` is the difference of the indicators of
`t < x` and of `t < y`; it is `1` for `y ≤ t < x`, `-1` for `x ≤ t < y` and `0` otherwise.

* `level_eq_one_or_eq_indicator`: for a nondecreasing `f` the level indicator is the constant
  `1` or the indicator of the types above some `j`.
* `sum_abs_level_sub`: for two sequences and probabilities `p`, `q`, the expected distance
  between the level indicators at the same level is `A * (1 - B) + B * (1 - A)`, where `A` and
  `B` are the probabilities of the two level sets.
* `mulVec_sub_mulVec`: for matrices with row sums one, a difference of two matrix-vector
  products is a double sum of differences of entries.

This file contains no integration; the integrals over the level are in
`Auctions.Partnership.Finite.Regular.LevelIntegral`.
-/

namespace Auctions

namespace FinPartnership

variable {N n m : ℕ}

/-- The indicator of the types whose value of `f` is above the level `t`. -/
noncomputable def level (f : Fin N → ℝ) (t : ℝ) (i : Fin N) : ℝ :=
  if t < f i then 1 else 0

/-- The difference of the indicators of `t < x` and of `t < y`. -/
noncomputable def levelDiff (x y t : ℝ) : ℝ :=
  (if t < x then 1 else 0) - (if t < y then 1 else 0)

theorem level_sub_level (f : Fin n → ℝ) (g : Fin m → ℝ) (t : ℝ) (i : Fin n) (j : Fin m) :
    level f t i - level g t j = levelDiff (f i) (g j) t :=
  rfl

theorem levelDiff_swap (x y t : ℝ) : levelDiff x y t = -levelDiff y x t := by
  unfold levelDiff
  ring

/-- A level indicator takes the values `0` and `1`. -/
theorem level_eq_zero_or_one (f : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    level f t i = 0 ∨ level f t i = 1 := by
  unfold level
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- For `y ≤ x` the difference of the indicators is the indicator of `y ≤ t < x`. -/
theorem levelDiff_of_le {x y : ℝ} (hyx : y ≤ x) (t : ℝ) :
    levelDiff x y t = if y ≤ t ∧ t < x then 1 else 0 := by
  unfold levelDiff
  by_cases h1 : t < y
  · have h2 : t < x := lt_of_lt_of_le h1 hyx
    simp [h1, h2, not_le.2 h1]
  · by_cases h2 : t < x
    · simp [h1, h2, not_lt.1 h1]
    · simp [h1, h2]

/-- The level indicator of a nondecreasing sequence is the constant `1` (the level is below
every value) or the indicator of the types above some type `j` (the last type whose value is at
most the level; for the last type of all this is the constant `0`).

Proof sketch.  If `t < f i` for every `i`, the first case holds (`funext`, unfold `level`).
Otherwise the finite set `Finset.univ.filter fun i => f i ≤ t` is nonempty; let `j` be its
greatest element (`Finset.max'`, `Finset.max'_mem`, `Finset.le_max'`).  For `j < i` the type
`i` is not in the set, so `t < f i`; for `i ≤ j`, `f i ≤ f j ≤ t` by monotonicity, so
`¬ t < f i`. -/
theorem level_eq_one_or_eq_indicator {f : Fin N → ℝ} (hf : Monotone f) (t : ℝ) :
    level f t = (fun _ => 1) ∨ ∃ j : Fin N, level f t = fun i => if j < i then 1 else 0 := by
  classical
  by_cases h : ∀ i, t < f i
  · left
    funext i
    simp [level, h i]
  · right
    push Not at h
    obtain ⟨i₀, hi₀⟩ := h
    set S := Finset.univ.filter fun i => f i ≤ t
    have hS : S.Nonempty := ⟨i₀, by simp [S, hi₀]⟩
    have hj : f (S.max' hS) ≤ t := by
      have hmem := S.max'_mem hS
      simpa [S] using hmem
    refine ⟨S.max' hS, ?_⟩
    funext i
    by_cases hij : S.max' hS < i
    · have hti : t < f i := by
        by_contra hc
        have hle := S.le_max' i (by simp [S, not_lt.1 hc])
        exact absurd hij (not_lt.2 hle)
      simp [level, hti, hij]
    · have hti : ¬ t < f i := not_lt.2 ((hf (not_lt.1 hij)).trans hj)
      simp [level, hti, hij]

/-- For probabilities `p`, `q` the expected distance between two level indicators at the same
level is `A * (1 - B) + B * (1 - A)`, where `A` and `B` are the probabilities of the two level
sets.

Proof sketch.  For numbers `u, u' ∈ {0, 1}` (`level_eq_zero_or_one`),
`|u - u'| = u * (1 - u') + u' * (1 - u)`.  Rewrite every term, then
`∑ i, ∑ j, p i * q j * (u i * (1 - u' j) + u' j * (1 - u i))` factors
(`Finset.sum_add_distrib`, `Finset.sum_mul_sum` or `Finset.mul_sum` and `Finset.sum_mul`), using
`∑ j, q j * (1 - u' j) = 1 - B` and `∑ i, p i * (1 - u i) = 1 - A` (`mul_sub`,
`Finset.sum_sub_distrib`, `hq1`, `hp1`). -/
theorem sum_abs_level_sub {p : Fin n → ℝ} {q : Fin m → ℝ} (hp1 : ∑ i, p i = 1)
    (hq1 : ∑ j, q j = 1) (f : Fin n → ℝ) (g : Fin m → ℝ) (t : ℝ) :
    ∑ i, ∑ j, p i * q j * |level f t i - level g t j| =
      (∑ i, p i * level f t i) * (1 - ∑ j, q j * level g t j) +
        (∑ j, q j * level g t j) * (1 - ∑ i, p i * level f t i) := by
  have key : ∀ i j, |level f t i - level g t j| =
      level f t i * (1 - level g t j) + level g t j * (1 - level f t i) := by
    intro i j
    rcases level_eq_zero_or_one f t i with h1 | h1 <;>
      rcases level_eq_zero_or_one g t j with h2 | h2 <;> simp [h1, h2]
  have hA : ∑ i, p i * (1 - level f t i) = 1 - ∑ i, p i * level f t i := by
    simp [mul_sub, Finset.sum_sub_distrib, hp1]
  have hB : ∑ j, q j * (1 - level g t j) = 1 - ∑ j, q j * level g t j := by
    simp [mul_sub, Finset.sum_sub_distrib, hq1]
  rw [← hA, ← hB, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ) (f := fun j i => q j * level g t j * (p i * (1 - level f t i))),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [key]
  ring

/-- For matrices with row sums one, the difference of an entry of `K₀ f` and an entry of
`K₁ g` is the double sum of the differences `f l - g l'` with the weights `K₀ i l * K₁ j l'`.

Proof sketch.  `mul_sub`, `Finset.sum_sub_distrib`; in the first double sum
`∑ l, ∑ l', K₀ i l * K₁ j l' * f l = ∑ l, K₀ i l * f l * ∑ l', K₁ j l'` (`Finset.mul_sum`,
`mul_right_comm`), which is `K₀.mulVec f i` by `hK₁ j` (`Matrix.mulVec`, `dotProduct`); in the
second one exchange the sums (`Finset.sum_comm`) and use `hK₀ i`. -/
theorem mulVec_sub_mulVec {K₀ : Matrix (Fin n) (Fin n) ℝ} {K₁ : Matrix (Fin m) (Fin m) ℝ}
    (hK₀ : ∀ i, ∑ l, K₀ i l = 1) (hK₁ : ∀ j, ∑ l, K₁ j l = 1) (f : Fin n → ℝ) (g : Fin m → ℝ)
    (i : Fin n) (j : Fin m) :
    K₀.mulVec f i - K₁.mulVec g j = ∑ l, ∑ l', K₀ i l * K₁ j l' * (f l - g l') := by
  simp only [mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ l, ∑ l', K₀ i l * K₁ j l' * f l = K₀.mulVec f i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hK₁ j, mul_one]
  have h2 : ∑ l, ∑ l', K₀ i l * K₁ j l' * g l' = K₁.mulVec g j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, hK₀ i, one_mul]
  rw [h1, h2]

/-! ### Sanity checks -/

/-- Below every value the level indicator is `1`, and at or above a value it is `0`. -/
example (f : Fin N → ℝ) (t : ℝ) (i : Fin N) :
    (t < f i → level f t i = 1) ∧ (f i ≤ t → level f t i = 0) := by
  constructor
  · intro h
    simp [level, h]
  · intro h
    simp [level, not_lt.2 h]

/-- The difference of the indicators at a level between `y` and `x`. -/
example : levelDiff 3 1 2 = 1 ∧ levelDiff 1 3 2 = -1 ∧ levelDiff 1 3 5 = 0 := by
  have h1 : (2 : ℝ) < 3 := by norm_num
  have h2 : ¬ (2 : ℝ) < 1 := by norm_num
  have h3 : ¬ (5 : ℝ) < 1 := by norm_num
  have h4 : ¬ (5 : ℝ) < 3 := by norm_num
  simp [levelDiff, h1, h2, h3, h4]

/-- With one type and `K = 1` the identity of `mulVec_sub_mulVec` reads `f 0 - g 0`. -/
example (f g : Fin 1 → ℝ) :
    (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec f 0 - (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec g 0 =
      f 0 - g 0 := by
  simp

end FinPartnership

end Auctions
