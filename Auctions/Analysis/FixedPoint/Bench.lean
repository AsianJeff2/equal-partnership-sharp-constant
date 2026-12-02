/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.FixedPoint.Pow

/-!
# Kernel evaluation of the fixed-point interval arithmetic: measurements

Examples only. Each example encloses `exp 1`, `log 2` or `(11 / 13) ^ (1 / 13)` between two
decimal fractions that differ by one unit of the last digit, to 12 digits at `P = 48`, to 17
digits at `P = 64` and to 30 digits at `P = 110`. Every interval computation and every
comparison of integers is an evaluation by the kernel (`decide +kernel`): the range and
positivity conditions of the soundness theorems, the positivity of the denominators and the
comparison of the integer endpoints with the decimal fractions. The only other step rewrites
the casts of the numerals (`simp only` with cast lemmas).
-/

namespace Auctions.FixedPoint.Ivl

/-- `exp 1` to 12 digits, `P = 48`. -/
example : (2718281828459 : ℝ) / 10 ^ 12 ≤ Real.exp 1 ∧
    Real.exp 1 ≤ 2718281828460 / 10 ^ 12 := by
  have h := exp_sound (P := 48) (ofRat_sound 1) (by decide +kernel) (by decide +kernel)
  have h1 := le_of_ratLeB (n := 2718281828459) (d := 10 ^ 12) h
    (by decide +kernel) (by decide +kernel)
  have h2 := le_of_leRatB (n := 2718281828460) (d := 10 ^ 12) h
    (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_one] at h1 h2
  exact ⟨h1, h2⟩

/-- `exp 1` to 17 digits, `P = 64`. -/
example : (271828182845904523 : ℝ) / 10 ^ 17 ≤ Real.exp 1 ∧
    Real.exp 1 ≤ 271828182845904524 / 10 ^ 17 := by
  have h := exp_sound (P := 64) (ofRat_sound 1) (by decide +kernel) (by decide +kernel)
  have h1 := le_of_ratLeB (n := 271828182845904523) (d := 10 ^ 17) h
    (by decide +kernel) (by decide +kernel)
  have h2 := le_of_leRatB (n := 271828182845904524) (d := 10 ^ 17) h
    (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_one] at h1 h2
  exact ⟨h1, h2⟩

/-- `exp 1` to 30 digits, `P = 110`. -/
example : (2718281828459045235360287471352 : ℝ) / 10 ^ 30 ≤ Real.exp 1 ∧
    Real.exp 1 ≤ 2718281828459045235360287471353 / 10 ^ 30 := by
  have h := exp_sound (P := 110) (ofRat_sound 1) (by decide +kernel) (by decide +kernel)
  have h1 := le_of_ratLeB (n := 2718281828459045235360287471352) (d := 10 ^ 30) h
    (by decide +kernel) (by decide +kernel)
  have h2 := le_of_leRatB (n := 2718281828459045235360287471353) (d := 10 ^ 30) h
    (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_one] at h1 h2
  exact ⟨h1, h2⟩

/-- `log 2` to 12 digits, `P = 48`. -/
example : (693147180559 : ℝ) / 10 ^ 12 ≤ Real.log 2 ∧
    Real.log 2 ≤ 693147180560 / 10 ^ 12 := by
  have h := log_sound (P := 48) (ofRat_sound 2) (by decide +kernel)
  have h1 := le_of_ratLeB (n := 693147180559) (d := 10 ^ 12) h
    (by decide +kernel) (by decide +kernel)
  have h2 := le_of_leRatB (n := 693147180560) (d := 10 ^ 12) h
    (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_ofNat] at h1 h2
  exact ⟨h1, h2⟩

/-- `log 2` to 17 digits, `P = 64`. -/
example : (69314718055994530 : ℝ) / 10 ^ 17 ≤ Real.log 2 ∧
    Real.log 2 ≤ 69314718055994531 / 10 ^ 17 := by
  have h := log_sound (P := 64) (ofRat_sound 2) (by decide +kernel)
  have h1 := le_of_ratLeB (n := 69314718055994530) (d := 10 ^ 17) h
    (by decide +kernel) (by decide +kernel)
  have h2 := le_of_leRatB (n := 69314718055994531) (d := 10 ^ 17) h
    (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_ofNat] at h1 h2
  exact ⟨h1, h2⟩

/-- `log 2` to 30 digits, `P = 110`. -/
example : (693147180559945309417232121458 : ℝ) / 10 ^ 30 ≤ Real.log 2 ∧
    Real.log 2 ≤ 693147180559945309417232121459 / 10 ^ 30 := by
  have h := log_sound (P := 110) (ofRat_sound 2) (by decide +kernel)
  have h1 := le_of_ratLeB (n := 693147180559945309417232121458) (d := 10 ^ 30) h
    (by decide +kernel) (by decide +kernel)
  have h2 := le_of_leRatB (n := 693147180559945309417232121459) (d := 10 ^ 30) h
    (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_ofNat] at h1 h2
  exact ⟨h1, h2⟩

/-- `(11 / 13) ^ (1 / 13)` to 12 digits, `P = 48`. -/
example : (987231898552 : ℝ) / 10 ^ 12 ≤ (11 / 13 : ℝ) ^ (1 / 13 : ℝ) ∧
    (11 / 13 : ℝ) ^ (1 / 13 : ℝ) ≤ 987231898553 / 10 ^ 12 := by
  have h := pow_sound (P := 48) (ofRat_sound (11 / 13)) (ofRat_sound (1 / 13))
    (by decide +kernel) (by decide +kernel)
  have h1 := le_of_ratLeB (n := 987231898552) (d := 10 ^ 12) h
    (by decide +kernel) (by decide +kernel)
  have h2 := le_of_leRatB (n := 987231898553) (d := 10 ^ 12) h
    (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_one] at h1 h2
  exact ⟨h1, h2⟩

/-- `(11 / 13) ^ (1 / 13)` to 17 digits, `P = 64`. -/
example : (98723189855268424 : ℝ) / 10 ^ 17 ≤ (11 / 13 : ℝ) ^ (1 / 13 : ℝ) ∧
    (11 / 13 : ℝ) ^ (1 / 13 : ℝ) ≤ 98723189855268425 / 10 ^ 17 := by
  have h := pow_sound (P := 64) (ofRat_sound (11 / 13)) (ofRat_sound (1 / 13))
    (by decide +kernel) (by decide +kernel)
  have h1 := le_of_ratLeB (n := 98723189855268424) (d := 10 ^ 17) h
    (by decide +kernel) (by decide +kernel)
  have h2 := le_of_leRatB (n := 98723189855268425) (d := 10 ^ 17) h
    (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_one] at h1 h2
  exact ⟨h1, h2⟩

/-- `(11 / 13) ^ (1 / 13)` to 30 digits, `P = 110`. -/
example : (987231898552684245125841365079 : ℝ) / 10 ^ 30 ≤ (11 / 13 : ℝ) ^ (1 / 13 : ℝ) ∧
    (11 / 13 : ℝ) ^ (1 / 13 : ℝ) ≤ 987231898552684245125841365080 / 10 ^ 30 := by
  have h := pow_sound (P := 110) (ofRat_sound (11 / 13)) (ofRat_sound (1 / 13))
    (by decide +kernel) (by decide +kernel)
  have h1 := le_of_ratLeB (n := 987231898552684245125841365079) (d := 10 ^ 30) h
    (by decide +kernel) (by decide +kernel)
  have h2 := le_of_leRatB (n := 987231898552684245125841365080) (d := 10 ^ 30) h
    (by decide +kernel) (by decide +kernel)
  simp only [Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat,
    Rat.cast_one] at h1 h2
  exact ⟨h1, h2⟩

end Auctions.FixedPoint.Ivl
