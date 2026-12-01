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
digits at `P = 64` and to 30 digits at `P = 110`. Every numerical step is an evaluation by the
kernel (`decide +kernel`): the range and positivity conditions of the soundness theorems, and
the comparison of the integer endpoints with the decimal fractions.
-/

namespace Auctions.FixedPoint.Ivl

/-- `exp 1` to 12 digits, `P = 48`. -/
example : ((2718281828459 : ℤ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) ≤ Real.exp ((1 : ℚ) : ℝ) ∧
    Real.exp ((1 : ℚ) : ℝ) ≤ ((2718281828460 : ℤ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) :=
  have h := exp_sound (P := 48) (ofRat_sound 1) (by decide +kernel) (by decide +kernel)
  ⟨le_of_ratLeB h (by norm_num) (by decide +kernel),
    le_of_leRatB h (by norm_num) (by decide +kernel)⟩

/-- `exp 1` to 17 digits, `P = 64`. -/
example : ((271828182845904523 : ℤ) : ℝ) / ((10 ^ 17 : ℕ) : ℝ) ≤ Real.exp ((1 : ℚ) : ℝ) ∧
    Real.exp ((1 : ℚ) : ℝ) ≤ ((271828182845904524 : ℤ) : ℝ) / ((10 ^ 17 : ℕ) : ℝ) :=
  have h := exp_sound (P := 64) (ofRat_sound 1) (by decide +kernel) (by decide +kernel)
  ⟨le_of_ratLeB h (by norm_num) (by decide +kernel),
    le_of_leRatB h (by norm_num) (by decide +kernel)⟩

/-- `exp 1` to 30 digits, `P = 110`. -/
example : ((2718281828459045235360287471352 : ℤ) : ℝ) / ((10 ^ 30 : ℕ) : ℝ) ≤
      Real.exp ((1 : ℚ) : ℝ) ∧
    Real.exp ((1 : ℚ) : ℝ) ≤ ((2718281828459045235360287471353 : ℤ) : ℝ) / ((10 ^ 30 : ℕ) : ℝ) :=
  have h := exp_sound (P := 110) (ofRat_sound 1) (by decide +kernel) (by decide +kernel)
  ⟨le_of_ratLeB h (by norm_num) (by decide +kernel),
    le_of_leRatB h (by norm_num) (by decide +kernel)⟩

/-- `log 2` to 12 digits, `P = 48`. -/
example : ((693147180559 : ℤ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) ≤ Real.log ((2 : ℚ) : ℝ) ∧
    Real.log ((2 : ℚ) : ℝ) ≤ ((693147180560 : ℤ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) :=
  have h := log_sound (P := 48) (ofRat_sound 2) (by decide +kernel)
  ⟨le_of_ratLeB h (by norm_num) (by decide +kernel),
    le_of_leRatB h (by norm_num) (by decide +kernel)⟩

/-- `log 2` to 17 digits, `P = 64`. -/
example : ((69314718055994530 : ℤ) : ℝ) / ((10 ^ 17 : ℕ) : ℝ) ≤ Real.log ((2 : ℚ) : ℝ) ∧
    Real.log ((2 : ℚ) : ℝ) ≤ ((69314718055994531 : ℤ) : ℝ) / ((10 ^ 17 : ℕ) : ℝ) :=
  have h := log_sound (P := 64) (ofRat_sound 2) (by decide +kernel)
  ⟨le_of_ratLeB h (by norm_num) (by decide +kernel),
    le_of_leRatB h (by norm_num) (by decide +kernel)⟩

/-- `log 2` to 30 digits, `P = 110`. -/
example : ((693147180559945309417232121458 : ℤ) : ℝ) / ((10 ^ 30 : ℕ) : ℝ) ≤
      Real.log ((2 : ℚ) : ℝ) ∧
    Real.log ((2 : ℚ) : ℝ) ≤ ((693147180559945309417232121459 : ℤ) : ℝ) / ((10 ^ 30 : ℕ) : ℝ) :=
  have h := log_sound (P := 110) (ofRat_sound 2) (by decide +kernel)
  ⟨le_of_ratLeB h (by norm_num) (by decide +kernel),
    le_of_leRatB h (by norm_num) (by decide +kernel)⟩

/-- `(11 / 13) ^ (1 / 13)` to 12 digits, `P = 48`. -/
example : ((987231898552 : ℤ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) ≤
      ((11 / 13 : ℚ) : ℝ) ^ ((1 / 13 : ℚ) : ℝ) ∧
    ((11 / 13 : ℚ) : ℝ) ^ ((1 / 13 : ℚ) : ℝ) ≤ ((987231898553 : ℤ) : ℝ) / ((10 ^ 12 : ℕ) : ℝ) :=
  have h := pow_sound (P := 48) (ofRat_sound (11 / 13)) (ofRat_sound (1 / 13))
    (by decide +kernel) (by decide +kernel)
  ⟨le_of_ratLeB h (by norm_num) (by decide +kernel),
    le_of_leRatB h (by norm_num) (by decide +kernel)⟩

/-- `(11 / 13) ^ (1 / 13)` to 17 digits, `P = 64`. -/
example : ((98723189855268424 : ℤ) : ℝ) / ((10 ^ 17 : ℕ) : ℝ) ≤
      ((11 / 13 : ℚ) : ℝ) ^ ((1 / 13 : ℚ) : ℝ) ∧
    ((11 / 13 : ℚ) : ℝ) ^ ((1 / 13 : ℚ) : ℝ) ≤
      ((98723189855268425 : ℤ) : ℝ) / ((10 ^ 17 : ℕ) : ℝ) :=
  have h := pow_sound (P := 64) (ofRat_sound (11 / 13)) (ofRat_sound (1 / 13))
    (by decide +kernel) (by decide +kernel)
  ⟨le_of_ratLeB h (by norm_num) (by decide +kernel),
    le_of_leRatB h (by norm_num) (by decide +kernel)⟩

/-- `(11 / 13) ^ (1 / 13)` to 30 digits, `P = 110`. -/
example : ((987231898552684245125841365079 : ℤ) : ℝ) / ((10 ^ 30 : ℕ) : ℝ) ≤
      ((11 / 13 : ℚ) : ℝ) ^ ((1 / 13 : ℚ) : ℝ) ∧
    ((11 / 13 : ℚ) : ℝ) ^ ((1 / 13 : ℚ) : ℝ) ≤
      ((987231898552684245125841365080 : ℤ) : ℝ) / ((10 ^ 30 : ℕ) : ℝ) :=
  have h := pow_sound (P := 110) (ofRat_sound (11 / 13)) (ofRat_sound (1 / 13))
    (by decide +kernel) (by decide +kernel)
  ⟨le_of_ratLeB h (by norm_num) (by decide +kernel),
    le_of_leRatB h (by norm_num) (by decide +kernel)⟩

end Auctions.FixedPoint.Ivl
