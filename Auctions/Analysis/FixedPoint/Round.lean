/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rounded shifts, divisions and products of natural numbers

The natural-number primitives of the fixed-point interval arithmetic of this folder: division by a
power of two and by a positive number rounded up, the maximum, and the product of two numbers
divided by `2 ^ P` rounded down and up. Each is written with direct calls of `Nat.add`, `Nat.mul`,
`Nat.div`, `Nat.shiftLeft`, `Nat.shiftRight` and `Nat.ble`, which the kernel evaluates on binary
numerals in one step, and comes with the one-sided inequality that the soundness proofs use.

## Main statements

* `Auctions.FixedPoint.shr_mul_le`, `Auctions.FixedPoint.le_shrUp_mul`,
  `Auctions.FixedPoint.le_divUp_mul`: the rounding directions.
* `Auctions.FixedPoint.natMax_eq`, `Auctions.FixedPoint.mulFl_le`, `Auctions.FixedPoint.le_mulCl`.
* `Auctions.FixedPoint.shl_one`, `Auctions.FixedPoint.shl_two`: the shifts `1 <<< s = 2 ^ s` and
  `2 <<< s = 2 ^ (s + 1)`, which the later files use to read the scale.
-/

namespace Auctions.FixedPoint

/-- `⌈n / 2 ^ s⌉`. -/
def shrUp (n s : ℕ) : ℕ := Nat.shiftRight (Nat.add n (Nat.sub (Nat.shiftLeft 1 s) 1)) s

/-- `⌈n / d⌉` for `0 < d` (and `0` for `d = 0`). -/
def divUp (n d : ℕ) : ℕ := Nat.div (Nat.add n (Nat.sub d 1)) d

/-- The maximum of two natural numbers, by one comparison. -/
def natMax (m n : ℕ) : ℕ := Bool.casesOn (motive := fun _ => ℕ) (Nat.ble m n) m n

/-- `⌊m * n / 2 ^ P⌋`. -/
def mulFl (m n P : ℕ) : ℕ := Nat.shiftRight (Nat.mul m n) P

/-- `⌈m * n / 2 ^ P⌉`. -/
def mulCl (m n P : ℕ) : ℕ := shrUp (Nat.mul m n) P

theorem shl_one (s : ℕ) : Nat.shiftLeft 1 s = 2 ^ s := by
  rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.one_mul]

theorem shl_two (s : ℕ) : Nat.shiftLeft 2 s = 2 ^ (s + 1) := by
  rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_comm]

/-- Shifting right rounds down. Proof: `Nat.shiftRight_eq_div_pow` and `Nat.div_mul_le_self`. -/
theorem shr_mul_le (n s : ℕ) : Nat.shiftRight n s * 2 ^ s ≤ n := by
  have h := Nat.div_mul_le_self n (2 ^ s)
  rwa [← Nat.shiftRight_eq_div_pow] at h

/-- `shrUp` rounds up. Proof: unfold; `Nat.shiftLeft_eq`, `Nat.shiftRight_eq_div_pow`; with
`d = 2 ^ s > 0`, `n + (d - 1) < ((n + (d - 1)) / d + 1) * d` (`Nat.lt_div_mul_add` or
`Nat.div_add_mod` with `Nat.mod_lt`), then `omega`. -/
theorem le_shrUp_mul (n s : ℕ) : n ≤ shrUp n s * 2 ^ s := by
  have hd : 0 < 2 ^ s := Nat.two_pow_pos s
  unfold shrUp
  rw [shl_one]
  show n ≤ (n + (2 ^ s - 1)) >>> s * 2 ^ s
  rw [Nat.shiftRight_eq_div_pow]
  have h1 := Nat.div_add_mod (n + (2 ^ s - 1)) (2 ^ s)
  have h2 := Nat.mod_lt (n + (2 ^ s - 1)) hd
  rw [Nat.mul_comm] at h1
  omega

/-- `divUp` rounds up. Proof: as for `le_shrUp_mul`, from `Nat.div_add_mod (n + (d - 1)) d` and
`Nat.mod_lt`, then `omega` (or `nlinarith`). -/
theorem le_divUp_mul (n : ℕ) {d : ℕ} (hd : 0 < d) : n ≤ divUp n d * d := by
  unfold divUp
  show n ≤ (n + (d - 1)) / d * d
  have h1 := Nat.div_add_mod (n + (d - 1)) d
  have h2 := Nat.mod_lt (n + (d - 1)) hd
  rw [Nat.mul_comm] at h1
  omega

/-- `natMax` is the maximum. Proof: cases on `Nat.ble m n` (`Nat.ble_eq`, `Nat.not_le`), then
`max_eq_right` or `max_eq_left`. -/
theorem natMax_eq (m n : ℕ) : natMax m n = max m n := by
  unfold natMax
  cases h : Nat.ble m n
  · have : ¬ m ≤ n := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; exact Bool.noConfusion h
    show m = max m n
    exact (max_eq_left (by omega)).symm
  · show n = max m n
    exact (max_eq_right (Nat.le_of_ble_eq_true h)).symm

/-- The product rounded down, over the reals. Proof: `shr_mul_le (m * n) P`, cast with
`Nat.cast_le`, `Nat.cast_mul`, `Nat.cast_pow`. -/
theorem mulFl_le (m n P : ℕ) : (mulFl m n P : ℝ) * 2 ^ P ≤ (m : ℝ) * n := by
  have h := shr_mul_le (m * n) P
  unfold mulFl
  exact_mod_cast h

/-- The product rounded up, over the reals. Proof: `le_shrUp_mul (m * n) P`, cast as in
`mulFl_le`. -/
theorem le_mulCl (m n P : ℕ) : (m : ℝ) * n ≤ (mulCl m n P : ℝ) * 2 ^ P := by
  have h := le_shrUp_mul (m * n) P
  unfold mulCl
  exact_mod_cast h

example : shrUp 5 1 = 3 ∧ shrUp 4 1 = 2 ∧ divUp 7 3 = 3 ∧ divUp 6 3 = 2 ∧ natMax 3 5 = 5 := by
  decide
example : mulFl 3 5 1 = 7 ∧ mulCl 3 5 1 = 8 := by decide

end Auctions.FixedPoint
