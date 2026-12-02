/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.FixedPoint.Round

/-!
# Integer operations by case analysis on the sign

Addition, negation and comparison of integers written with `Int.casesOn` and natural-number
primitives. They agree with `+`, `-`, `≤` and `< 0` of `ℤ` (the statements below); they exist only
because the kernel evaluates them in about a third of the reduction steps of the library
operations, which matters for certificates checked by `decide +kernel`.

## Main statements

* `Auctions.FixedPoint.negOf_eq`, `Auctions.FixedPoint.subNat_eq`, `Auctions.FixedPoint.iadd_eq`,
  `Auctions.FixedPoint.ineg_eq`, `Auctions.FixedPoint.intLe_iff`,
  `Auctions.FixedPoint.intNeg_iff`, `Auctions.FixedPoint.natOf_eq`.
-/

namespace Auctions.FixedPoint

/-- `-n` as an integer. -/
def negOf (n : ℕ) : ℤ :=
  Nat.casesOn (motive := fun _ => ℤ) n (Int.ofNat 0) (fun m => Int.negSucc m)

/-- `m - n` as an integer. -/
def subNat (m n : ℕ) : ℤ :=
  Bool.casesOn (motive := fun _ => ℤ) (Nat.ble n m) (negOf (Nat.sub n m)) (Int.ofNat (Nat.sub m n))

/-- Addition of integers. -/
def iadd (x y : ℤ) : ℤ :=
  Int.casesOn (motive := fun _ => ℤ) x
    (fun m => Int.casesOn (motive := fun _ => ℤ) y (fun n => Int.ofNat (Nat.add m n))
      (fun n => subNat m (Nat.succ n)))
    (fun m => Int.casesOn (motive := fun _ => ℤ) y (fun n => subNat n (Nat.succ m))
      (fun n => Int.negSucc (Nat.succ (Nat.add m n))))

/-- Negation of integers. -/
def ineg (x : ℤ) : ℤ :=
  Int.casesOn (motive := fun _ => ℤ) x (fun m => negOf m) (fun m => Int.ofNat (Nat.succ m))

/-- The test `x ≤ y`. -/
def intLe (x y : ℤ) : Bool :=
  Int.casesOn (motive := fun _ => Bool) x
    (fun m => Int.casesOn (motive := fun _ => Bool) y (fun n => Nat.ble m n) (fun _ => false))
    (fun m => Int.casesOn (motive := fun _ => Bool) y (fun _ => true) (fun n => Nat.ble n m))

/-- The test `x < 0`. -/
def intNeg (x : ℤ) : Bool :=
  Int.casesOn (motive := fun _ => Bool) x (fun _ => false) (fun _ => true)

/-- The natural number `max x 0`. -/
def natOf (x : ℤ) : ℕ := Int.casesOn (motive := fun _ => ℕ) x (fun n => n) (fun _ => 0)

/-- Proof: cases on `n`; `rfl` for `0`, `Int.negSucc_eq` (or `Int.negSucc_coe`) for `m + 1`. -/
theorem negOf_eq (n : ℕ) : negOf n = -(n : ℤ) := by
  cases n with
  | zero => rfl
  | succ m => show Int.negSucc m = _; rw [Int.negSucc_eq]; push_cast; ring

/-- Proof: cases on `Nat.ble n m` (`Nat.ble_eq`); in each case `negOf_eq`, `Int.ofNat_eq_coe` and
`omega` (with `Nat.cast_sub` or `Int.ofNat_sub`). -/
theorem subNat_eq (m n : ℕ) : subNat m n = (m : ℤ) - n := by
  unfold subNat
  cases h : Nat.ble n m
  · have h' : ¬ n ≤ m := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; cases h
    show negOf (n - m) = _
    rw [negOf_eq]; omega
  · have h' : n ≤ m := Nat.le_of_ble_eq_true h
    show ((m - n : ℕ) : ℤ) = _
    omega

/-- Proof: cases on `x` and `y`; the four cases reduce by `rfl` to `Int.ofNat (m + n)`,
`subNat m (n + 1)`, `subNat n (m + 1)`, `Int.negSucc (m + n + 1)`; then `subNat_eq`,
`Int.negSucc_eq` and `omega`. -/
theorem iadd_eq (x y : ℤ) : iadd x y = x + y := by
  cases x with
  | ofNat m => cases y with
    | ofNat n => show ((m + n : ℕ) : ℤ) = _; simp
    | negSucc n => show subNat m (n + 1) = _; rw [subNat_eq, Int.negSucc_eq]; simp; omega
  | negSucc m => cases y with
    | ofNat n => show subNat n (m + 1) = _; rw [subNat_eq, Int.negSucc_eq]; simp; omega
    | negSucc n => show Int.negSucc (m + n + 1) = _; simp only [Int.negSucc_eq]; push_cast; ring

/-- Proof: cases on `x`; `negOf_eq` for `Int.ofNat m`; `Int.negSucc_eq` and `omega` for
`Int.negSucc m`. -/
theorem ineg_eq (x : ℤ) : ineg x = -x := by
  cases x with
  | ofNat m => show negOf m = _; rw [negOf_eq]; simp
  | negSucc m => show ((m + 1 : ℕ) : ℤ) = _; rw [Int.negSucc_eq]; push_cast; ring

/-- Proof: cases on `x` and `y`; `Nat.ble_eq`, `Int.ofNat_le`, `Int.negSucc_lt_zero`, `omega`. -/
theorem intLe_iff (x y : ℤ) : intLe x y = true ↔ x ≤ y := by
  cases x with
  | ofNat m => cases y with
    | ofNat n => show Nat.ble m n = true ↔ _; simp [Nat.ble_eq]
    | negSucc n => show false = true ↔ _; simp only [Int.negSucc_eq]; simp; omega
  | negSucc m => cases y with
    | ofNat n => show true = true ↔ _; simp only [Int.negSucc_eq]; simp; omega
    | negSucc n => show Nat.ble n m = true ↔ _; simp only [Int.negSucc_eq, Nat.ble_eq]; omega

/-- Proof: cases on `x`; `Int.negSucc_lt_zero` and `Int.ofNat_nonneg` (or `omega`). -/
theorem intNeg_iff (x : ℤ) : intNeg x = true ↔ x < 0 := by
  cases x with
  | ofNat m => show false = true ↔ _; simp
  | negSucc m => show true = true ↔ _; simp only [Int.negSucc_eq]; simp; omega

theorem natOf_eq (x : ℤ) : natOf x = x.toNat := by
  cases x <;> rfl

example : iadd 5 (-7) = -2 ∧ iadd (-5) 7 = 2 ∧ iadd (-5) (-7) = -12 ∧ ineg 3 = -3 ∧ ineg (-3) = 3 ∧
    ineg 0 = 0 := by decide
example : intLe (-3) 2 = true ∧ intLe 2 (-3) = false ∧ intLe (-3) (-3) = true ∧
    intNeg (-1) = true ∧ intNeg 0 = false ∧ natOf (-4) = 0 ∧ natOf 4 = 4 := by decide

end Auctions.FixedPoint
