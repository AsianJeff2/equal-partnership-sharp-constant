/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.FixedPoint.IntOps

/-!
# Rounded shifts and quotients of integers

Division of an integer by `2 ^ s` rounded down and up, and the quotient `x * 2 ^ P / d` by a
natural number rounded down and up, by case analysis on the sign of `x`, with the inequalities
over the reals that the interval operations use.

## Main statements

* `Auctions.FixedPoint.shrDownInt_mul_le`, `Auctions.FixedPoint.le_shrUpInt_mul`.
* `Auctions.FixedPoint.divLo_le`, `Auctions.FixedPoint.le_divHi`.
-/

namespace Auctions.FixedPoint

/-- `⌊x / 2 ^ s⌋`. -/
def shrDownInt (x : ℤ) (s : ℕ) : ℤ :=
  Int.casesOn (motive := fun _ => ℤ) x (fun n => Int.ofNat (Nat.shiftRight n s))
    (fun n => Int.negSucc (Nat.shiftRight n s))

/-- `⌈x / 2 ^ s⌉`. -/
def shrUpInt (x : ℤ) (s : ℕ) : ℤ :=
  Int.casesOn (motive := fun _ => ℤ) x (fun n => Int.ofNat (shrUp n s))
    (fun n => negOf (Nat.shiftRight (Nat.succ n) s))

/-- A lower bound of `x * 2 ^ P / σ` for every real `σ` with `dl ≤ σ ≤ dh`, `0 < dl`: the
quotient by `dh` rounded down if `0 ≤ x`, the quotient by `dl` rounded down if `x < 0`. -/
def divLo (x : ℤ) (P dl dh : ℕ) : ℤ :=
  Int.casesOn (motive := fun _ => ℤ) x (fun m => Int.ofNat (Nat.div (Nat.shiftLeft m P) dh))
    (fun m => negOf (divUp (Nat.shiftLeft (Nat.succ m) P) dl))

/-- An upper bound of `x * 2 ^ P / σ` for every real `σ` with `dl ≤ σ ≤ dh`, `0 < dl`. -/
def divHi (x : ℤ) (P dl dh : ℕ) : ℤ :=
  Int.casesOn (motive := fun _ => ℤ) x (fun m => Int.ofNat (divUp (Nat.shiftLeft m P) dl))
    (fun m => negOf (Nat.div (Nat.shiftLeft (Nat.succ m) P) dh))

/-- Proof: cases on `x`. For `Int.ofNat n`: `shr_mul_le`. For `Int.negSucc n`: the claim is
`-(n / 2 ^ s + 1) * 2 ^ s ≤ -(n + 1)`, that is `n + 1 ≤ (n / 2 ^ s + 1) * 2 ^ s`, from
`Nat.lt_div_mul_add` (or `Nat.div_add_mod`, `Nat.mod_lt`); `Int.negSucc_eq`, `push_cast`. -/
theorem shrDownInt_mul_le (x : ℤ) (s : ℕ) : shrDownInt x s * 2 ^ s ≤ x := by
  sorry

/-- Proof: cases on `x`. For `Int.ofNat n`: `le_shrUp_mul`. For `Int.negSucc n`: `negOf_eq` and
`shr_mul_le (n + 1) s`, since `-(n + 1) ≤ -((n + 1) / 2 ^ s) * 2 ^ s`. -/
theorem le_shrUpInt_mul (x : ℤ) (s : ℕ) : x ≤ shrUpInt x s * 2 ^ s := by
  sorry

/-- Proof: cases on `x`. `Int.ofNat m`: `0 ≤ m ≤ t` and `0 < σ ≤ dh`, so
`⌊m * 2 ^ P / dh⌋ ≤ m * 2 ^ P / dh ≤ t * 2 ^ P / σ` (`Nat.cast_div_le`, `Nat.shiftLeft_eq`,
`div_le_div`). `Int.negSucc m`: with `q = divUp ((m + 1) * 2 ^ P) dl`, `le_divUp_mul` gives
`(m + 1) * 2 ^ P ≤ q * dl ≤ q * σ`, hence `-q ≤ -(m + 1) * 2 ^ P / σ ≤ t * 2 ^ P / σ`
(`negOf_eq`, `le_div_iff₀`). -/
theorem divLo_le {x : ℤ} {P dl dh : ℕ} {t σ : ℝ} (hd : 0 < dl) (hx : (x : ℝ) ≤ t)
    (hl : (dl : ℝ) ≤ σ) (hh : σ ≤ (dh : ℝ)) : (divLo x P dl dh : ℝ) ≤ t * 2 ^ P / σ := by
  sorry

/-- Proof: the mirror image of `divLo_le`: for `Int.ofNat m`, `t ≤ m` and
`t * 2 ^ P / σ ≤ m * 2 ^ P / dl ≤ divUp (m * 2 ^ P) dl` when `0 ≤ t`, and the left side is
negative otherwise; for `Int.negSucc m`, `t ≤ -(m + 1) < 0` and
`t * 2 ^ P / σ ≤ -(m + 1) * 2 ^ P / dh ≤ -⌊(m + 1) * 2 ^ P / dh⌋` (`Nat.cast_div_le`). -/
theorem le_divHi {x : ℤ} {P dl dh : ℕ} {t σ : ℝ} (hd : 0 < dl) (hx : t ≤ (x : ℝ))
    (hl : (dl : ℝ) ≤ σ) (hh : σ ≤ (dh : ℝ)) : t * 2 ^ P / σ ≤ (divHi x P dl dh : ℝ) := by
  sorry

example : shrDownInt (-5) 1 = -3 ∧ shrUpInt (-5) 1 = -2 ∧ shrDownInt 5 1 = 2 ∧ shrUpInt 5 1 = 3 ∧
    shrUpInt (-4) 2 = -1 ∧ shrDownInt (-4) 2 = -1 := by decide
example : divLo 7 1 3 4 = 3 ∧ divHi 7 1 3 4 = 5 ∧ divLo (-7) 1 3 4 = -5 ∧
    divHi (-7) 1 3 4 = -3 := by decide

end Auctions.FixedPoint
