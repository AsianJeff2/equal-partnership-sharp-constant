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
  cases x with
  | ofNat n =>
    show ((Nat.shiftRight n s : ℕ) : ℤ) * ((2 ^ s : ℕ) : ℤ) ≤ (n : ℤ)
    exact_mod_cast shr_mul_le n s
  | negSucc n =>
    show Int.negSucc (Nat.shiftRight n s) * 2 ^ s ≤ Int.negSucc n
    rw [Int.negSucc_eq, Int.negSucc_eq, Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
    have h1 := Nat.div_add_mod' n (2 ^ s)
    have h2 := Nat.mod_lt n (Nat.pow_pos (n := s) (by norm_num : 0 < 2))
    have h3 : n + 1 ≤ (n / 2 ^ s + 1) * 2 ^ s := by rw [Nat.add_mul]; omega
    generalize n / 2 ^ s = q at h3 ⊢
    have h4 : ((n + 1 : ℕ) : ℤ) ≤ (((q + 1) * 2 ^ s : ℕ) : ℤ) := by exact_mod_cast h3
    push_cast at h4
    linarith

/-- Proof: cases on `x`. For `Int.ofNat n`: `le_shrUp_mul`. For `Int.negSucc n`: `negOf_eq` and
`shr_mul_le (n + 1) s`, since `-(n + 1) ≤ -((n + 1) / 2 ^ s) * 2 ^ s`. -/
theorem le_shrUpInt_mul (x : ℤ) (s : ℕ) : x ≤ shrUpInt x s * 2 ^ s := by
  cases x with
  | ofNat n =>
    show (n : ℤ) ≤ ((shrUp n s : ℕ) : ℤ) * ((2 ^ s : ℕ) : ℤ)
    exact_mod_cast le_shrUp_mul n s
  | negSucc n =>
    show Int.negSucc n ≤ negOf (Nat.shiftRight (Nat.succ n) s) * 2 ^ s
    rw [Int.negSucc_eq, negOf_eq]
    have h := shr_mul_le (n + 1) s
    have h4 : (((Nat.shiftRight (n + 1) s) * 2 ^ s : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) := by
      exact_mod_cast h
    push_cast at h4
    linarith

/-- Proof: cases on `x`. `Int.ofNat m`: `0 ≤ m ≤ t` and `0 < σ ≤ dh`, so
`⌊m * 2 ^ P / dh⌋ ≤ m * 2 ^ P / dh ≤ t * 2 ^ P / σ` (`Nat.cast_div_le`, `Nat.shiftLeft_eq`,
`div_le_div`). `Int.negSucc m`: with `q = divUp ((m + 1) * 2 ^ P) dl`, `le_divUp_mul` gives
`(m + 1) * 2 ^ P ≤ q * dl ≤ q * σ`, hence `-q ≤ -(m + 1) * 2 ^ P / σ ≤ t * 2 ^ P / σ`
(`negOf_eq`, `le_div_iff₀`). -/
theorem divLo_le {x : ℤ} {P dl dh : ℕ} {t σ : ℝ} (hd : 0 < dl) (hx : (x : ℝ) ≤ t)
    (hl : (dl : ℝ) ≤ σ) (hh : σ ≤ (dh : ℝ)) : (divLo x P dl dh : ℝ) ≤ t * 2 ^ P / σ := by
  have hσ : (0 : ℝ) < σ := lt_of_lt_of_le (by exact_mod_cast hd) hl
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  cases x with
  | ofNat m =>
    show (((Nat.div (Nat.shiftLeft m P) dh : ℕ) : ℤ) : ℝ) ≤ t * 2 ^ P / σ
    have hdh : (0 : ℝ) < dh := lt_of_lt_of_le hσ hh
    have hx' : (m : ℝ) ≤ t := by exact_mod_cast hx
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    rw [Int.cast_natCast, show Nat.div (Nat.shiftLeft m P) dh = m * 2 ^ P / dh by
      rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]; rfl]
    calc ((m * 2 ^ P / dh : ℕ) : ℝ) ≤ ((m * 2 ^ P : ℕ) : ℝ) / dh := Nat.cast_div_le
      _ = m * 2 ^ P / dh := by push_cast; ring
      _ ≤ t * 2 ^ P / dh := by gcongr
      _ ≤ t * 2 ^ P / σ := by
        apply div_le_div_of_nonneg_left _ hσ hh
        have := le_trans hm hx'
        positivity
  | negSucc m =>
    show ((negOf (divUp (Nat.shiftLeft (Nat.succ m) P) dl) : ℤ) : ℝ) ≤ t * 2 ^ P / σ
    rw [negOf_eq, Nat.shiftLeft_eq', Nat.shiftLeft_eq, Nat.succ_eq_add_one]
    have hq := le_divUp_mul ((m + 1) * 2 ^ P) hd
    set q := divUp ((m + 1) * 2 ^ P) dl
    have hq' : ((m : ℝ) + 1) * 2 ^ P ≤ (q : ℝ) * dl := by exact_mod_cast hq
    have hx' : -((m : ℝ) + 1) ≤ t := by
      have : ((Int.negSucc m : ℤ) : ℝ) = -((m : ℝ) + 1) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [← this]; exact hx
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    push_cast
    rw [le_div_iff₀ hσ]
    have h1 : (q : ℝ) * dl ≤ q * σ := mul_le_mul_of_nonneg_left hl hq0
    nlinarith

/-- Proof: the mirror image of `divLo_le`: for `Int.ofNat m`, `t ≤ m` and
`t * 2 ^ P / σ ≤ m * 2 ^ P / dl ≤ divUp (m * 2 ^ P) dl` when `0 ≤ t`, and the left side is
negative otherwise; for `Int.negSucc m`, `t ≤ -(m + 1) < 0` and
`t * 2 ^ P / σ ≤ -(m + 1) * 2 ^ P / dh ≤ -⌊(m + 1) * 2 ^ P / dh⌋` (`Nat.cast_div_le`). -/
theorem le_divHi {x : ℤ} {P dl dh : ℕ} {t σ : ℝ} (hd : 0 < dl) (hx : t ≤ (x : ℝ))
    (hl : (dl : ℝ) ≤ σ) (hh : σ ≤ (dh : ℝ)) : t * 2 ^ P / σ ≤ (divHi x P dl dh : ℝ) := by
  have hσ : (0 : ℝ) < σ := lt_of_lt_of_le (by exact_mod_cast hd) hl
  have hP : (0 : ℝ) < 2 ^ P := by positivity
  have hdl : (0 : ℝ) < dl := by exact_mod_cast hd
  have hdh : (0 : ℝ) < dh := lt_of_lt_of_le hσ hh
  cases x with
  | ofNat m =>
    show t * 2 ^ P / σ ≤ (((divUp (Nat.shiftLeft m P) dl : ℕ) : ℤ) : ℝ)
    have hx' : t ≤ (m : ℝ) := by exact_mod_cast hx
    rw [Int.cast_natCast, Nat.shiftLeft_eq', Nat.shiftLeft_eq]
    have hq := le_divUp_mul (m * 2 ^ P) hd
    set q := divUp (m * 2 ^ P) dl
    have hq' : (m : ℝ) * 2 ^ P ≤ (q : ℝ) * dl := by exact_mod_cast hq
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    rw [div_le_iff₀ hσ]
    have h1 : (q : ℝ) * dl ≤ q * σ := mul_le_mul_of_nonneg_left hl hq0
    nlinarith
  | negSucc m =>
    show t * 2 ^ P / σ ≤ ((negOf (Nat.div (Nat.shiftLeft (Nat.succ m) P) dh) : ℤ) : ℝ)
    rw [negOf_eq, show Nat.div (Nat.shiftLeft (Nat.succ m) P) dh = (m + 1) * 2 ^ P / dh by
      rw [Nat.shiftLeft_eq', Nat.shiftLeft_eq]; rfl]
    have hx' : t ≤ -((m : ℝ) + 1) := by
      have : ((Int.negSucc m : ℤ) : ℝ) = -((m : ℝ) + 1) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [← this]; exact hx
    have hfl : (((m + 1) * 2 ^ P / dh : ℕ) : ℝ) ≤ (((m + 1) * 2 ^ P : ℕ) : ℝ) / dh :=
      Nat.cast_div_le
    push_cast at hfl
    rw [Int.cast_neg, Int.cast_natCast]
    set f : ℝ := (((m + 1) * 2 ^ P / dh : ℕ) : ℝ)
    rw [div_le_iff₀ hσ]
    rw [le_div_iff₀ hdh] at hfl
    have hf0 : (0 : ℝ) ≤ f := Nat.cast_nonneg _
    have h1 : f * σ ≤ f * dh := mul_le_mul_of_nonneg_left hh hf0
    nlinarith

example : shrDownInt (-5) 1 = -3 ∧ shrUpInt (-5) 1 = -2 ∧ shrDownInt 5 1 = 2 ∧ shrUpInt 5 1 = 3 ∧
    shrUpInt (-4) 2 = -1 ∧ shrDownInt (-4) 2 = -1 := by decide
example : divLo 7 1 3 4 = 3 ∧ divHi 7 1 3 4 = 5 ∧ divLo (-7) 1 3 4 = -5 ∧
    divHi (-7) 1 3 4 = -3 := by decide

end Auctions.FixedPoint
