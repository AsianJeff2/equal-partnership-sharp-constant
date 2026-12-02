/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.FixedPoint.Pow
import Auctions.Analysis.FixedPoint.Series
import Auctions.Partnership.Scalar.Defs

/-!
# Evaluator of the scalar problem: elementary interval formulas

Computable pieces, on the fixed-point intervals of `Auctions.Analysis.FixedPoint`, from which the
evaluator of the scalar inequality `c * DAB A B k ≤ psi A B` is assembled, each with the
statement that it encloses the real expression it stands for.  All intervals are read at the
scale `2 ^ P`.

* constants and shape operations: `natI`, `halfI`, `dbl`, `hull`, `capHi`, `posB`, and the point
  intervals `ptLo`, `ptHi` at the two ends of an interval;
* the data of the centred form: `midI` (a point of the interval), `radN` (the largest distance
  from it) and `magN` (the largest absolute value);
* formulas: `psiI` (the numerator `psi`), `rootI` (`A ^ (1 / k)` from an enclosure of `log A`)
  and `expMul` (`exp (e * l)`, used for `(1 - x) ^ (1 - k)` and `(1 - x) ^ (-k)`).
-/

namespace Auctions.Scalar

open FixedPoint FixedPoint.Ivl Extremal

/-- The point interval of the natural number `n`. -/
def natI (P n : ℕ) : Ivl := ⟨Int.ofNat (Nat.shiftLeft n P), Int.ofNat (Nat.shiftLeft n P)⟩

/-- An enclosure of `1 / 2` (a point for `1 ≤ P`). -/
def halfI (P : ℕ) : Ivl := Ivl.ofDiv P (Int.ofNat 1) 2

/-- Twice an interval. -/
def dbl (a : Ivl) : Ivl := a.add a

/-- The smallest interval that contains two intervals. -/
def hull (a b : Ivl) : Ivl :=
  ⟨bif intLe a.lo b.lo then a.lo else b.lo, bif intLe a.hi b.hi then b.hi else a.hi⟩

/-- The interval `a` with its upper end lowered to `m` when it exceeds `m`. -/
def capHi (a : Ivl) (m : ℤ) : Ivl := ⟨a.lo, bif intLe a.hi m then a.hi else m⟩

/-- The point interval at the lower end of `a`. -/
def ptLo (a : Ivl) : Ivl := ⟨a.lo, a.lo⟩

/-- The point interval at the upper end of `a`. -/
def ptHi (a : Ivl) : Ivl := ⟨a.hi, a.hi⟩

/-- The test `0 < a.lo`. -/
def posB (a : Ivl) : Bool := intLe (Int.ofNat 1) a.lo

/-- The largest absolute value of an end of `a`. -/
def magN (a : Ivl) : ℕ := natMax (Int.natAbs a.lo) (Int.natAbs a.hi)

/-- The midpoint of the ends of `a`, rounded down. -/
def midZ (a : Ivl) : ℤ := shrDownInt (iadd a.lo a.hi) 1

/-- The point interval at the midpoint of `a`. -/
def midI (a : Ivl) : Ivl := ⟨midZ a, midZ a⟩

/-- The larger of the distances from the midpoint to the two ends of `a`. -/
def radN (a : Ivl) : ℕ :=
  natMax (natOf (iadd (midZ a) (ineg a.lo))) (natOf (iadd a.hi (ineg (midZ a))))

/-- The numerator `psi A B`, in the form `1 / 2 + 2 * (A - 1 / 2) * (B - 1 / 2)`, in which each
variable occurs once. -/
def psiI (P : ℕ) (A B : Ivl) : Ivl :=
  (halfI P).add (dbl ((A.sub (halfI P)).mul P (B.sub (halfI P))))

/-- `exp (l / k)`: the lower end `A ^ (1 / k)` of the support, from an enclosure `l` of
`log A`. -/
def rootI (P : ℕ) (l K : Ivl) : Ivl := (l.divPos P K).expI P

/-- `exp (e * l)`: the power `r ^ s` from enclosures `e` of `s` and `l` of `log r`. -/
def expMul (P : ℕ) (e l : Ivl) : Ivl := (e.mul P l).expI P

variable {P : ℕ} {a b : Ivl} {r s : ℝ}

/-- Proof: `Nat.shiftLeft_eq`, `Int.ofNat_eq_natCast`, `push_cast`; both ends are
`n * 2 ^ P`. -/
theorem natI_sound (n : ℕ) : (natI P n).Contains P (n : ℝ) := by
  have h : ((Int.ofNat (Nat.shiftLeft n P) : ℤ) : ℝ) = (n : ℝ) * 2 ^ P := by
    rw [Int.ofNat_eq_natCast, show Nat.shiftLeft n P = n * 2 ^ P from Nat.shiftLeft_eq n P]
    push_cast; ring
  exact ⟨h.le, h.ge⟩

/-- Proof: `Ivl.ofDiv_sound (Int.ofNat 1) (by norm_num : 0 < 2)` and `Int.cast_one`,
`Nat.cast_ofNat`. -/
theorem halfI_sound : (halfI P).Contains P (1 / 2 : ℝ) := by
  have h := Ivl.ofDiv_sound (P := P) (Int.ofNat 1) (d := 2) (by norm_num)
  rw [show ((Int.ofNat 1 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at h
  exact h

/-- For `1 ≤ P` the enclosure of `1 / 2` has a positive lower end.  Proof: unfold `halfI`,
`Ivl.ofDiv`; the lower end is `2 ^ P / 2` rounded down (`divLo_le` and its definition), and
`2 ≤ 2 ^ P` (`Nat.pow_le_pow_right` from `hP`); alternatively `P = Q + 1` and `2 ^ Q` times `2`
divided by `2`. -/
theorem halfI_lo_pos (hP : 1 ≤ P) : 0 < (halfI P).lo := by
  obtain ⟨Q, rfl⟩ : ∃ Q, P = Q + 1 := ⟨P - 1, by omega⟩
  show (0 : ℤ) < ((Nat.div (Nat.shiftLeft 1 (Q + 1)) 2 : ℕ) : ℤ)
  rw [show Nat.shiftLeft 1 (Q + 1) = 1 * 2 ^ (Q + 1) from Nat.shiftLeft_eq 1 (Q + 1)]
  have : Nat.div (1 * 2 ^ (Q + 1)) 2 = 2 ^ Q := by
    show 1 * 2 ^ (Q + 1) / 2 = 2 ^ Q
    rw [one_mul, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
  rw [this]; positivity

/-- An interval inside `(0, 1)` forces `1 ≤ P`.  Proof: `0 < a.lo ≤ a.hi < 2 ^ P` gives
`1 < 2 ^ P`, which fails for `P = 0` (`pow_zero`). -/
theorem one_le_prec (h0 : 0 < a.lo) (h : a.lo ≤ a.hi) (h1 : a.hi < 2 ^ P) : 1 ≤ P := by
  rcases Nat.eq_zero_or_pos P with hP | hP
  · subst hP; simp at h1; omega
  · exact hP

/-- The test `(halfI P).hi ≤ a.lo` gives `1 / 2 ≤ r` for `r` in `a`. -/
theorem half_le_of_intLe (h : intLe (halfI P).hi a.lo = true) (ha : a.Contains P r) :
    1 / 2 ≤ r :=
  le_of_leB halfI_sound ha h

/-- The test `a.hi ≤ (halfI P).lo` gives `r ≤ 1 / 2` for `r` in `a`. -/
theorem le_half_of_intLe (h : intLe a.hi (halfI P).lo = true) (ha : a.Contains P r) :
    r ≤ 1 / 2 :=
  le_of_leB ha halfI_sound h

/-- Proof: `Ivl.add_sound ha ha` and `two_mul`. -/
theorem dbl_sound (ha : a.Contains P r) : (dbl a).Contains P (2 * r) := by
  have h := Ivl.add_sound ha ha
  rw [← two_mul] at h
  exact h

/-- Proof: by cases on the two tests (`intLe_iff`); in each case the lower end is at most
`a.lo` and `b.lo` and the upper end at least `a.hi` and `b.hi` (`Int.cast_le`). -/
theorem hull_sound (h : a.Contains P r ∨ b.Contains P r) : (hull a b).Contains P r := by
  have hlo : (hull a b).lo = min a.lo b.lo := by
    simp only [hull, Bool.cond_eq_ite, intLe_iff, min_def]
  have hhi : (hull a b).hi = max a.hi b.hi := by
    simp only [hull, Bool.cond_eq_ite, intLe_iff, max_def]
  unfold Contains
  rw [hlo, hhi, Int.cast_min, Int.cast_max]
  rcases h with h | h
  · exact ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
  · exact ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩

/-- Proof: the lower end is unchanged; the upper end is `a.hi` or `m` by cases on the test
(`intLe_iff`), and both bound `r * 2 ^ P`. -/
theorem capHi_sound {m : ℤ} (ha : a.Contains P r) (hm : r * 2 ^ P ≤ (m : ℝ)) :
    (capHi a m).Contains P r := by
  have hhi : (capHi a m).hi = min a.hi m := by
    simp only [capHi, Bool.cond_eq_ite, intLe_iff, min_def]
  refine ⟨ha.1, ?_⟩
  rw [hhi, Int.cast_min]
  exact le_min ha.2 hm

/-- Proof: `intLe_iff` and `Int.ofNat_one`. -/
theorem posB_iff : posB a = true ↔ 0 < a.lo := by
  rw [posB, intLe_iff]
  show (1 : ℤ) ≤ a.lo ↔ 0 < a.lo
  omega

/-- Proof: `natMax_eq`; `|r * 2 ^ P| ≤ max |a.lo| |a.hi|` from the two containments
(`abs_le`, `Int.cast_natAbs`, `Int.cast_abs`, `neg_abs_le`, `le_abs_self`). -/
theorem abs_mul_le_magN (ha : a.Contains P r) : |r| * 2 ^ P ≤ (magN a : ℝ) := by
  rw [magN, natMax_eq, Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs,
    Int.cast_abs]
  have h2 : (0 : ℝ) < 2 ^ P := by positivity
  rw [show |r| * 2 ^ P = |r * 2 ^ P| by rw [abs_mul, abs_of_pos h2], abs_le]
  constructor
  · linarith [neg_abs_le (a.lo : ℝ), le_max_left |(a.lo : ℝ)| |(a.hi : ℝ)|, ha.1]
  · linarith [le_abs_self (a.hi : ℝ), le_max_right |(a.lo : ℝ)| |(a.hi : ℝ)|, ha.2]

/-- The shift by one rounds down: `shrDownInt x 1 = x / 2`. -/
private theorem shrDownInt_one (x : ℤ) : shrDownInt x 1 = x / 2 := by
  cases x with
  | ofNat n =>
    show ((Nat.shiftRight n 1 : ℕ) : ℤ) = (n : ℤ) / 2
    rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow]
    omega
  | negSucc n =>
    show Int.negSucc (Nat.shiftRight n 1) = Int.negSucc n / 2
    rw [Nat.shiftRight_eq', Nat.shiftRight_eq_div_pow, Int.negSucc_eq, Int.negSucc_eq]
    omega

/-- The midpoint lies between the ends, and its distances to the ends are at most `radN a`.
Proof: `shrDownInt_mul_le` and `le_shrUpInt_mul` style bounds for the shift by one give
`a.lo ≤ midZ a ≤ a.hi` (`iadd_eq`, `omega` after `Int.shiftRight`/`Int.ediv` unfolding with
`shrDownInt x 1 = x / 2`); then `natMax_eq`, `natOf_eq`, `ineg_eq`, `Int.toNat_of_nonneg`. -/
theorem midZ_mem (h : a.lo ≤ a.hi) :
    a.lo ≤ midZ a ∧ midZ a ≤ a.hi ∧ midZ a - a.lo ≤ radN a ∧ a.hi - midZ a ≤ radN a := by
  have hm : midZ a = (a.lo + a.hi) / 2 := by
    rw [midZ, iadd_eq, shrDownInt_one]
  have hr : (radN a : ℤ) = max (midZ a - a.lo).toNat (a.hi - midZ a).toNat := by
    rw [radN, natMax_eq, natOf_eq, natOf_eq, iadd_eq, iadd_eq, ineg_eq, ineg_eq]
    push_cast; ring_nf
  rw [hr, hm]
  omega

/-- The enclosure of the numerator.  Proof: `psi r s = 1 / 2 + 2 * ((r - 1 / 2) * (s - 1 / 2))`
(`unfold psi; ring`), then `add_sound`, `dbl_sound`, `mul_sound`, `sub_sound`,
`halfI_sound`. -/
theorem psiI_sound (ha : a.Contains P r) (hb : b.Contains P s) :
    (psiI P a b).Contains P (psi r s) := by
  have h := Ivl.add_sound halfI_sound
    (dbl_sound (Ivl.mul_sound (Ivl.sub_sound ha halfI_sound) (Ivl.sub_sound hb halfI_sound)))
  have e : psi r s = 1 / 2 + 2 * ((r - 1 / 2) * (s - 1 / 2)) := by unfold psi; ring
  rw [e]
  exact h

/-- The enclosure of `r ^ (1 / k)` from an enclosure `l` of `log r`.  Proof:
`Real.rpow_def_of_pos hr`, `mul_one_div`, `divPos_sound hl hk h0`, `Ivl.expWith_sound`. -/
theorem rootI_sound {l K : Ivl} {k : ℝ} (hr : 0 < r) (hl : l.Contains P (Real.log r))
    (hk : K.Contains P k) (h0 : 0 < K.lo) : (rootI P l K).Contains P (r ^ (1 / k)) := by
  rw [Real.rpow_def_of_pos hr, mul_one_div]
  exact Ivl.expWith_sound _ _ _ (Ivl.divPos_sound hl hk h0)

/-- The enclosure of `r ^ s` from enclosures of `s` and of `log r`.  Proof:
`Real.rpow_def_of_pos hr`, `mul_comm`, `mul_sound`, `Ivl.expWith_sound`. -/
theorem expMul_sound {e l : Ivl} (hr : 0 < r) (he : e.Contains P s)
    (hl : l.Contains P (Real.log r)) : (expMul P e l).Contains P (r ^ s) := by
  rw [Real.rpow_def_of_pos hr, mul_comm]
  exact Ivl.expWith_sound _ _ _ (Ivl.mul_sound he hl)

example : natI 4 3 = ⟨48, 48⟩ ∧ halfI 4 = ⟨8, 8⟩ ∧ hull ⟨1, 5⟩ ⟨-2, 3⟩ = ⟨-2, 5⟩ ∧
    capHi ⟨1, 9⟩ 8 = ⟨1, 8⟩ ∧ magN ⟨-7, 3⟩ = 7 ∧ midI ⟨3, 8⟩ = ⟨5, 5⟩ ∧ radN ⟨3, 8⟩ = 3 ∧
    psiI 4 ⟨16, 16⟩ ⟨16, 16⟩ = ⟨16, 16⟩ ∧ psiI 4 ⟨12, 12⟩ ⟨8, 8⟩ = ⟨8, 8⟩ := by
  decide +kernel

end Auctions.Scalar
