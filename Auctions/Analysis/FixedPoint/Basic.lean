/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.FixedPoint.IntRound

/-!
# Fixed-point intervals

An interval `Auctions.FixedPoint.Ivl` is a pair of integers `lo`, `hi`, read at the scale `2 ^ P`:
it contains the real number `r` when `lo ≤ r * 2 ^ P ≤ hi` (`Ivl.Contains`). The precision `P` is
an argument of the operations, not a field. This file has the enclosure of a rational number, the
sum, the difference, the negative, the quotient by an interval with positive lower end and the
comparison tests, each with its soundness theorem. All operations are computable, use integers
only and round outward; they are written so that the kernel evaluates them with few reduction
steps (`decide +kernel`), which is their purpose: certificates of real inequalities.

## Main statements

* `Auctions.FixedPoint.Ivl.ofDiv_sound`, `Auctions.FixedPoint.Ivl.ofRat_sound`.
* `Auctions.FixedPoint.Ivl.add_sound`, `Auctions.FixedPoint.Ivl.neg_sound`,
  `Auctions.FixedPoint.Ivl.sub_sound`, `Auctions.FixedPoint.Ivl.divPos_sound`.
* `Auctions.FixedPoint.Ivl.lt_of_ltB`, `Auctions.FixedPoint.Ivl.le_of_leB`,
  `Auctions.FixedPoint.Ivl.le_of_ratLeB`, `Auctions.FixedPoint.Ivl.le_of_leRatB`: the Boolean
  tests imply the real inequalities.
-/

namespace Auctions

/-- An interval with integer endpoints, read at the scale `2 ^ P`. -/
structure FixedPoint.Ivl where
  /-- The lower endpoint times `2 ^ P`. -/
  lo : ℤ
  /-- The upper endpoint times `2 ^ P`. -/
  hi : ℤ
  deriving DecidableEq

namespace FixedPoint.Ivl

/-- The interval `a`, at the scale `2 ^ P`, contains the real number `r`. -/
def Contains (P : ℕ) (a : Ivl) (r : ℝ) : Prop := (a.lo : ℝ) ≤ r * 2 ^ P ∧ r * 2 ^ P ≤ (a.hi : ℝ)

/-- The enclosure of `n / d` (for `0 < d`): numerator times `2 ^ P` divided by `d`, rounded down
and up. -/
def ofDiv (P : ℕ) (n : ℤ) (d : ℕ) : Ivl := ⟨divLo n P d d, divHi n P d d⟩

/-- The enclosure of a rational number, rounded outward. -/
def ofRat (P : ℕ) (q : ℚ) : Ivl := ofDiv P q.num q.den

/-- The sum. -/
def add (a b : Ivl) : Ivl := ⟨iadd a.lo b.lo, iadd a.hi b.hi⟩

/-- The negative. -/
def neg (a : Ivl) : Ivl := ⟨ineg a.hi, ineg a.lo⟩

/-- The difference. -/
def sub (a b : Ivl) : Ivl := ⟨iadd a.lo (ineg b.hi), iadd a.hi (ineg b.lo)⟩

/-- The quotient by an interval with positive lower end. -/
def divPos (a : Ivl) (P : ℕ) (b : Ivl) : Ivl :=
  ⟨divLo a.lo P (natOf b.lo) (natOf b.hi), divHi a.hi P (natOf b.lo) (natOf b.hi)⟩

/-- The test that every point of `a` is below every point of `b`, strictly. -/
def ltB (a b : Ivl) : Bool := intLe (iadd a.hi (Int.ofNat 1)) b.lo

/-- The test that every point of `a` is at most every point of `b`. -/
def leB (a b : Ivl) : Bool := intLe a.hi b.lo

/-- The test `n / d ≤ a.lo / 2 ^ P`, for `0 < d`. -/
def ratLeB (P : ℕ) (n : ℤ) (d : ℕ) (a : Ivl) : Bool := decide (n * 2 ^ P ≤ a.lo * d)

/-- The test `a.hi / 2 ^ P ≤ n / d`, for `0 < d`. -/
def leRatB (P : ℕ) (a : Ivl) (n : ℤ) (d : ℕ) : Bool := decide (a.hi * d ≤ n * 2 ^ P)

variable {P : ℕ} {a b : Ivl} {r s : ℝ}

theorem Contains.lo_le_hi (ha : a.Contains P r) : a.lo ≤ a.hi := by
  have h := ha.1.trans ha.2
  exact_mod_cast h

/-- Proof: `divLo_le` and `le_divHi` with `x = n`, `t = n`, `σ = d`, `dl = dh = d`; the goal is
`n / d * 2 ^ P = n * 2 ^ P / d` (`div_mul_eq_mul_div`). -/
theorem ofDiv_sound (n : ℤ) {d : ℕ} (hd : 0 < d) : (ofDiv P n d).Contains P ((n : ℝ) / d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he : (n : ℝ) / d * 2 ^ P = (n : ℝ) * 2 ^ P / d := div_mul_eq_mul_div _ _ _
  refine ⟨?_, ?_⟩
  · rw [he]; exact divLo_le hd le_rfl le_rfl le_rfl
  · rw [he]; exact le_divHi hd le_rfl le_rfl le_rfl

/-- Proof: `ofDiv_sound q.num q.den_pos` and `Rat.cast_def` (`(q : ℝ) = q.num / q.den`). -/
theorem ofRat_sound (q : ℚ) : (ofRat P q).Contains P (q : ℝ) := by
  have h := ofDiv_sound (P := P) q.num q.den_pos
  rwa [Rat.cast_def]

/-- Proof: `iadd_eq`, `Int.cast_add`, `add_mul`, and the two pairs of bounds added. -/
theorem add_sound (ha : a.Contains P r) (hb : b.Contains P s) : (a.add b).Contains P (r + s) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  simp only [Contains, add, iadd_eq, Int.cast_add, add_mul]
  constructor <;> linarith

/-- Proof: `ineg_eq`, `Int.cast_neg`, `neg_mul`, `neg_le_neg`. -/
theorem neg_sound (ha : a.Contains P r) : a.neg.Contains P (-r) := by
  obtain ⟨ha1, ha2⟩ := ha
  simp only [Contains, neg, ineg_eq, Int.cast_neg, neg_mul]
  constructor <;> linarith

/-- Proof: `iadd_eq`, `ineg_eq`, casts, `sub_mul`, `linarith`. -/
theorem sub_sound (ha : a.Contains P r) (hb : b.Contains P s) : (a.sub b).Contains P (r - s) := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  simp only [Contains, sub, iadd_eq, ineg_eq, Int.cast_add, Int.cast_neg, sub_mul]
  constructor <;> linarith

/-- Proof: `natOf_eq` and `Int.toNat_of_nonneg` turn `natOf b.lo`, `natOf b.hi` into `b.lo`,
`b.hi` (both positive, by `h0` and `hb.lo_le_hi`). With `σ = s * 2 ^ P ≥ b.lo > 0`,
`r / s * 2 ^ P = (r * 2 ^ P) * 2 ^ P / σ` (`field_simp`), and `divLo_le`, `le_divHi` apply with
`t = r * 2 ^ P`. -/
theorem divPos_sound (ha : a.Contains P r) (hb : b.Contains P s) (h0 : 0 < b.lo) :
    (a.divPos P b).Contains P (r / s) := by
  have hlh := hb.lo_le_hi
  have hcl : ((natOf b.lo : ℕ) : ℝ) = (b.lo : ℝ) := by
    rw [natOf_eq, ← Int.cast_natCast, Int.toNat_of_nonneg h0.le]
  have hch : ((natOf b.hi : ℕ) : ℝ) = (b.hi : ℝ) := by
    rw [natOf_eq, ← Int.cast_natCast, Int.toNat_of_nonneg (h0.le.trans hlh)]
  have hd : 0 < natOf b.lo := by rw [natOf_eq]; omega
  have hl : ((natOf b.lo : ℕ) : ℝ) ≤ s * 2 ^ P := hcl ▸ hb.1
  have hh : s * 2 ^ P ≤ ((natOf b.hi : ℕ) : ℝ) := hch ▸ hb.2
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have hs : 0 < s := by
    have : (0 : ℝ) < s * 2 ^ P := lt_of_lt_of_le (by exact_mod_cast h0) hb.1
    exact pos_of_mul_pos_left this hp.le
  have he : r / s * 2 ^ P = r * 2 ^ P * 2 ^ P / (s * 2 ^ P) := by
    field_simp
  refine ⟨?_, ?_⟩
  · rw [he]; exact divLo_le hd ha.1 hl hh
  · rw [he]; exact le_divHi hd ha.2 hl hh

/-- Proof: `intLe_iff` and `iadd_eq` give `a.hi + 1 ≤ b.lo`; then
`r * 2 ^ P ≤ a.hi < b.lo ≤ s * 2 ^ P` and `2 ^ P > 0` (`lt_of_mul_lt_mul_right`). -/
theorem lt_of_ltB (ha : a.Contains P r) (hb : b.Contains P s) (h : a.ltB b = true) : r < s := by
  have h' := (intLe_iff _ _).1 h
  rw [iadd_eq] at h'
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  have h2 : (a.hi : ℝ) < b.lo := by exact_mod_cast (show a.hi < b.lo by simpa using h')
  exact lt_of_mul_lt_mul_right (ha.2.trans_lt (h2.trans_le hb.1)) hp.le

/-- Proof: `intLe_iff`; `r * 2 ^ P ≤ a.hi ≤ b.lo ≤ s * 2 ^ P` (`le_of_mul_le_mul_right`). -/
theorem le_of_leB (ha : a.Contains P r) (hb : b.Contains P s) (h : a.leB b = true) : r ≤ s := by
  have h' : (a.hi : ℝ) ≤ b.lo := by exact_mod_cast (intLe_iff _ _).1 h
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  exact le_of_mul_le_mul_right (ha.2.trans (h'.trans hb.1)) hp

/-- Proof: `of_decide_eq_true` gives `n * 2 ^ P ≤ a.lo * d` in `ℤ`; cast to `ℝ`; with
`a.lo ≤ r * 2 ^ P`: `n * 2 ^ P ≤ r * d * 2 ^ P`, cancel `2 ^ P`, then `div_le_iff₀`. -/
theorem le_of_ratLeB {n : ℤ} {d : ℕ} (ha : a.Contains P r) (hd : 0 < d)
    (h : ratLeB P n d a = true) : (n : ℝ) / d ≤ r := by
  have h' : (n : ℝ) * 2 ^ P ≤ (a.lo : ℝ) * d := by exact_mod_cast of_decide_eq_true h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  rw [div_le_iff₀ hd']
  have h3 : (n : ℝ) * 2 ^ P ≤ r * d * 2 ^ P := by
    calc (n : ℝ) * 2 ^ P ≤ (a.lo : ℝ) * d := h'
      _ ≤ r * 2 ^ P * d := mul_le_mul_of_nonneg_right ha.1 hd'.le
      _ = r * d * 2 ^ P := by ring
  exact le_of_mul_le_mul_right h3 hp

/-- Proof: as `le_of_ratLeB`, with `le_div_iff₀`. -/
theorem le_of_leRatB {n : ℤ} {d : ℕ} (ha : a.Contains P r) (hd : 0 < d)
    (h : leRatB P a n d = true) : r ≤ (n : ℝ) / d := by
  have h' : (a.hi : ℝ) * d ≤ (n : ℝ) * 2 ^ P := by exact_mod_cast of_decide_eq_true h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 2 ^ P := by positivity
  rw [le_div_iff₀ hd']
  have h3 : r * d * 2 ^ P ≤ (n : ℝ) * 2 ^ P := by
    calc r * d * 2 ^ P = r * 2 ^ P * d := by ring
      _ ≤ (a.hi : ℝ) * d := mul_le_mul_of_nonneg_right ha.2 hd'.le
      _ ≤ (n : ℝ) * 2 ^ P := h'
  exact le_of_mul_le_mul_right h3 hp

example : ofRat 4 (1 / 3) = ⟨5, 6⟩ ∧ ofRat 4 (-1 / 3) = ⟨-6, -5⟩ ∧ ofRat 4 2 = ⟨32, 32⟩ := by
  decide +kernel
example : (ofRat 4 (1 / 3)).add (ofRat 4 (-1 / 2)) = ⟨-3, -2⟩ ∧
    (ofRat 4 (1 / 3)).sub (ofRat 4 (1 / 2)) = ⟨-3, -2⟩ ∧ (ofRat 4 (1 / 3)).neg = ⟨-6, -5⟩ := by
  decide +kernel
example : (ofRat 4 1).divPos 4 (ofRat 4 3) = ⟨5, 6⟩ ∧
    (ofRat 4 (-1)).divPos 4 (ofRat 4 3) = ⟨-6, -5⟩ ∧
    (ofRat 4 (1 / 3)).ltB (ofRat 4 (1 / 2)) = true ∧
    (ofRat 4 (1 / 3)).leB (ofRat 4 (1 / 3)) = false := by decide +kernel
example : ratLeB 4 5 16 (ofRat 4 (1 / 3)) = true ∧ leRatB 4 (ofRat 4 (1 / 3)) 3 8 = true := by
  decide +kernel

end FixedPoint.Ivl

end Auctions
