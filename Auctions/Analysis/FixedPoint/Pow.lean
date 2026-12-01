/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.FixedPoint.Exp
import Auctions.Analysis.FixedPoint.Log
import Auctions.Analysis.FixedPoint.Mul

/-!
# Real powers of fixed-point intervals

`Ivl.powI a P b` encloses `r ^ s` for `r` in an interval `a` with positive lower end and `s` in
`b`, through `r ^ s = exp (s * log r)` (`Real.rpow_def_of_pos`). The Boolean test `Ivl.rangeOk`
says that an interval lies in `[-128, 128]`, and `Ivl.powOk` is this test for the interval
`Ivl.powArg` of the exponent `s * log r`; both can be discharged by evaluation. The enclosure
itself holds without the test (`Ivl.powI_sound`), because the exponential adapts its number of
squarings to the endpoints; a checker that calls `Ivl.powI_sound` evaluates the logarithm and
the product once.

## Main statements

* `Auctions.FixedPoint.Ivl.powI_sound`: the power interval contains the power.
* `Auctions.FixedPoint.Ivl.pow_sound`: the same statement with the range test as a hypothesis.
* `Auctions.FixedPoint.Ivl.rangeOk_iff`, `Auctions.FixedPoint.Ivl.powOk_iff`: the tests as
  inequalities between integers.
-/

namespace Auctions.FixedPoint.Ivl

/-- The interval of `s * log r`. -/
def powArg (a : Ivl) (P : ℕ) (b : Ivl) : Ivl := b.mul P (a.logI P)

/-- The power `r ^ s` for `r` in `a`, `s` in `b`. -/
def powI (a : Ivl) (P : ℕ) (b : Ivl) : Ivl := (a.powArg P b).expI P

/-- The test that the interval `c` lies in `[-128, 128]`. -/
def rangeOk (c : Ivl) (P : ℕ) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) (intLe (negOf (Nat.shiftLeft 128 P)) c.lo) false
    (intLe c.hi (Int.ofNat (Nat.shiftLeft 128 P)))

/-- The test that the interval of `s * log r` lies in `[-128, 128]`. -/
def powOk (a : Ivl) (P : ℕ) (b : Ivl) : Bool := (a.powArg P b).rangeOk P

variable {P : ℕ} {a b c : Ivl} {r s : ℝ}

/-- Proof: cases on the first `intLe`; `intLe_iff`, `negOf_eq`, `Nat.shiftLeft_eq`,
`Int.ofNat_eq_natCast`, `push_cast`. -/
theorem rangeOk_iff : c.rangeOk P = true ↔ -(128 * 2 ^ P : ℤ) ≤ c.lo ∧ c.hi ≤ 128 * 2 ^ P := by
  have h0 : Nat.shiftLeft 128 P = 128 * 2 ^ P := Nat.shiftLeft_eq 128 P
  have h1 : negOf (Nat.shiftLeft 128 P) = -(128 * 2 ^ P : ℤ) := by
    rw [negOf_eq, h0]; push_cast; rfl
  have h2 : Int.ofNat (Nat.shiftLeft 128 P) = (128 * 2 ^ P : ℤ) := by
    rw [Int.ofNat_eq_natCast, h0]; push_cast; rfl
  unfold rangeOk
  cases h : intLe (negOf (Nat.shiftLeft 128 P)) c.lo with
  | false =>
    have h' : ¬ (negOf (Nat.shiftLeft 128 P) ≤ c.lo) := by
      rw [← intLe_iff, h]; simp
    rw [h1] at h'
    simp only [Bool.false_eq_true, false_iff, not_and]
    intro h''; exact absurd h'' h'
  | true =>
    rw [intLe_iff, h1] at h
    change intLe c.hi _ = true ↔ _
    rw [intLe_iff, h2]
    exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩

theorem powOk_iff : a.powOk P b = true ↔
    -(128 * 2 ^ P : ℤ) ≤ (a.powArg P b).lo ∧ (a.powArg P b).hi ≤ 128 * 2 ^ P :=
  rangeOk_iff

/-- The power interval contains the power. Proof: `0 < r` because `0 < a.lo ≤ r * 2 ^ P`;
`Real.rpow_def_of_pos` gives `r ^ s = exp (log r * s)`; `mul_sound hb (log_sound ha h0)`
encloses `s * log r` (`mul_comm`); `expWith_sound` (`powI` unfolds to `expI`, which is
`expWith` at the default parameters). -/
theorem powI_sound (ha : a.Contains P r) (hb : b.Contains P s) (h0 : 0 < a.lo) :
    (a.powI P b).Contains P (r ^ s) := by
  have hr : 0 < r := by
    have h1 := ha.1
    have h2 : (0 : ℝ) < (a.lo : ℝ) := by exact_mod_cast h0
    have h3 : (0 : ℝ) < r * 2 ^ P := lt_of_lt_of_le h2 h1
    exact pos_of_mul_pos_left h3 (by positivity)
  rw [Real.rpow_def_of_pos hr, mul_comm]
  exact Ivl.expWith_sound _ _ _ (mul_sound hb (Ivl.log_sound ha h0))

set_option linter.unusedVariables false in
/-- **Headline** The power interval contains the power. The range test is not used by the proof
(`powI_sound`). -/
theorem pow_sound (ha : a.Contains P r) (hb : b.Contains P s) (h0 : 0 < a.lo)
    (hok : a.powOk P b = true) : (a.powI P b).Contains P (r ^ s) :=
  powI_sound ha hb h0

example : (ofRat 20 2).powI 20 (ofRat 20 (1 / 2)) = ⟨1482909, 1482911⟩ ∧
    (ofRat 20 2).powOk 20 (ofRat 20 (1 / 2)) = true ∧
    (ofRat 20 2).powOk 20 (ofRat 20 200) = false := by decide +kernel

end Auctions.FixedPoint.Ivl
