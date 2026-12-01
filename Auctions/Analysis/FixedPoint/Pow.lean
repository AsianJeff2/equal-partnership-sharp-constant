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
`b`, through `r ^ s = exp (s * log r)` (`Real.rpow_def_of_pos`). The Boolean test `Ivl.powOk`
says that the interval of the exponent `s * log r` lies in `[-128, 128]`; it can be discharged by
evaluation.

## Main statements

* `Auctions.FixedPoint.Ivl.pow_sound`: the power interval contains the power.
-/

namespace Auctions.FixedPoint.Ivl

/-- The interval of `s * log r`. -/
def powArg (a : Ivl) (P : ℕ) (b : Ivl) : Ivl := b.mul P (a.logI P)

/-- The power `r ^ s` for `r` in `a`, `s` in `b`. -/
def powI (a : Ivl) (P : ℕ) (b : Ivl) : Ivl := (a.powArg P b).expI P

/-- The test that the interval of `s * log r` lies in `[-128, 128]`. -/
def powOk (a : Ivl) (P : ℕ) (b : Ivl) : Bool :=
  Bool.casesOn (motive := fun _ => Bool)
    (intLe (negOf (Nat.shiftLeft 128 P)) (a.powArg P b).lo) false
    (intLe (a.powArg P b).hi (Int.ofNat (Nat.shiftLeft 128 P)))

variable {P : ℕ} {a b : Ivl} {r s : ℝ}

/-- Proof: cases on the first `intLe`; `intLe_iff`, `negOf_eq`, `Nat.shiftLeft_eq`,
`Int.ofNat_eq_coe`, `push_cast`. -/
theorem powOk_iff : a.powOk P b = true ↔
    -(128 * 2 ^ P : ℤ) ≤ (a.powArg P b).lo ∧ (a.powArg P b).hi ≤ 128 * 2 ^ P := by
  sorry

/-- **Headline** The power interval contains the power. Proof: `0 < r` because
`0 < a.lo ≤ r * 2 ^ P`; `Real.rpow_def_of_pos` gives `r ^ s = exp (log r * s)`;
`mul_sound hb (log_sound ha h0)` encloses `s * log r` (`mul_comm`); `exp_sound` with the two
bounds of `powOk_iff.mp hok`. -/
theorem pow_sound (ha : a.Contains P r) (hb : b.Contains P s) (h0 : 0 < a.lo)
    (hok : a.powOk P b = true) : (a.powI P b).Contains P (r ^ s) := by
  sorry

example : (ofRat 20 2).powI 20 (ofRat 20 (1 / 2)) = ⟨1482909, 1482911⟩ ∧
    (ofRat 20 2).powOk 20 (ofRat 20 (1 / 2)) = true ∧
    (ofRat 20 2).powOk 20 (ofRat 20 200) = false := by decide +kernel

end Auctions.FixedPoint.Ivl
