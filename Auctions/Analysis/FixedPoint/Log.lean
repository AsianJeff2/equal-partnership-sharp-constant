/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.FixedPoint.Basic
import Auctions.Analysis.FixedPoint.LogSeries

/-!
# The logarithm of a fixed-point interval

`Ivl.logI a P` encloses `log r` for every `r` in an interval `a` with positive lower end. The
logarithm is increasing, so the lower end is a lower bound of `log` at `a.lo / 2 ^ P` and the
upper end an upper bound at `a.hi / 2 ^ P`. For a positive natural number `v` with
`2 ^ b ≤ v < 2 ^ (b + 1)` (`b = Nat.log2 v`), either
`log (v / 2 ^ P) = log (v / 2 ^ b) + (b - P) * log 2` or
`log (v / 2 ^ P) = -log (2 ^ (b + 1) / v) + (b + 1 - P) * log 2`; the second form is used when
`v / 2 ^ b ≥ 3 / 2`, so that the series of `LogSeries` runs at `u ≤ 1 / 5`. Both forms are valid
for every `v`, and the choice affects only the width. `log 2` is enclosed by the same series at
`u = 1 / 3`. The computation uses natural numbers at the scale `2 ^ (P + g)` (`g` guard bits),
a single signed difference, and a final rounding to the scale `2 ^ P`.

## Main statements

* `Auctions.FixedPoint.Ivl.logWith_sound`: the enclosure for all parameters.
* `Auctions.FixedPoint.Ivl.log_sound`: the enclosure for the default parameters.
-/

namespace Auctions.FixedPoint

/-- Lower bound of `log 2 * 2 ^ W`. -/
def ln2Lo (W J : ℕ) : ℕ := logRatioLo W J 2 1

/-- Upper bound of `log 2 * 2 ^ W`. -/
def ln2Hi (W J : ℕ) : ℕ := logRatioHi W J 2 1

/-- Lower bound of `log (v / 2 ^ P) * 2 ^ W`, for `0 < v`. -/
def logLoW (P W J J2 v : ℕ) : ℤ :=
  Bool.casesOn (motive := fun _ => ℤ)
    (Nat.ble (Nat.mul 3 (Nat.shiftLeft 1 (Nat.log2 v))) (Nat.mul 2 v))
    (subNat
      (Nat.add (logRatioLo W J v (Nat.shiftLeft 1 (Nat.log2 v)))
        (Nat.mul (Nat.sub (Nat.log2 v) P) (ln2Lo W J2)))
      (Nat.mul (Nat.sub P (Nat.log2 v)) (ln2Hi W J2)))
    (subNat (Nat.mul (Nat.sub (Nat.succ (Nat.log2 v)) P) (ln2Lo W J2))
      (Nat.add (logRatioHi W J (Nat.shiftLeft 2 (Nat.log2 v)) v)
        (Nat.mul (Nat.sub P (Nat.succ (Nat.log2 v))) (ln2Hi W J2))))

/-- Upper bound of `log (v / 2 ^ P) * 2 ^ W`, for `0 < v`. -/
def logHiW (P W J J2 v : ℕ) : ℤ :=
  Bool.casesOn (motive := fun _ => ℤ)
    (Nat.ble (Nat.mul 3 (Nat.shiftLeft 1 (Nat.log2 v))) (Nat.mul 2 v))
    (subNat
      (Nat.add (logRatioHi W J v (Nat.shiftLeft 1 (Nat.log2 v)))
        (Nat.mul (Nat.sub (Nat.log2 v) P) (ln2Hi W J2)))
      (Nat.mul (Nat.sub P (Nat.log2 v)) (ln2Lo W J2)))
    (subNat (Nat.mul (Nat.sub (Nat.succ (Nat.log2 v)) P) (ln2Hi W J2))
      (Nat.add (logRatioLo W J (Nat.shiftLeft 2 (Nat.log2 v)) v)
        (Nat.mul (Nat.sub P (Nat.succ (Nat.log2 v))) (ln2Lo W J2))))

/-- Lower bound of `log (x / 2 ^ P) * 2 ^ P`, for `0 < x`. -/
def logDown (P g J J2 : ℕ) (x : ℤ) : ℤ := shrDownInt (logLoW P (Nat.add P g) J J2 (natOf x)) g

/-- Upper bound of `log (x / 2 ^ P) * 2 ^ P`, for `0 < x`. -/
def logUp (P g J J2 : ℕ) (x : ℤ) : ℤ := shrUpInt (logHiW P (Nat.add P g) J J2 (natOf x)) g

/-- The logarithm with `g` guard bits, `J` series terms and `J2` series terms for `log 2`. -/
def Ivl.logWith (a : Ivl) (P g J J2 : ℕ) : Ivl := ⟨logDown P g J J2 a.lo, logUp P g J J2 a.hi⟩

/-- The logarithm with the default parameters: 12 guard bits, `2 * (P + 12) / 9 + 1` series
terms, `(P + 12) / 3 + 1` series terms for `log 2`. -/
def Ivl.logI (a : Ivl) (P : ℕ) : Ivl :=
  a.logWith P 12 (Nat.succ (Nat.div (Nat.mul 2 (Nat.add P 12)) 9))
    (Nat.succ (Nat.div (Nat.add P 12) 3))

variable {P W g J J2 v : ℕ} {a : Ivl} {r : ℝ} {x : ℤ}

/-- Proof: `logRatioLo_le` with `p = 2`, `q = 1` (`Nat.cast_ofNat`, `div_one`). -/
theorem ln2Lo_le (W J : ℕ) : (ln2Lo W J : ℝ) ≤ Real.log 2 * 2 ^ W := by
  sorry

/-- Proof: `le_logRatioHi` with `p = 2`, `q = 1`. -/
theorem le_ln2Hi (W J : ℕ) : Real.log 2 * 2 ^ W ≤ (ln2Hi W J : ℝ) := by
  sorry

/-- Proof: let `b = v.log2`, so `2 ^ b ≤ v < 2 ^ (b + 1)` (`Nat.log2_self_le`,
`Nat.lt_log2_self`). Cases on the Boolean test (its value is not used). First case:
`log (v / 2 ^ P) = log (v / 2 ^ b) + (b - P) * log 2` (`Real.log_div`, `Real.log_pow`), and
`((b - P : ℕ) : ℝ) - ((P - b : ℕ) : ℝ) = b - P` (`le_total`, `Nat.cast_sub`); `subNat_eq`,
`logRatioLo_le` (with `q = 2 ^ b`, `Nat.shiftLeft_eq`), `ln2Lo_le`, `le_ln2Hi`. Second case:
`log (v / 2 ^ P) = (b + 1 - P) * log 2 - log (2 ^ (b + 1) / v)`, `le_logRatioHi` with
`p = 2 ^ (b + 1) = 2 <<< b ≤ 2 * v`. -/
theorem logLoW_le (hv : 0 < v) :
    (logLoW P W J J2 v : ℝ) ≤ Real.log ((v : ℝ) / 2 ^ P) * 2 ^ W := by
  sorry

/-- Proof: the mirror image of `logLoW_le`. -/
theorem le_logHiW (hv : 0 < v) :
    Real.log ((v : ℝ) / 2 ^ P) * 2 ^ W ≤ (logHiW P W J J2 v : ℝ) := by
  sorry

/-- Proof: `natOf_eq`, `Int.toNat_of_nonneg`: `v = natOf x > 0` and `(v : ℝ) = x`. By
`logLoW_le` at `W = P + g` and `shrDownInt_mul_le` (cast to `ℝ`),
`logDown * 2 ^ g ≤ log (v / 2 ^ P) * 2 ^ P * 2 ^ g` (`pow_add`); cancel `2 ^ g`;
`Real.log_le_log` with `0 < v / 2 ^ P ≤ r`. -/
theorem logDown_le (g J J2 : ℕ) (hx0 : 0 < x) (hx : (x : ℝ) ≤ r * 2 ^ P) :
    (logDown P g J J2 x : ℝ) ≤ Real.log r * 2 ^ P := by
  sorry

/-- Proof: as `logDown_le`, with `le_logHiW`, `le_shrUpInt_mul` and `Real.log_le_log hr`. -/
theorem le_logUp (g J J2 : ℕ) (hx0 : 0 < x) (hr : 0 < r) (hx : r * 2 ^ P ≤ (x : ℝ)) :
    Real.log r * 2 ^ P ≤ (logUp P g J J2 x : ℝ) := by
  sorry

/-- The logarithm interval contains the logarithm, for all parameters. Proof: `0 < r` because
`0 < a.lo ≤ r * 2 ^ P`; `0 < a.hi` by `ha.lo_le_hi`; then `logDown_le` and `le_logUp`. -/
theorem Ivl.logWith_sound (g J J2 : ℕ) (ha : a.Contains P r) (h0 : 0 < a.lo) :
    (a.logWith P g J J2).Contains P (Real.log r) := by
  sorry

/-- **Headline** The logarithm interval contains the logarithm. -/
theorem Ivl.log_sound (ha : a.Contains P r) (h0 : 0 < a.lo) :
    (a.logI P).Contains P (Real.log r) :=
  Ivl.logWith_sound _ _ _ ha h0

example : (Ivl.ofRat 20 2).logI 20 = ⟨726817, 726818⟩ ∧ (Ivl.ofRat 20 1).logI 20 = ⟨0, 0⟩ ∧
    (Ivl.ofRat 20 (1 / 3)).logI 20 = ⟨-1151980, -1151976⟩ ∧
    (Ivl.ofRat 20 1000).logI 20 = ⟨7243306, 7243307⟩ := by decide +kernel

end Auctions.FixedPoint
