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
  have h := logRatioLo_le (W := W) (J := J) (p := 2) (q := 1) one_pos (by norm_num)
  simpa [ln2Lo] using h

/-- Proof: `le_logRatioHi` with `p = 2`, `q = 1`. -/
theorem le_ln2Hi (W J : ℕ) : Real.log 2 * 2 ^ W ≤ (ln2Hi W J : ℝ) := by
  have h := le_logRatioHi (W := W) (J := J) (p := 2) (q := 1) one_pos (by norm_num) (by norm_num)
  simpa [ln2Hi] using h

/-- Change of the power of two in the denominator. Proof: `Real.log_div`, `Real.log_pow`
(`hx.ne'`, `pow_ne_zero`), `ring`. -/
theorem log_div_two_pow {x : ℝ} (hx : 0 < x) (P b : ℕ) :
    Real.log (x / 2 ^ P) = Real.log (x / 2 ^ b) + ((b : ℝ) - P) * Real.log 2 := by
  have h2 : (0 : ℝ) < 2 := two_pos
  rw [Real.log_div hx.ne' (pow_ne_zero _ h2.ne'), Real.log_div hx.ne' (pow_ne_zero _ h2.ne'),
    Real.log_pow, Real.log_pow]
  ring

/-- The same with the reciprocal ratio. Proof: as `log_div_two_pow`. -/
theorem log_div_two_pow' {x : ℝ} (hx : 0 < x) (P c : ℕ) :
    Real.log (x / 2 ^ P) = ((c : ℝ) - P) * Real.log 2 - Real.log (2 ^ c / x) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  rw [Real.log_div hx.ne' (pow_ne_zero _ h2.ne'), Real.log_div (pow_ne_zero _ h2.ne') hx.ne',
    Real.log_pow, Real.log_pow]
  ring

/-- The integer `m - n` from the two truncated differences. -/
theorem cast_sub_sub_cast (m n : ℕ) : ((m - n : ℕ) : ℝ) - ((n - m : ℕ) : ℝ) = (m : ℝ) - n := by
  rcases le_total m n with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; simp

/-- The lower bound in the first form. Proof: `subNat_eq`, `push_cast`; `log_div_two_pow hv P b`
and `cast_sub_sub_cast b P` write the right side as
`log (v / 2 ^ b) * 2 ^ W + (b - P : ℕ) * (log 2 * 2 ^ W) - (P - b : ℕ) * (log 2 * 2 ^ W)`;
`logRatioLo_le` (with `q = 2 ^ b`, `Nat.cast_pow`), `ln2Lo_le`, `le_ln2Hi` multiplied by the
nonnegative casts (`mul_le_mul_of_nonneg_left`), `linarith`. -/
theorem logLoW_form1 (W J J2 P : ℕ) {b : ℕ} (hb : 2 ^ b ≤ v) :
    ((subNat (logRatioLo W J v (2 ^ b) + (b - P) * ln2Lo W J2) ((P - b) * ln2Hi W J2) : ℤ) : ℝ) ≤
      Real.log ((v : ℝ) / 2 ^ P) * 2 ^ W := by
  have hv : 0 < v := lt_of_lt_of_le ((Nat.two_pow_pos b)) hb
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  rw [subNat_eq]
  push_cast
  rw [log_div_two_pow hvR P b]
  have h1 := logRatioLo_le (W := W) (J := J) (p := v) (q := 2 ^ b) ((Nat.two_pow_pos b)) hb
  push_cast at h1
  have hlo := ln2Lo_le W J2
  have hhi := le_ln2Hi W J2
  have hc := cast_sub_sub_cast b P
  have e1 : ((b - P : ℕ) : ℝ) * (ln2Lo W J2 : ℝ) ≤ ((b - P : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) :=
    mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)
  have e2 : ((P - b : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) ≤ ((P - b : ℕ) : ℝ) * (ln2Hi W J2 : ℝ) :=
    mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)
  have key : ((b : ℝ) - P) * Real.log 2 * 2 ^ W =
      ((b - P : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) - ((P - b : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) := by
    rw [← hc]; ring
  nlinarith

/-- The lower bound in the second form. Proof: as `logLoW_form1`, with `log_div_two_pow' hv P c`
and `le_logRatioHi` (`p = 2 ^ c`, `q = v`). -/
theorem logLoW_form2 (W J J2 P : ℕ) {c : ℕ} (hv : 0 < v) (h1 : v ≤ 2 ^ c) (h2 : 2 ^ c ≤ 2 * v) :
    ((subNat ((c - P) * ln2Lo W J2) (logRatioHi W J (2 ^ c) v + (P - c) * ln2Hi W J2) : ℤ) : ℝ) ≤
      Real.log ((v : ℝ) / 2 ^ P) * 2 ^ W := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  rw [subNat_eq]
  push_cast
  rw [log_div_two_pow' hvR P c]
  have h1 := le_logRatioHi (W := W) (J := J) (p := 2 ^ c) (q := v) hv h1 h2
  push_cast at h1
  have hlo := ln2Lo_le W J2
  have hhi := le_ln2Hi W J2
  have hc := cast_sub_sub_cast c P
  have e1 : ((c - P : ℕ) : ℝ) * (ln2Lo W J2 : ℝ) ≤ ((c - P : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) :=
    mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)
  have e2 : ((P - c : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) ≤ ((P - c : ℕ) : ℝ) * (ln2Hi W J2 : ℝ) :=
    mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)
  have key : ((c : ℝ) - P) * Real.log 2 * 2 ^ W =
      ((c - P : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) - ((P - c : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) := by
    rw [← hc]; ring
  nlinarith

/-- The upper bound in the first form. Proof: the mirror image of `logLoW_form1`, with
`le_logRatioHi` (`q = 2 ^ b ≤ p = v ≤ 2 * q`). -/
theorem le_logHiW_form1 (W J J2 P : ℕ) {b : ℕ} (hb : 2 ^ b ≤ v) (hb' : v ≤ 2 * 2 ^ b) :
    Real.log ((v : ℝ) / 2 ^ P) * 2 ^ W ≤
      ((subNat (logRatioHi W J v (2 ^ b) + (b - P) * ln2Hi W J2)
        ((P - b) * ln2Lo W J2) : ℤ) : ℝ) := by
  have hv : 0 < v := lt_of_lt_of_le ((Nat.two_pow_pos b)) hb
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  rw [subNat_eq]
  push_cast
  rw [log_div_two_pow hvR P b]
  have h1 := le_logRatioHi (W := W) (J := J) (p := v) (q := 2 ^ b) ((Nat.two_pow_pos b))
    hb hb'
  push_cast at h1
  have hlo := ln2Lo_le W J2
  have hhi := le_ln2Hi W J2
  have hc := cast_sub_sub_cast b P
  have e1 : ((b - P : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) ≤ ((b - P : ℕ) : ℝ) * (ln2Hi W J2 : ℝ) :=
    mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)
  have e2 : ((P - b : ℕ) : ℝ) * (ln2Lo W J2 : ℝ) ≤ ((P - b : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) :=
    mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)
  have key : ((b : ℝ) - P) * Real.log 2 * 2 ^ W =
      ((b - P : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) - ((P - b : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) := by
    rw [← hc]; ring
  nlinarith

/-- The upper bound in the second form. Proof: the mirror image of `logLoW_form2`, with
`logRatioLo_le` (`q = v ≤ p = 2 ^ c`). -/
theorem le_logHiW_form2 (W J J2 P : ℕ) {c : ℕ} (hv : 0 < v) (h1 : v ≤ 2 ^ c) :
    Real.log ((v : ℝ) / 2 ^ P) * 2 ^ W ≤
      ((subNat ((c - P) * ln2Hi W J2)
        (logRatioLo W J (2 ^ c) v + (P - c) * ln2Lo W J2) : ℤ) : ℝ) := by
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  rw [subNat_eq]
  push_cast
  rw [log_div_two_pow' hvR P c]
  have h1 := logRatioLo_le (W := W) (J := J) (p := 2 ^ c) (q := v) hv h1
  push_cast at h1
  have hlo := ln2Lo_le W J2
  have hhi := le_ln2Hi W J2
  have hc := cast_sub_sub_cast c P
  have e1 : ((c - P : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) ≤ ((c - P : ℕ) : ℝ) * (ln2Hi W J2 : ℝ) :=
    mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg _)
  have e2 : ((P - c : ℕ) : ℝ) * (ln2Lo W J2 : ℝ) ≤ ((P - c : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) :=
    mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg _)
  have key : ((c : ℝ) - P) * Real.log 2 * 2 ^ W =
      ((c - P : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) - ((P - c : ℕ) : ℝ) * (Real.log 2 * 2 ^ W) := by
    rw [← hc]; ring
  nlinarith

/-- Proof: let `b = v.log2`, so `2 ^ b ≤ v < 2 ^ (b + 1)` (`Nat.log2_self_le hv.ne'`,
`Nat.lt_log2_self`). Unfold `logLoW`, rewrite the shifts with `shl_one`, `shl_two`, and take
cases on the Boolean test (its value is not used): the first case is `logLoW_form1` at `b`, the
second `logLoW_form2` at `c = b + 1` (`2 ^ (b + 1) = 2 * 2 ^ b ≤ 2 * v`, `pow_succ`). -/
theorem logLoW_le (hv : 0 < v) :
    (logLoW P W J J2 v : ℝ) ≤ Real.log ((v : ℝ) / 2 ^ P) * 2 ^ W := by
  have hb := Nat.log2_self_le hv.ne'
  have hb1 := (Nat.lt_log2_self (n := v)).le
  unfold logLoW
  rw [shl_one, shl_two]
  generalize Nat.ble _ _ = t
  cases t
  · exact logLoW_form1 W J J2 P hb
  · exact logLoW_form2 W J J2 P hv hb1 (by rw [pow_succ]; omega)

/-- Proof: the mirror image of `logLoW_le`, from `le_logHiW_form1` and `le_logHiW_form2`. -/
theorem le_logHiW (hv : 0 < v) :
    Real.log ((v : ℝ) / 2 ^ P) * 2 ^ W ≤ (logHiW P W J J2 v : ℝ) := by
  have hb := Nat.log2_self_le hv.ne'
  have hb1 := (Nat.lt_log2_self (n := v)).le
  unfold logHiW
  rw [shl_one, shl_two]
  generalize Nat.ble _ _ = t
  cases t
  · exact le_logHiW_form1 W J J2 P hb (by rw [← pow_succ']; exact hb1)
  · exact le_logHiW_form2 W J J2 P hv hb1

/-- Proof: `natOf_eq`, `Int.toNat_of_nonneg`: `v = natOf x > 0` and `(v : ℝ) = x`. By
`logLoW_le` at `W = P + g` and `shrDownInt_mul_le` (cast to `ℝ`),
`logDown * 2 ^ g ≤ log (v / 2 ^ P) * 2 ^ P * 2 ^ g` (`pow_add`); cancel `2 ^ g`;
`Real.log_le_log` with `0 < v / 2 ^ P ≤ r`. -/
theorem logDown_le (g J J2 : ℕ) (hx0 : 0 < x) (hx : (x : ℝ) ≤ r * 2 ^ P) :
    (logDown P g J J2 x : ℝ) ≤ Real.log r * 2 ^ P := by
  have hvx : ((natOf x : ℕ) : ℝ) = (x : ℝ) := by
    rw [natOf_eq]; exact_mod_cast Int.toNat_of_nonneg hx0.le
  have hv : 0 < natOf x := by rw [natOf_eq]; omega
  have hxR : (0 : ℝ) < x := by exact_mod_cast hx0
  have h2 : (0 : ℝ) < 2 ^ P := by positivity
  have h2g : (0 : ℝ) < 2 ^ g := by positivity
  have hL := logLoW_le (P := P) (W := P + g) (J := J) (J2 := J2) hv
  have hS : ((shrDownInt (logLoW P (P + g) J J2 (natOf x)) g : ℤ) : ℝ) * 2 ^ g ≤
      (logLoW P (P + g) J J2 (natOf x) : ℝ) := by
    exact_mod_cast shrDownInt_mul_le (logLoW P (P + g) J J2 (natOf x)) g
  have hlog : Real.log ((natOf x : ℝ) / 2 ^ P) ≤ Real.log r := by
    rw [hvx]
    apply Real.log_le_log (div_pos hxR h2)
    rw [div_le_iff₀ h2]; exact hx
  unfold logDown
  rw [pow_add] at hL
  refine le_of_mul_le_mul_right ?_ h2g
  calc _ ≤ _ := hS
    _ ≤ _ := hL
    _ ≤ Real.log r * 2 ^ P * 2 ^ g := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog h2.le) h2g.le

/-- Proof: as `logDown_le`, with `le_logHiW`, `le_shrUpInt_mul` and `Real.log_le_log hr`. -/
theorem le_logUp (g J J2 : ℕ) (hx0 : 0 < x) (hr : 0 < r) (hx : r * 2 ^ P ≤ (x : ℝ)) :
    Real.log r * 2 ^ P ≤ (logUp P g J J2 x : ℝ) := by
  have hvx : ((natOf x : ℕ) : ℝ) = (x : ℝ) := by
    rw [natOf_eq]; exact_mod_cast Int.toNat_of_nonneg hx0.le
  have hv : 0 < natOf x := by rw [natOf_eq]; omega
  have h2 : (0 : ℝ) < 2 ^ P := by positivity
  have h2g : (0 : ℝ) < 2 ^ g := by positivity
  have hL := le_logHiW (P := P) (W := P + g) (J := J) (J2 := J2) hv
  have hS : (logHiW P (P + g) J J2 (natOf x) : ℝ) ≤
      ((shrUpInt (logHiW P (P + g) J J2 (natOf x)) g : ℤ) : ℝ) * 2 ^ g := by
    exact_mod_cast le_shrUpInt_mul (logHiW P (P + g) J J2 (natOf x)) g
  have hlog : Real.log r ≤ Real.log ((natOf x : ℝ) / 2 ^ P) := by
    rw [hvx]
    apply Real.log_le_log hr
    rw [le_div_iff₀ h2]; exact hx
  unfold logUp
  rw [pow_add] at hL
  refine le_of_mul_le_mul_right ?_ h2g
  calc Real.log r * 2 ^ P * 2 ^ g ≤ Real.log ((natOf x : ℝ) / 2 ^ P) * (2 ^ P * 2 ^ g) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlog h2.le) h2g.le
    _ ≤ _ := hL
    _ ≤ _ := hS

/-- The logarithm interval contains the logarithm, for all parameters. Proof: `0 < r` because
`0 < a.lo ≤ r * 2 ^ P`; `0 < a.hi` by `ha.lo_le_hi`; then `logDown_le` and `le_logUp`. -/
theorem Ivl.logWith_sound (g J J2 : ℕ) (ha : a.Contains P r) (h0 : 0 < a.lo) :
    (a.logWith P g J J2).Contains P (Real.log r) := by
  have hlo : (0 : ℝ) < a.lo := by exact_mod_cast h0
  have hhi : 0 < a.hi := lt_of_lt_of_le h0 ha.lo_le_hi
  have h2 : (0 : ℝ) < 2 ^ P := by positivity
  have hr : 0 < r := by
    have := lt_of_lt_of_le hlo ha.1
    exact pos_of_mul_pos_left this h2.le
  exact ⟨logDown_le g J J2 h0 ha.1, le_logUp g J J2 hhi hr ha.2⟩

/-- **Headline** The logarithm interval contains the logarithm. -/
theorem Ivl.log_sound (ha : a.Contains P r) (h0 : 0 < a.lo) :
    (a.logI P).Contains P (Real.log r) :=
  Ivl.logWith_sound _ _ _ ha h0

example : (Ivl.ofRat 20 2).logI 20 = ⟨726817, 726818⟩ ∧ (Ivl.ofRat 20 1).logI 20 = ⟨0, 0⟩ ∧
    (Ivl.ofRat 20 (1 / 3)).logI 20 = ⟨-1151980, -1151976⟩ ∧
    (Ivl.ofRat 20 1000).logI 20 = ⟨7243306, 7243307⟩ := by decide +kernel

end Auctions.FixedPoint
