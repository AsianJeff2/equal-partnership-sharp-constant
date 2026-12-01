/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.FixedPoint.Round
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The logarithm of a ratio by the inverse hyperbolic tangent series

For `0 ≤ u < 1`, `log ((1 + u) / (1 - u)) = 2 * u * ∑ j, (u ^ 2) ^ j / (2 * j + 1)`
(`Real.hasSum_log_sub_log_of_abs_lt_one`). The real function `atanhH w n y`, obtained from `y` by
the steps `y ↦ 1 / (2 * j + 1) + w * y` for `j = n - 1, …, 0`, equals
`∑ j < n, w ^ j / (2 * j + 1) + y * w ^ n`: with `y = 0` a partial sum, with
`y = 2 / (2 * n + 1)` and `w ≤ 1 / 2` an upper bound of the whole series (geometric tail). The
same steps on natural numbers at the scale `2 ^ W`, rounded down and up, give lower and upper
bounds of `log (p / q) * 2 ^ W` for natural numbers `q ≤ p ≤ 2 * q`, with
`u = (p - q) / (p + q) ≤ 1 / 3`.

## Main statements

* `Auctions.FixedPoint.atanhH_eq`, `Auctions.FixedPoint.two_mul_atanhH_le_log`,
  `Auctions.FixedPoint.log_le_two_mul_atanhH`.
* `Auctions.FixedPoint.atanhHornerLo_le`, `Auctions.FixedPoint.le_atanhHornerHi`.
* `Auctions.FixedPoint.logRatioLo_le`, `Auctions.FixedPoint.le_logRatioHi`.
-/

namespace Auctions.FixedPoint

/-- The Horner form of `∑ j < n, w ^ j / (2 * j + 1) + y * w ^ n`. -/
noncomputable def atanhH (w : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ) (fun y => y)
    (fun j ih y => ih (1 / (2 * (j : ℝ) + 1) + w * y)) n y

/-- The Horner steps at the scale `2 ^ W`, rounded down:
`h ↦ ⌊2 ^ W / (2 * j + 1)⌋ + ⌊w * h / 2 ^ W⌋`. -/
def atanhHornerLo (W w n h : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h)
    (fun j ih h => ih (Nat.add (Nat.div (Nat.shiftLeft 1 W) (Nat.succ (Nat.mul 2 j)))
      (Nat.shiftRight (Nat.mul w h) W))) n h

/-- The Horner steps at the scale `2 ^ W`, rounded up. -/
def atanhHornerHi (W w n h : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h)
    (fun j ih h => ih (Nat.add (divUp (Nat.shiftLeft 1 W) (Nat.succ (Nat.mul 2 j)))
      (shrUp (Nat.mul w h) W))) n h

/-- Lower bound of `log ((1 + u) / (1 - u)) * 2 ^ W` from `U ≤ u * 2 ^ W`, with `J` terms. -/
def logULo (W J U : ℕ) : ℕ :=
  Nat.shiftRight (Nat.mul (Nat.mul 2 U) (atanhHornerLo W (Nat.shiftRight (Nat.mul U U) W) J 0)) W

/-- Upper bound of `log ((1 + u) / (1 - u)) * 2 ^ W` from `u * 2 ^ W ≤ U`, `u ^ 2 ≤ 1 / 2`. -/
def logUHi (W J U : ℕ) : ℕ :=
  shrUp (Nat.mul (Nat.mul 2 U) (atanhHornerHi W (shrUp (Nat.mul U U) W) J
    (divUp (Nat.shiftLeft 2 W) (Nat.succ (Nat.mul 2 J))))) W

/-- Lower bound of `log (p / q) * 2 ^ W`, for `0 < q ≤ p`. -/
def logRatioLo (W J p q : ℕ) : ℕ :=
  logULo W J (Nat.div (Nat.shiftLeft (Nat.sub p q) W) (Nat.add p q))

/-- Upper bound of `log (p / q) * 2 ^ W`, for `0 < q ≤ p ≤ 2 * q`. -/
def logRatioHi (W J p q : ℕ) : ℕ :=
  logUHi W J (divUp (Nat.shiftLeft (Nat.sub p q) W) (Nat.add p q))

variable {W J w n h p q : ℕ} {u ω z : ℝ}

@[simp] theorem atanhH_zero (ω z : ℝ) : atanhH ω 0 z = z := rfl
theorem atanhH_succ (ω : ℝ) (n : ℕ) (z : ℝ) :
    atanhH ω (n + 1) z = atanhH ω n (1 / (2 * (n : ℝ) + 1) + ω * z) := rfl
@[simp] theorem atanhHornerLo_zero (W w h : ℕ) : atanhHornerLo W w 0 h = h := rfl
theorem atanhHornerLo_succ (W w n h : ℕ) : atanhHornerLo W w (n + 1) h =
    atanhHornerLo W w n (1 <<< W / (2 * n + 1) + (w * h) >>> W) := rfl
@[simp] theorem atanhHornerHi_zero (W w h : ℕ) : atanhHornerHi W w 0 h = h := rfl
theorem atanhHornerHi_succ (W w n h : ℕ) : atanhHornerHi W w (n + 1) h =
    atanhHornerHi W w n (divUp (1 <<< W) (2 * n + 1) + shrUp (w * h) W) := rfl

/-- Proof: induction on `n` for all `z`; `atanhH_succ`, the induction hypothesis at
`1 / (2 * n + 1) + ω * z`, `Finset.sum_range_succ`, `pow_succ`, `ring`. -/
theorem atanhH_eq (ω : ℝ) (n : ℕ) (z : ℝ) :
    atanhH ω n z = ∑ j ∈ Finset.range n, ω ^ j / (2 * (j : ℝ) + 1) + z * ω ^ n := by
  sorry

/-- Proof: `Real.hasSum_log_sub_log_of_abs_lt_one` (with `abs_of_nonneg`) has nonnegative terms
`2 * (1 / (2 * k + 1)) * u ^ (2 * k + 1)`, so `sum_le_hasSum` bounds the partial sum by
`log (1 + u) - log (1 - u) = log ((1 + u) / (1 - u))` (`Real.log_div`). By `atanhH_eq` with
`z = 0` and `Finset.mul_sum`, `pow_mul`, `pow_succ`, the left side is that partial sum. -/
theorem two_mul_atanhH_le_log (h0 : 0 ≤ u) (h1 : u < 1) (n : ℕ) :
    2 * u * atanhH (u ^ 2) n 0 ≤ Real.log ((1 + u) / (1 - u)) := by
  sorry

/-- Proof: `u < 1` since `u ^ 2 ≤ 1 / 2`. With `f k = 2 * (1 / (2 * k + 1)) * u ^ (2 * k + 1)`
and `HasSum f (log (1 + u) - log (1 - u))`, the tail `∑' k, f (k + n)`
(`sum_add_tsum_nat_add`, `HasSum.tsum_eq`) is at most
`∑' k, 2 * u * (u ^ 2) ^ n / (2 * n + 1) * (u ^ 2) ^ k` (`tsum_le_tsum`, termwise since
`2 * (k + n) + 1 ≥ 2 * n + 1`), which is `2 * u * (u ^ 2) ^ n / (2 * n + 1) / (1 - u ^ 2)`
(`tsum_geometric_of_lt_one`, `tsum_mul_left`) and `1 / (1 - u ^ 2) ≤ 2`. `atanhH_eq` identifies
the right side. -/
theorem log_le_two_mul_atanhH (h0 : 0 ≤ u) (h1 : u ^ 2 ≤ 1 / 2) (n : ℕ) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u * atanhH (u ^ 2) n (2 / (2 * (n : ℝ) + 1)) := by
  sorry

/-- Proof: induction on `n` for all `h`, `z`. Step: `atanhHornerLo_succ`
(`Nat.shiftLeft_eq`, `Nat.shiftRight_eq_div_pow`), `atanhH_succ`; the new value is at most
`(1 / (2 * n + 1) + ω * z) * 2 ^ W` by `Nat.cast_div_le` (twice), `hw`, `hh`, `mul_le_mul`. -/
theorem atanhHornerLo_le (hω : 0 ≤ ω) (hz : 0 ≤ z) (hw : (w : ℝ) ≤ ω * 2 ^ W)
    (hh : (h : ℝ) ≤ z * 2 ^ W) : (atanhHornerLo W w n h : ℝ) ≤ atanhH ω n z * 2 ^ W := by
  sorry

/-- Proof: as `atanhHornerLo_le`, with `le_divUp_mul` and `le_shrUp_mul` cast to `ℝ`. -/
theorem le_atanhHornerHi (hω : 0 ≤ ω) (hz : 0 ≤ z) (hw : ω * 2 ^ W ≤ (w : ℝ))
    (hh : z * 2 ^ W ≤ (h : ℝ)) : atanhH ω n z * 2 ^ W ≤ (atanhHornerHi W w n h : ℝ) := by
  sorry

/-- Proof: `u = (p - q) / (p + q)` satisfies `0 ≤ u < 1` and `(1 + u) / (1 - u) = p / q`
(`field_simp`). `U = ⌊(p - q) * 2 ^ W / (p + q)⌋ ≤ u * 2 ^ W` (`Nat.cast_div_le`,
`Nat.cast_sub hpq`), `⌊U * U / 2 ^ W⌋ ≤ u ^ 2 * 2 ^ W`; `atanhHornerLo_le` with `z = 0`,
`h = 0`; the last shift rounds down (`shr_mul_le`); `two_mul_atanhH_le_log`. -/
theorem logRatioLo_le (hq : 0 < q) (hpq : q ≤ p) :
    (logRatioLo W J p q : ℝ) ≤ Real.log ((p : ℝ) / q) * 2 ^ W := by
  sorry

/-- Proof: as `logRatioLo_le`, rounding up: `u * 2 ^ W ≤ U` (`le_divUp_mul`),
`u ^ 2 * 2 ^ W ≤ shrUp (U * U) W` (`le_shrUp_mul`),
`2 / (2 * J + 1) * 2 ^ W ≤ divUp (2 * 2 ^ W) (2 * J + 1)`, `le_atanhHornerHi`, and
`log_le_two_mul_atanhH`, whose hypothesis holds because `p ≤ 2 * q` gives `u ≤ 1 / 3`. -/
theorem le_logRatioHi (hq : 0 < q) (hpq : q ≤ p) (hp : p ≤ 2 * q) :
    Real.log ((p : ℝ) / q) * 2 ^ W ≤ (logRatioHi W J p q : ℝ) := by
  sorry

example : logRatioLo 30 20 2 1 = 744261116 ∧ logRatioHi 30 20 2 1 = 744261121 ∧
    logRatioLo 30 20 3 2 = 435364842 ∧ logRatioHi 30 20 3 2 = 435364846 := by decide +kernel

end Auctions.FixedPoint
