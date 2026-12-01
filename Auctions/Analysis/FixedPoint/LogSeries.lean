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

* `Auctions.FixedPoint.atanhH_eq`, `Auctions.FixedPoint.hasSum_atanh_series`,
  `Auctions.FixedPoint.two_mul_atanhH_le_log`, `Auctions.FixedPoint.log_le_two_mul_atanhH`.
* `Auctions.FixedPoint.sub_sum_le_two_mul_of_geometric`: the tail of a series dominated by a
  geometric series of ratio at most `1 / 2`.
* `Auctions.FixedPoint.atanhHornerLo_le`, `Auctions.FixedPoint.le_atanhHornerHi`.
* `Auctions.FixedPoint.logULo_le`, `Auctions.FixedPoint.le_logUHi`,
  `Auctions.FixedPoint.logRatioLo_le`, `Auctions.FixedPoint.le_logRatioHi`.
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

/-- The series of `log ((1 + u) / (1 - u))`, with the terms written as in `atanhH_eq`. Proof:
`Real.hasSum_log_sub_log_of_abs_lt_one` (hypothesis by `abs_of_nonneg h0`), with
`Real.log_div` (`1 + u ≠ 0`, `1 - u ≠ 0`) for the sum, and termwise
`2 * (1 / (2 * j + 1)) * u ^ (2 * j + 1) = 2 * u * ((u ^ 2) ^ j / (2 * j + 1))`
(`pow_succ`, `pow_mul`, `ring`); `HasSum` is transported by `funext` and `▸` or by `convert`. -/
theorem hasSum_atanh_series (h0 : 0 ≤ u) (h1 : u < 1) :
    HasSum (fun j : ℕ => 2 * u * ((u ^ 2) ^ j / (2 * (j : ℝ) + 1)))
      (Real.log ((1 + u) / (1 - u))) := by
  sorry

/-- Proof: by `atanhH_eq` with `z = 0` and `Finset.mul_sum`, the left side is the partial sum
`∑ j < n, 2 * u * ((u ^ 2) ^ j / (2 * j + 1))` of `hasSum_atanh_series`, whose terms are
nonnegative; `sum_le_hasSum`. -/
theorem two_mul_atanhH_le_log (h0 : 0 ≤ u) (h1 : u < 1) (n : ℕ) :
    2 * u * atanhH (u ^ 2) n 0 ≤ Real.log ((1 + u) / (1 - u)) := by
  sorry

/-- The tail of a series whose terms from the index `n` are dominated by `c * ρ ^ j` with
`ρ ≤ 1 / 2`. Proof: `(hasSum_nat_add_iff' n).mpr hf` is the sum `L - ∑ i < n, f i` of the tail
`fun j => f (j + n)`; `(hasSum_geometric_of_lt_one hρ0 _).mul_left c` is the sum
`c * (1 - ρ)⁻¹` of the dominating series; `hasSum_le hle` compares them; `(1 - ρ)⁻¹ ≤ 2`
(`inv_le_comm₀` or `inv_le_of_inv_le₀`) and `hc`. -/
theorem sub_sum_le_two_mul_of_geometric {f : ℕ → ℝ} {L c ρ : ℝ} (hf : HasSum f L) (hc : 0 ≤ c)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 2) (n : ℕ) (hle : ∀ j, f (j + n) ≤ c * ρ ^ j) :
    L - ∑ i ∈ Finset.range n, f i ≤ 2 * c := by
  sorry

/-- The tail of the series of `log ((1 + u) / (1 - u))` from the index `n`. Proof: `u < 1`
since `u ^ 2 ≤ 1 / 2` (`abs_lt_one` or `nlinarith`); `sub_sum_le_two_mul_of_geometric` with
`hasSum_atanh_series`, `ρ = u ^ 2`, `c = 2 * u * ((u ^ 2) ^ n / (2 * n + 1))`: termwise
`2 * u * ((u ^ 2) ^ (j + n) / (2 * (j + n) + 1)) ≤ c * (u ^ 2) ^ j` because
`2 * n + 1 ≤ 2 * (j + n) + 1` (`pow_add`, `div_le_div_of_nonneg_left`, `Nat.cast_add`). -/
theorem log_sub_sum_le (h0 : 0 ≤ u) (h1 : u ^ 2 ≤ 1 / 2) (n : ℕ) :
    Real.log ((1 + u) / (1 - u)) -
        ∑ j ∈ Finset.range n, 2 * u * ((u ^ 2) ^ j / (2 * (j : ℝ) + 1)) ≤
      2 * (2 * u * ((u ^ 2) ^ n / (2 * (n : ℝ) + 1))) := by
  sorry

/-- Proof: `atanhH_eq` and `Finset.mul_sum` turn the right side into
`∑ j < n, 2 * u * ((u ^ 2) ^ j / (2 * j + 1)) + 2 * u * (2 / (2 * n + 1) * (u ^ 2) ^ n)`;
`log_sub_sum_le` and `ring_nf` (or `linarith` after rewriting the last term). -/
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

/-- Proof: unfold `logULo` (`Nat.shiftRight_eq_div_pow`). `w = ⌊U * U / 2 ^ W⌋` satisfies
`w ≤ u ^ 2 * 2 ^ W` (`Nat.cast_div_le`, `hU` squared, `div_le_iff₀`); `atanhHornerLo_le` with
`ω = u ^ 2`, `z = 0`, `h = 0` bounds `H = atanhHornerLo W w J 0` by `atanhH (u ^ 2) J 0 * 2 ^ W`;
`shr_mul_le` (cast) gives `value * 2 ^ W ≤ 2 * U * H ≤ 2 * (u * 2 ^ W) * (atanhH .. * 2 ^ W)`
(`mul_le_mul`, with `0 ≤ H` and `0 ≤ u * 2 ^ W`); cancel `2 ^ W`; `two_mul_atanhH_le_log`. -/
theorem logULo_le {U : ℕ} (h0 : 0 ≤ u) (h1 : u < 1) (hU : (U : ℝ) ≤ u * 2 ^ W) :
    (logULo W J U : ℝ) ≤ Real.log ((1 + u) / (1 - u)) * 2 ^ W := by
  sorry

/-- Proof: as `logULo_le`, rounding up: `u ^ 2 * 2 ^ W ≤ shrUp (U * U) W` (`le_shrUp_mul`),
`2 / (2 * J + 1) * 2 ^ W ≤ divUp (2 <<< W) (2 * J + 1)` (`le_divUp_mul`, `shl_two`),
`le_atanhHornerHi` with `z = 2 / (2 * J + 1)`, the last `le_shrUp_mul`, and
`log_le_two_mul_atanhH`. -/
theorem le_logUHi {U : ℕ} (h0 : 0 ≤ u) (h1 : u ^ 2 ≤ 1 / 2) (hU : u * 2 ^ W ≤ (U : ℝ)) :
    Real.log ((1 + u) / (1 - u)) * 2 ^ W ≤ (logUHi W J U : ℝ) := by
  sorry

/-- Proof: `1 + (x - y) / (x + y) = 2 * x / (x + y)` and `1 - (x - y) / (x + y) =
2 * y / (x + y)`, with `x + y ≠ 0`, `y ≠ 0` (`field_simp`, `ring`). -/
theorem one_add_div_one_sub_eq {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) :
    (1 + (x - y) / (x + y)) / (1 - (x - y) / (x + y)) = x / y := by
  sorry

/-- Proof: `div_le_iff₀` with `0 < x + y`, `linarith`. -/
theorem sub_div_add_le_third {x y : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hx : x ≤ 2 * y) :
    (x - y) / (x + y) ≤ 1 / 3 := by
  sorry

/-- Proof: `u = (p - q) / (p + q)` satisfies `0 ≤ u < 1` (`div_nonneg`, `div_lt_one`) and
`(1 + u) / (1 - u) = p / q` (`one_add_div_one_sub_eq`). `U = ⌊(p - q) * 2 ^ W / (p + q)⌋ ≤
u * 2 ^ W` (`Nat.cast_div_le`, `Nat.shiftLeft_eq`, `Nat.cast_sub hpq`); `logULo_le`. -/
theorem logRatioLo_le (hq : 0 < q) (hpq : q ≤ p) :
    (logRatioLo W J p q : ℝ) ≤ Real.log ((p : ℝ) / q) * 2 ^ W := by
  sorry

/-- Proof: as `logRatioLo_le`, rounding up: `u * 2 ^ W ≤ U` (`le_divUp_mul`), and `le_logUHi`,
whose hypothesis holds because `u ≤ 1 / 3` (`sub_div_add_le_third`), so `u ^ 2 ≤ 1 / 9`. -/
theorem le_logRatioHi (hq : 0 < q) (hpq : q ≤ p) (hp : p ≤ 2 * q) :
    Real.log ((p : ℝ) / q) * 2 ^ W ≤ (logRatioHi W J p q : ℝ) := by
  sorry

example : logRatioLo 30 20 2 1 = 744261116 ∧ logRatioHi 30 20 2 1 = 744261121 ∧
    logRatioLo 30 20 3 2 = 435364842 ∧ logRatioHi 30 20 3 2 = 435364846 := by decide +kernel

end Auctions.FixedPoint
