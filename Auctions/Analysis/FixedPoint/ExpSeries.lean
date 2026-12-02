/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.FixedPoint.Round
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential series in Horner form, with directed rounding

The real function `expH t n y`, obtained from `y` by the steps `y ↦ 1 + t * y / j` for
`j = n, …, 1`, equals `∑ m < n, t ^ m / m! + y * t ^ n / n!`. With `y = 1` it is a partial sum of
the exponential series, a lower bound of `exp t` for `0 ≤ t`; with `y = 2` and at least one step
(`expH t (n + 1) 2`) it is an upper bound of `exp t` for `0 ≤ t ≤ 1` (`Real.exp_bound'`; with no
step the value is `2`, which is less than `exp 1`). The same steps on natural numbers at the
scale `2 ^ W`, rounded down (`expHornerLo`) or up (`expHornerHi`), bound `expH` from below and
above; so do the repeated squarings `sqDown`, `sqUp` for the power `x ^ 2 ^ n`. The loops are
written with `Nat.rec`, which the kernel reduces with fewer steps than the compiled form of a
recursive definition; their unfolding equations are the `rfl` lemmas below.

## Main statements

* `Auctions.FixedPoint.expH_eq`, `Auctions.FixedPoint.expH_le_exp`,
  `Auctions.FixedPoint.exp_le_expH`.
* `Auctions.FixedPoint.expHornerLo_le`, `Auctions.FixedPoint.le_expHornerHi`.
* `Auctions.FixedPoint.sqDown_le`, `Auctions.FixedPoint.le_sqUp`.
-/

namespace Auctions.FixedPoint

/-- The Horner form of the exponential series: the steps `y ↦ 1 + t * y / j`, `j = n, …, 1`. -/
noncomputable def expH (t : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  Nat.rec (motive := fun _ => ℝ → ℝ) (fun y => y)
    (fun j ih y => ih (1 + t * y / ((j : ℝ) + 1))) n y

/-- The Horner steps at the scale `2 ^ W`, rounded down: `h ↦ 2 ^ W + ⌊⌊T * h / 2 ^ W⌋ / j⌋`. -/
def expHornerLo (W T n h : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h)
    (fun j ih h => ih (Nat.add (Nat.shiftLeft 1 W)
      (Nat.div (Nat.shiftRight (Nat.mul T h) W) (Nat.succ j)))) n h

/-- The Horner steps at the scale `2 ^ W`, rounded up. -/
def expHornerHi (W T n h : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun h => h)
    (fun j ih h => ih (Nat.add (Nat.shiftLeft 1 W)
      (divUp (shrUp (Nat.mul T h) W) (Nat.succ j)))) n h

/-- `n` squarings at the scale `2 ^ W`, rounded down. -/
def sqDown (W n y : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun y => y)
    (fun _ ih y => ih (Nat.shiftRight (Nat.mul y y) W)) n y

/-- `n` squarings at the scale `2 ^ W`, rounded up. -/
def sqUp (W n y : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun y => y) (fun _ ih y => ih (shrUp (Nat.mul y y) W)) n y

variable {W T n h y : ℕ} {t x z : ℝ}

@[simp] theorem expH_zero (t z : ℝ) : expH t 0 z = z := rfl
theorem expH_succ (t : ℝ) (n : ℕ) (z : ℝ) :
    expH t (n + 1) z = expH t n (1 + t * z / ((n : ℝ) + 1)) := rfl
@[simp] theorem expHornerLo_zero (W T h : ℕ) : expHornerLo W T 0 h = h := rfl
theorem expHornerLo_succ (W T n h : ℕ) : expHornerLo W T (n + 1) h =
    expHornerLo W T n (1 <<< W + (T * h) >>> W / (n + 1)) := rfl
@[simp] theorem expHornerHi_zero (W T h : ℕ) : expHornerHi W T 0 h = h := rfl
theorem expHornerHi_succ (W T n h : ℕ) : expHornerHi W T (n + 1) h =
    expHornerHi W T n (1 <<< W + divUp (shrUp (T * h) W) (n + 1)) := rfl
@[simp] theorem sqDown_zero (W y : ℕ) : sqDown W 0 y = y := rfl
theorem sqDown_succ (W n y : ℕ) : sqDown W (n + 1) y = sqDown W n (Nat.shiftRight (y * y) W) := rfl
@[simp] theorem sqUp_zero (W y : ℕ) : sqUp W 0 y = y := rfl
theorem sqUp_succ (W n y : ℕ) : sqUp W (n + 1) y = sqUp W n (shrUp (y * y) W) := rfl

/-- The closed form of the Horner steps. Proof: induction on `n` for all `z`; in the step use
`expH_succ`, the induction hypothesis at `1 + t * z / (n + 1)`, `Finset.sum_range_succ`,
`Nat.factorial_succ`, `pow_succ`, then `field_simp` and `ring`. -/
theorem expH_eq (t : ℝ) (n : ℕ) (z : ℝ) :
    expH t n z =
      ∑ m ∈ Finset.range n, t ^ m / (m.factorial : ℝ) + z * t ^ n / (n.factorial : ℝ) := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    rw [expH_succ, ih, Finset.sum_range_succ, Nat.factorial_succ, pow_succ]
    push_cast
    have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Proof: by `expH_eq`, `expH t n 1 = ∑ m < n + 1, t ^ m / m!` (`Finset.sum_range_succ`,
`one_mul`), and `Real.sum_le_exp_of_nonneg ht (n + 1)`. -/
theorem expH_le_exp (ht : 0 ≤ t) (n : ℕ) : expH t n 1 ≤ Real.exp t := by
  rw [expH_eq, one_mul, ← Finset.sum_range_succ]
  exact Real.sum_le_exp_of_nonneg ht (n + 1)

/-- Proof: `Real.exp_bound' ht0 ht1 (Nat.succ_pos n)` bounds `exp t` by
`∑ m < n + 1, t ^ m / m! + t ^ (n + 1) * (n + 2) / ((n + 1)! * (n + 1))`; `expH_eq` and
`(n + 2) / (n + 1) ≤ 2` (`div_le_iff₀`, `pow_nonneg`) finish. -/
theorem exp_le_expH (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (n : ℕ) : Real.exp t ≤ expH t (n + 1) 2 := by
  have hb := Real.exp_bound' ht0 ht1 (Nat.succ_pos n)
  rw [expH_eq]
  refine hb.trans (add_le_add_right ?_ _)
  have hf : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have htp : 0 ≤ t ^ (n + 1) := pow_nonneg ht0 _
  simp only [Nat.succ_eq_add_one]
  push_cast
  rw [div_le_div_iff₀ (by positivity) hf]
  have : t ^ (n + 1) * ((n : ℝ) + 1 + 1) ≤ 2 * t ^ (n + 1) * ((n : ℝ) + 1) := by nlinarith
  nlinarith

/-- Proof: induction on `n` for all `h`, `z`. Step: `expHornerLo_succ`
(`Nat.shiftLeft_eq`, `Nat.shiftRight_eq_div_pow`), `expH_succ`; the new
value satisfies `2 ^ W + ⌊⌊T * h / 2 ^ W⌋ / (n + 1)⌋ ≤ (1 + t * z / (n + 1)) * 2 ^ W` by
`Nat.cast_div_le` twice, `hT`, `hh` and `mul_le_mul`; the new `z` is nonnegative. -/
theorem expHornerLo_le (ht : 0 ≤ t) (hz : 0 ≤ z) (hT : (T : ℝ) ≤ t * 2 ^ W)
    (hh : (h : ℝ) ≤ z * 2 ^ W) : (expHornerLo W T n h : ℝ) ≤ expH t n z * 2 ^ W := by
  induction n generalizing h z with
  | zero => simpa using hh
  | succ n ih =>
    rw [expHornerLo_succ, expH_succ]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hW : (0 : ℝ) < 2 ^ W := by positivity
    refine ih (by positivity) ?_
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul]
    push_cast
    have h1 : (((T * h / 2 ^ W / (n + 1) : ℕ)) : ℝ) ≤ ((T * h / 2 ^ W : ℕ) : ℝ) / ((n : ℝ) + 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := T * h / 2 ^ W) (n := n + 1)
      simpa using this
    have h2 : ((T * h / 2 ^ W : ℕ) : ℝ) ≤ (T : ℝ) * h / 2 ^ W := by
      have := Nat.cast_div_le (α := ℝ) (m := T * h) (n := 2 ^ W)
      simpa using this
    have h3 : (T : ℝ) * h ≤ t * z * 2 ^ W * 2 ^ W := by
      have := mul_le_mul hT hh (Nat.cast_nonneg _) (by positivity)
      nlinarith
    have h4 : (T : ℝ) * h / 2 ^ W ≤ t * z * 2 ^ W := by
      rw [div_le_iff₀ hW]; exact h3
    have h5 : ((T * h / 2 ^ W : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ t * z * 2 ^ W / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (h2.trans h4) hn.le
    have h6 : (1 + t * z / ((n : ℝ) + 1)) * 2 ^ W = 2 ^ W + t * z * 2 ^ W / ((n : ℝ) + 1) := by
      field_simp
    rw [h6]
    linarith

/-- Proof: induction on `n` for all `h`, `z`, as `expHornerLo_le`, with `le_shrUp_mul` and
`le_divUp_mul` (cast to `ℝ`) for the two roundings up. -/
theorem le_expHornerHi (ht : 0 ≤ t) (hz : 0 ≤ z) (hT : t * 2 ^ W ≤ (T : ℝ))
    (hh : z * 2 ^ W ≤ (h : ℝ)) : expH t n z * 2 ^ W ≤ (expHornerHi W T n h : ℝ) := by
  induction n generalizing h z with
  | zero => simpa using hh
  | succ n ih =>
    rw [expHornerHi_succ, expH_succ]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hW : (0 : ℝ) < 2 ^ W := by positivity
    refine ih (by positivity) ?_
    rw [Nat.shiftLeft_eq, one_mul]
    push_cast
    have h1 : ((T * h : ℕ) : ℝ) ≤ (shrUp (T * h) W : ℝ) * 2 ^ W := by
      exact_mod_cast le_shrUp_mul (T * h) W
    have h2 : (shrUp (T * h) W : ℝ) ≤ (divUp (shrUp (T * h) W) (n + 1) : ℝ) * ((n : ℝ) + 1) := by
      exact_mod_cast le_divUp_mul (shrUp (T * h) W) (Nat.succ_pos n)
    have h3 : t * z * 2 ^ W * 2 ^ W ≤ (T : ℝ) * h := by
      have := mul_le_mul hT hh (by positivity) (Nat.cast_nonneg _)
      nlinarith
    push_cast at h1
    have h4 : t * z * 2 ^ W ≤ (shrUp (T * h) W : ℝ) := by
      have := h3.trans h1
      exact le_of_mul_le_mul_right this hW
    have h5 : t * z * 2 ^ W / ((n : ℝ) + 1) ≤ (divUp (shrUp (T * h) W) (n + 1) : ℝ) := by
      rw [div_le_iff₀ hn]; exact h4.trans h2
    have h6 : (1 + t * z / ((n : ℝ) + 1)) * 2 ^ W = 2 ^ W + t * z * 2 ^ W / ((n : ℝ) + 1) := by
      field_simp
    rw [h6]
    linarith

/-- Proof: induction on `n` for all `y`, `x`. Step: `sqDown_succ`; by `shr_mul_le`,
`⌊y * y / 2 ^ W⌋ * 2 ^ W ≤ y * y ≤ (x * 2 ^ W) ^ 2`, so the new value is at most
`x ^ 2 * 2 ^ W`; the induction hypothesis at `x ^ 2` and `pow_succ`, `pow_mul` give
`(x ^ 2) ^ 2 ^ n = x ^ 2 ^ (n + 1)`. -/
theorem sqDown_le (hx : 0 ≤ x) (hy : (y : ℝ) ≤ x * 2 ^ W) :
    (sqDown W n y : ℝ) ≤ x ^ 2 ^ n * 2 ^ W := by
  induction n generalizing y x with
  | zero => simpa using hy
  | succ n ih =>
    have hp : x ^ 2 ^ (n + 1) = (x ^ 2) ^ 2 ^ n := by rw [← pow_mul, ← pow_succ']
    rw [sqDown_succ, hp]
    have hW : (0 : ℝ) < 2 ^ W := by positivity
    refine ih (by positivity) ?_
    have h1 : ((y * y) >>> W : ℕ) * 2 ^ W ≤ y * y := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _
    have h1' : (((y * y) >>> W : ℕ) : ℝ) * 2 ^ W ≤ (y : ℝ) * y := by exact_mod_cast h1
    have h2 : (y : ℝ) * y ≤ (x * 2 ^ W) * (x * 2 ^ W) :=
      mul_le_mul hy hy (Nat.cast_nonneg _) (by positivity)
    have h3 : (((y * y) >>> W : ℕ) : ℝ) * 2 ^ W ≤ (x ^ 2 * 2 ^ W) * 2 ^ W :=
      h1'.trans (h2.trans (le_of_eq (by ring)))
    exact le_of_mul_le_mul_right h3 hW

/-- Proof: as `sqDown_le`, with `le_shrUp_mul`. -/
theorem le_sqUp (hx : 0 ≤ x) (hy : x * 2 ^ W ≤ (y : ℝ)) :
    x ^ 2 ^ n * 2 ^ W ≤ (sqUp W n y : ℝ) := by
  induction n generalizing y x with
  | zero => simpa using hy
  | succ n ih =>
    have hp : x ^ 2 ^ (n + 1) = (x ^ 2) ^ 2 ^ n := by rw [← pow_mul, ← pow_succ']
    rw [sqUp_succ, hp]
    have hW : (0 : ℝ) < 2 ^ W := by positivity
    refine ih (by positivity) ?_
    have h1' : ((y * y : ℕ) : ℝ) ≤ (shrUp (y * y) W : ℝ) * 2 ^ W := by
      exact_mod_cast le_shrUp_mul (y * y) W
    push_cast at h1'
    have h2 : (x * 2 ^ W) * (x * 2 ^ W) ≤ (y : ℝ) * y :=
      mul_le_mul hy hy (by positivity) (hy.trans' (by positivity))
    have h3 : (x ^ 2 * 2 ^ W) * 2 ^ W ≤ (shrUp (y * y) W : ℝ) * 2 ^ W :=
      (le_of_eq (by ring)).trans (h2.trans h1')
    exact le_of_mul_le_mul_right h3 hW

example : expHornerLo 4 8 2 16 = 26 ∧ expHornerHi 4 8 2 32 = 28 ∧ sqDown 4 2 24 = 81 ∧
    sqUp 4 2 24 = 81 ∧ sqDown 4 1 25 = 39 ∧ sqUp 4 1 25 = 40 := by decide

end Auctions.FixedPoint
