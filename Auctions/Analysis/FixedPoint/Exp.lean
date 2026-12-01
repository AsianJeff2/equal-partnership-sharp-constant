/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.FixedPoint.Basic
import Auctions.Analysis.FixedPoint.ExpSeries

/-!
# The exponential of a fixed-point interval

`Ivl.expI a P` encloses `exp r` for every `r` in `a`. The exponential is increasing, so the lower
end is a lower bound of `exp` at `a.lo / 2 ^ P` and the upper end an upper bound at
`a.hi / 2 ^ P`; both are computed with natural numbers only. For an argument `v / 2 ^ P ≥ 0` the
number of squarings `k = k0 + (Nat.log2 v + 1 - P)` (truncated subtraction; `Nat.log2 v + 1` is
the number of binary digits of `v` for `0 < v`, and `1` for `v = 0`) makes
`t = v / 2 ^ (P + k) ≤ 1`; the Horner form of the exponential series is evaluated at `t` at the
scale `2 ^ (P + k + g)` (`g` guard bits, the reduced argument is exact), with rounding down from
the start value `1` for the lower bound and rounding up from the start value `2` for the upper
bound, and the result is squared `k` times and rounded to the scale `2 ^ P`. A negative argument
is handled by the reciprocal. The parameters `k0`, `N` (the series runs `N + 1` Horner steps),
`g` affect the width of the result, not its validity (`Ivl.expWith_sound`); `Ivl.expI` fixes
them as functions of `P`.

## Main statements

* `Auctions.FixedPoint.Ivl.expWith_sound`: the enclosure for all parameters and all arguments.
* `Auctions.FixedPoint.Ivl.exp_sound`: the enclosure for the default parameters.
-/

namespace Auctions.FixedPoint

/-- Lower bound of `exp (t * 2 ^ k) * 2 ^ W` from `T ≤ t * 2 ^ W`. -/
def expCoreLo (W k N T : ℕ) : ℕ :=
  sqDown W k (expHornerLo W T (Nat.succ N) (Nat.shiftLeft 1 W))

/-- Upper bound of `exp (t * 2 ^ k) * 2 ^ W` from `t * 2 ^ W ≤ T`, `t ≤ 1`. -/
def expCoreHi (W k N T : ℕ) : ℕ :=
  sqUp W k (expHornerHi W T (Nat.succ N) (Nat.shiftLeft 2 W))

/-- The number of squarings for the argument `v / 2 ^ P`: `k0 + (Nat.log2 v + 1 - P)`, with
truncated subtraction. -/
def expK (P k0 v : ℕ) : ℕ := Nat.add k0 (Nat.sub (Nat.succ (Nat.log2 v)) P)

/-- Lower bound of `exp (v / 2 ^ P) * 2 ^ (P + k + g)`. -/
def expNatLo (P N g k v : ℕ) : ℕ := expCoreLo (Nat.add (Nat.add P k) g) k N (Nat.shiftLeft v g)

/-- Upper bound of `exp (v / 2 ^ P) * 2 ^ (P + k + g)`, for `v ≤ 2 ^ (P + k)`. -/
def expNatHi (P N g k v : ℕ) : ℕ := expCoreHi (Nat.add (Nat.add P k) g) k N (Nat.shiftLeft v g)

/-- Lower bound of `exp (x / 2 ^ P) * 2 ^ P`. -/
def expDown (P k0 N g : ℕ) (x : ℤ) : ℤ :=
  Int.casesOn (motive := fun _ => ℤ) x
    (fun v => Int.ofNat
      (Nat.shiftRight (expNatLo P N g (expK P k0 v) v) (Nat.add (expK P k0 v) g)))
    (fun v => Int.ofNat
      (Nat.div (Nat.shiftLeft 1 (Nat.add P (Nat.add (Nat.add P (expK P k0 (Nat.succ v))) g)))
        (expNatHi P N g (expK P k0 (Nat.succ v)) (Nat.succ v))))

/-- Upper bound of `exp (x / 2 ^ P) * 2 ^ P`. -/
def expUp (P k0 N g : ℕ) (x : ℤ) : ℤ :=
  Int.casesOn (motive := fun _ => ℤ) x
    (fun v => Int.ofNat (shrUp (expNatHi P N g (expK P k0 v) v) (Nat.add (expK P k0 v) g)))
    (fun v => Int.ofNat
      (divUp (Nat.shiftLeft 1 (Nat.add P (Nat.add (Nat.add P (expK P k0 (Nat.succ v))) g)))
        (expNatLo P N g (expK P k0 (Nat.succ v)) (Nat.succ v))))

/-- The exponential with `k0` base squarings, `N + 1` Horner steps and `g` guard bits. -/
def Ivl.expWith (a : Ivl) (P k0 N g : ℕ) : Ivl := ⟨expDown P k0 N g a.lo, expUp P k0 N g a.hi⟩

/-- The exponential with the default parameters: `k0 = 8` base squarings, `N = P / 9 + 1`, that
is `P / 9 + 2` Horner steps, and `g = 10` guard bits. -/
def Ivl.expI (a : Ivl) (P : ℕ) : Ivl := a.expWith P 8 (Nat.succ (Nat.div P 9)) 10

variable {P k0 N g W k T v : ℕ} {a : Ivl} {r t : ℝ} {x : ℤ}

/-- Proof: `expHornerLo_le ht zero_le_one hT` with `h = 2 ^ W = 1 * 2 ^ W` (`Nat.shiftLeft_eq`)
and `expH_le_exp ht` give `Horner ≤ exp t * 2 ^ W`; `sqDown_le` with `x = exp t` gives
`≤ exp t ^ 2 ^ k * 2 ^ W`; `Real.exp_nat_mul` (with `mul_comm`, `Nat.cast_pow`) rewrites the
power as `exp (t * 2 ^ k)`. -/
theorem expCoreLo_le (ht : 0 ≤ t) (hT : (T : ℝ) ≤ t * 2 ^ W) :
    (expCoreLo W k N T : ℝ) ≤ Real.exp (t * 2 ^ k) * 2 ^ W := by
  have h1 : (expHornerLo W T (N + 1) (Nat.shiftLeft 1 W) : ℝ) ≤ expH t (N + 1) 1 * 2 ^ W :=
    expHornerLo_le ht zero_le_one hT (by rw [shl_one]; push_cast; simp)
  have h2 : (expHornerLo W T (N + 1) (Nat.shiftLeft 1 W) : ℝ) ≤ Real.exp t * 2 ^ W :=
    h1.trans (by gcongr; exact expH_le_exp ht _)
  have h3 := sqDown_le (n := k) (Real.exp_pos t).le h2
  have h4 : Real.exp t ^ 2 ^ k = Real.exp (t * 2 ^ k) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [h4] at h3
  exact h3

/-- Proof: as `expCoreLo_le`, with `le_expHornerHi` (start value `2 * 2 ^ W`),
`exp_le_expH ht0 ht1 N` and `le_sqUp`. -/
theorem le_expCoreHi (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hT : t * 2 ^ W ≤ (T : ℝ)) :
    Real.exp (t * 2 ^ k) * 2 ^ W ≤ (expCoreHi W k N T : ℝ) := by
  have h1 : expH t (N + 1) 2 * 2 ^ W ≤ (expHornerHi W T (N + 1) (Nat.shiftLeft 2 W) : ℝ) :=
    le_expHornerHi ht0 zero_le_two hT (by rw [shl_two]; push_cast; rw [pow_succ]; ring_nf; rfl)
  have h2 : Real.exp t * 2 ^ W ≤ (expHornerHi W T (N + 1) (Nat.shiftLeft 2 W) : ℝ) :=
    le_trans (by gcongr; exact exp_le_expH ht0 ht1 N) h1
  have h3 := le_sqUp (n := k) (Real.exp_pos t).le h2
  have h4 : Real.exp t ^ 2 ^ k = Real.exp (t * 2 ^ k) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [h4] at h3
  exact h3

/-- Proof: two inductions. `2 ^ W ≤ h → 2 ^ W ≤ expHornerLo W T n h` (each step returns
`2 ^ W + _`, `expHornerLo_succ`, `Nat.shiftLeft_eq`); `2 ^ W ≤ y → 2 ^ W ≤ sqDown W n y`
(`sqDown_succ`: `y * y ≥ 2 ^ W * 2 ^ W`, so `(y * y) / 2 ^ W ≥ 2 ^ W` by
`Nat.le_div_iff_mul_le`). -/
theorem pow_le_expCoreLo (W k N T : ℕ) : 2 ^ W ≤ expCoreLo W k N T := by
  have hH : ∀ n h, 2 ^ W ≤ h → 2 ^ W ≤ expHornerLo W T n h := by
    intro n
    induction n with
    | zero => intro h hh; exact hh
    | succ n ih =>
      intro h _
      rw [expHornerLo_succ]
      apply ih
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.le_add_right _ _
  have hS : ∀ n y, 2 ^ W ≤ y → 2 ^ W ≤ sqDown W n y := by
    intro n
    induction n with
    | zero => intro y hy; exact hy
    | succ n ih =>
      intro y hy
      rw [sqDown_succ]
      apply ih
      show 2 ^ W ≤ (y * y) >>> W
      rw [Nat.shiftRight_eq_div_pow, Nat.le_div_iff_mul_le (Nat.two_pow_pos W)]
      exact Nat.mul_le_mul hy hy
  exact hS _ _ (hH _ _ (by rw [shl_one]))

/-- Proof: `Nat.lt_log2_self : v < 2 ^ (v.log2 + 1)` and `Nat.pow_le_pow_right`, since
`v.log2 + 1 ≤ P + (k0 + (v.log2 + 1 - P))` (`omega`). -/
theorem le_expK (P k0 v : ℕ) : v ≤ 2 ^ (P + expK P k0 v) := by
  refine (Nat.lt_log2_self (n := v)).le.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  show v.log2 + 1 ≤ P + (k0 + (v.log2 + 1 - P))
  omega

/-- The reduced argument is exact. Proof: unfold `expNatLo` (`Nat.shiftLeft_eq`, casts); apply
`expCoreLo_le` with `W = P + k + g`, `t = v / 2 ^ (P + k) ≥ 0`: `T = v * 2 ^ g = t * 2 ^ W` and
`t * 2 ^ k = v / 2 ^ P` (`pow_add`, `field_simp`). -/
theorem expNatLo_le (P N g k v : ℕ) :
    (expNatLo P N g k v : ℝ) ≤ Real.exp ((v : ℝ) / 2 ^ P) * 2 ^ (P + k + g) := by
  show (expCoreLo (P + k + g) k N (v <<< g) : ℝ) ≤ _
  have hT : ((v <<< g : ℕ) : ℝ) ≤ (v : ℝ) / 2 ^ (P + k) * 2 ^ (P + k + g) := by
    rw [Nat.shiftLeft_eq]; push_cast
    apply le_of_eq; rw [pow_add (2 : ℝ) (P + k) g]; field_simp
  have h := expCoreLo_le (k := k) (N := N) (by positivity) hT
  have he : (v : ℝ) / 2 ^ (P + k) * 2 ^ k = (v : ℝ) / 2 ^ P := by
    rw [pow_add]; field_simp
  rwa [he] at h

/-- Proof: as `expNatLo_le`, with `le_expCoreHi`; `t = v / 2 ^ (P + k) ≤ 1` by `hv`
(`div_le_one`, `Nat.cast_le`, `Nat.cast_pow`). -/
theorem le_expNatHi (N g : ℕ) (hv : v ≤ 2 ^ (P + k)) :
    Real.exp ((v : ℝ) / 2 ^ P) * 2 ^ (P + k + g) ≤ (expNatHi P N g k v : ℝ) := by
  show _ ≤ (expCoreHi (P + k + g) k N (v <<< g) : ℝ)
  have hT : (v : ℝ) / 2 ^ (P + k) * 2 ^ (P + k + g) ≤ ((v <<< g : ℕ) : ℝ) := by
    rw [Nat.shiftLeft_eq]; push_cast
    apply le_of_eq; rw [pow_add (2 : ℝ) (P + k) g]; field_simp
  have ht1 : (v : ℝ) / 2 ^ (P + k) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hv
  have h := le_expCoreHi (k := k) (N := N) (by positivity) ht1 hT
  have he : (v : ℝ) / 2 ^ (P + k) * 2 ^ k = (v : ℝ) / 2 ^ P := by
    rw [pow_add]; field_simp
  rwa [he] at h

theorem pow_le_expNatLo (P N g k v : ℕ) : 2 ^ (P + k + g) ≤ expNatLo P N g k v :=
  pow_le_expCoreLo _ _ _ _

/-- The quotient rounded down bounds the reciprocal from below. Proof: `0 < D` over the reals
(from `hD`, `Real.exp_pos`); `Nat.cast_div_le` gives `⌊2 ^ (P + W) / D⌋ ≤ 2 ^ (P + W) / D`;
`div_le_iff₀`, `Real.exp_neg`, `pow_add`, and `hD` multiplied by `(exp y)⁻¹ * 2 ^ P ≥ 0`. -/
theorem div_le_exp_neg {D : ℕ} {y : ℝ} (hD : Real.exp y * 2 ^ W ≤ (D : ℝ)) :
    ((2 ^ (P + W) / D : ℕ) : ℝ) ≤ Real.exp (-y) * 2 ^ P := by
  have hE : 0 < Real.exp y * 2 ^ W := by positivity
  have hD0 : (0 : ℝ) < D := hE.trans_le hD
  refine Nat.cast_div_le.trans ?_
  rw [div_le_iff₀ hD0, Real.exp_neg]
  push_cast
  calc (2 : ℝ) ^ (P + W) = (Real.exp y)⁻¹ * 2 ^ P * (Real.exp y * 2 ^ W) := by
        rw [pow_add]; field_simp
    _ ≤ (Real.exp y)⁻¹ * 2 ^ P * D := by gcongr

/-- The quotient rounded up bounds the reciprocal from above. Proof: `le_divUp_mul _ hD0` cast to
`ℝ` gives `2 ^ (P + W) ≤ divUp (2 ^ (P + W)) D * D ≤ divUp (2 ^ (P + W)) D * (exp y * 2 ^ W)`;
`Real.exp_neg`, `pow_add`, and division by `exp y * 2 ^ W > 0`. -/
theorem exp_neg_le_divUp {D : ℕ} {y : ℝ} (hD0 : 0 < D) (hD : (D : ℝ) ≤ Real.exp y * 2 ^ W) :
    Real.exp (-y) * 2 ^ P ≤ (divUp (2 ^ (P + W)) D : ℝ) := by
  have hE : 0 < Real.exp y * 2 ^ W := by positivity
  have h1 : ((2 ^ (P + W) : ℕ) : ℝ) ≤ (divUp (2 ^ (P + W)) D : ℝ) * D := by
    exact_mod_cast le_divUp_mul _ hD0
  have h2 : (2 : ℝ) ^ (P + W) ≤ (divUp (2 ^ (P + W)) D : ℝ) * (Real.exp y * 2 ^ W) := by
    push_cast at h1
    exact h1.trans (by gcongr)
  rw [Real.exp_neg]
  calc (Real.exp y)⁻¹ * 2 ^ P = 2 ^ (P + W) / (Real.exp y * 2 ^ W) := by
        rw [pow_add]; field_simp
    _ ≤ _ := (div_le_iff₀ hE).2 h2

/-- The lower bound at a nonnegative endpoint. Proof: with `k = expK P k0 v`, the value is
`Int.ofNat (expNatLo P N g k v >>> (k + g))`; `shr_mul_le` (cast to `ℝ`) and `expNatLo_le` give
`value * 2 ^ (k + g) ≤ exp (v / 2 ^ P) * 2 ^ (P + k + g)`; cancel `2 ^ (k + g)` (`pow_add`). -/
theorem expDown_ofNat_le (P k0 N g v : ℕ) :
    ((expDown P k0 N g (Int.ofNat v) : ℤ) : ℝ) ≤ Real.exp ((v : ℝ) / 2 ^ P) * 2 ^ P := by
  show (((Nat.shiftRight (expNatLo P N g (expK P k0 v) v) (expK P k0 v + g) : ℕ) : ℤ) : ℝ) ≤ _
  have h2 := expNatLo_le P N g (expK P k0 v) v
  have h1 := shr_mul_le (expNatLo P N g (expK P k0 v) v) (expK P k0 v + g)
  generalize expK P k0 v = k at h1 h2 ⊢
  generalize expNatLo P N g k v = D at h1 h2 ⊢
  have h1' : ((Nat.shiftRight D (k + g) : ℕ) : ℝ) * 2 ^ (k + g) ≤ D := by exact_mod_cast h1
  rw [Int.cast_natCast]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ (k + g))
  calc ((Nat.shiftRight D (k + g) : ℕ) : ℝ) * 2 ^ (k + g) ≤ D := h1'
    _ ≤ Real.exp ((v : ℝ) / 2 ^ P) * 2 ^ (P + k + g) := h2
    _ = Real.exp ((v : ℝ) / 2 ^ P) * 2 ^ P * 2 ^ (k + g) := by ring

/-- The lower bound at a negative endpoint. Proof: with `k = expK P k0 (v + 1)` and
`W = P + k + g`, the value is `Int.ofNat (2 ^ (P + W) / D)` (`shl_one`) with
`D = expNatHi P N g k (v + 1)`; `le_expNatHi` (hypothesis by `le_expK`) and `div_le_exp_neg` at
`y = (v + 1) / 2 ^ P` (`neg_div`, `Nat.cast_succ`). -/
theorem expDown_negSucc_le (P k0 N g v : ℕ) :
    ((expDown P k0 N g (Int.negSucc v) : ℤ) : ℝ) ≤
      Real.exp (-((v : ℝ) + 1) / 2 ^ P) * 2 ^ P := by
  show (((Nat.shiftLeft 1 (P + (P + expK P k0 (v + 1) + g)) /
      expNatHi P N g (expK P k0 (v + 1)) (v + 1) : ℕ) : ℤ) : ℝ) ≤ _
  have hD := le_expNatHi (P := P) (k := expK P k0 (v + 1)) N g (le_expK P k0 (v + 1))
  generalize expK P k0 (v + 1) = k at hD ⊢
  rw [shl_one, Int.cast_natCast]
  have h := div_le_exp_neg (P := P) hD
  have he : -((v : ℝ) + 1) / 2 ^ P = -(((v + 1 : ℕ) : ℝ) / 2 ^ P) := by
    push_cast; ring
  rw [he]; exact h

/-- The upper bound at a nonnegative endpoint. Proof: as `expDown_ofNat_le`, with `le_expNatHi`
(hypothesis by `le_expK`) and `le_shrUp_mul`. -/
theorem le_expUp_ofNat (P k0 N g v : ℕ) :
    Real.exp ((v : ℝ) / 2 ^ P) * 2 ^ P ≤ ((expUp P k0 N g (Int.ofNat v) : ℤ) : ℝ) := by
  show _ ≤ (((shrUp (expNatHi P N g (expK P k0 v) v) (expK P k0 v + g) : ℕ) : ℤ) : ℝ)
  have h2 := le_expNatHi (P := P) (k := expK P k0 v) N g (le_expK P k0 v)
  have h1 := le_shrUp_mul (expNatHi P N g (expK P k0 v) v) (expK P k0 v + g)
  generalize expK P k0 v = k at h1 h2 ⊢
  generalize expNatHi P N g k v = D at h1 h2 ⊢
  have h1' : (D : ℝ) ≤ ((shrUp D (k + g) : ℕ) : ℝ) * 2 ^ (k + g) := by exact_mod_cast h1
  rw [Int.cast_natCast]
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ (k + g))
  calc Real.exp ((v : ℝ) / 2 ^ P) * 2 ^ P * 2 ^ (k + g)
        = Real.exp ((v : ℝ) / 2 ^ P) * 2 ^ (P + k + g) := by ring
    _ ≤ D := h2
    _ ≤ _ := h1'

/-- The upper bound at a negative endpoint. Proof: as `expDown_negSucc_le`, with `expNatLo_le`,
`pow_le_expNatLo` (the divisor is positive) and `exp_neg_le_divUp`. -/
theorem le_expUp_negSucc (P k0 N g v : ℕ) :
    Real.exp (-((v : ℝ) + 1) / 2 ^ P) * 2 ^ P ≤ ((expUp P k0 N g (Int.negSucc v) : ℤ) : ℝ) := by
  show _ ≤ (((divUp (Nat.shiftLeft 1 (P + (P + expK P k0 (v + 1) + g)))
      (expNatLo P N g (expK P k0 (v + 1)) (v + 1)) : ℕ) : ℤ) : ℝ)
  have hD := expNatLo_le P N g (expK P k0 (v + 1)) (v + 1)
  have hD0 := pow_le_expNatLo P N g (expK P k0 (v + 1)) (v + 1)
  generalize expK P k0 (v + 1) = k at hD hD0 ⊢
  rw [shl_one, Int.cast_natCast]
  have h := exp_neg_le_divUp (P := P) (lt_of_lt_of_le (Nat.two_pow_pos _) hD0) hD
  have he : -((v : ℝ) + 1) / 2 ^ P = -(((v + 1 : ℕ) : ℝ) / 2 ^ P) := by
    push_cast; ring
  rw [he]; exact h

/-- Proof: cases on `x`. `Int.ofNat v`: `expDown_ofNat_le` and `Real.exp_le_exp`, since
`v / 2 ^ P ≤ r` by `hx` (`div_le_iff₀`, `Int.cast_natCast`). `Int.negSucc v`:
`expDown_negSucc_le`, with `-(v + 1) / 2 ^ P ≤ r` by `hx` (`Int.cast_negSucc`). -/
theorem expDown_le (k0 N g : ℕ) (hx : (x : ℝ) ≤ r * 2 ^ P) :
    (expDown P k0 N g x : ℝ) ≤ Real.exp r * 2 ^ P := by
  cases x with
  | ofNat v =>
    refine (expDown_ofNat_le P k0 N g v).trans ?_
    gcongr
    rw [div_le_iff₀ (by positivity)]
    simpa using hx
  | negSucc v =>
    refine (expDown_negSucc_le P k0 N g v).trans ?_
    gcongr
    rw [div_le_iff₀ (by positivity)]
    rw [Int.cast_negSucc] at hx
    push_cast at hx
    linarith

/-- Proof: the mirror image of `expDown_le`, from `le_expUp_ofNat` and `le_expUp_negSucc`. -/
theorem le_expUp (k0 N g : ℕ) (hx : r * 2 ^ P ≤ (x : ℝ)) :
    Real.exp r * 2 ^ P ≤ (expUp P k0 N g x : ℝ) := by
  cases x with
  | ofNat v =>
    refine le_trans ?_ (le_expUp_ofNat P k0 N g v)
    gcongr
    rw [le_div_iff₀ (by positivity)]
    simpa using hx
  | negSucc v =>
    refine le_trans ?_ (le_expUp_negSucc P k0 N g v)
    gcongr
    rw [le_div_iff₀ (by positivity)]
    rw [Int.cast_negSucc] at hx
    push_cast at hx
    linarith

/-- The exponential interval contains the exponential, for all parameters. -/
theorem Ivl.expWith_sound (k0 N g : ℕ) (ha : a.Contains P r) :
    (a.expWith P k0 N g).Contains P (Real.exp r) :=
  ⟨expDown_le k0 N g ha.1, le_expUp k0 N g ha.2⟩

set_option linter.unusedVariables false in
/-- **Headline** The exponential interval contains the exponential. The two range conditions are
not used by the proof: the number of squarings adapts to the size of the endpoints. -/
theorem Ivl.exp_sound (ha : a.Contains P r) (hlo : -(128 * 2 ^ P : ℤ) ≤ a.lo)
    (hhi : a.hi ≤ 128 * 2 ^ P) : (a.expI P).Contains P (Real.exp r) :=
  Ivl.expWith_sound _ _ _ ha

example : (Ivl.ofRat 20 1).expI 20 = ⟨2850325, 2850326⟩ ∧
    (Ivl.ofRat 20 (-1)).expI 20 = ⟨385749, 385750⟩ ∧ (Ivl.ofRat 20 0).expI 20 = ⟨1048576, 1048576⟩ ∧
    (Ivl.ofRat 20 (-300)).expI 20 = ⟨0, 1⟩ ∧ (Ivl.ofRat 20 5).expI 20 = ⟨155622476, 155622478⟩ := by
  decide +kernel

end Auctions.FixedPoint
