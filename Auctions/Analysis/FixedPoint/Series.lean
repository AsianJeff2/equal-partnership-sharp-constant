/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.FixedPoint.Mul
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Truncated power series with a recursively computed coefficient

`Ivl.powerSeries P next z N c0` encloses the partial sum `∑ n < N, c n * x ^ n` when `z` encloses
`x`, `c0` encloses `c 0` and `next n` maps an enclosure of `c n` to an enclosure of `c (n + 1)`.
One loop carries the coefficient, the power of `z` and the sum. When the coefficients and `x` are
nonnegative the partial sums increase with `N`, so the lower end is a lower bound of the sum of
the whole series, and a bound of the tail gives an enclosure of the sum.

## Main statements

* `Auctions.FixedPoint.Ivl.powerSeries_sound`: the enclosure of the partial sum.
* `Auctions.FixedPoint.Ivl.powerSeries_lo_le`: the lower end and the sum of the series.
* `Auctions.FixedPoint.Ivl.powerSeries_contains_of_tail`: the enclosure of the sum of the series
  from a bound of its tail.
-/

namespace Auctions.FixedPoint.Ivl

/-- The interval `[1, 1]`. -/
def one (P : ℕ) : Ivl := ⟨Int.ofNat (Nat.shiftLeft 1 P), Int.ofNat (Nat.shiftLeft 1 P)⟩

/-- The loop of `powerSeries`, from the index `n`, the coefficient `c`, the power `zn` and the
sum `acc`, for `N` more terms. -/
def powerSeriesFrom (P : ℕ) (next : ℕ → Ivl → Ivl) (z : Ivl) (N n : ℕ) (c zn acc : Ivl) : Ivl :=
  Nat.rec (motive := fun _ => ℕ → Ivl → Ivl → Ivl → Ivl) (fun _ _ _ acc => acc)
    (fun _ ih n c zn acc => ih (Nat.succ n) (next n c) (zn.mul P z) (acc.add (c.mul P zn)))
    N n c zn acc

/-- The enclosure of `∑ n < N, c n * x ^ n`; the coefficient intervals are `c0`, `next 0 c0`,
`next 1 (next 0 c0)`, …. -/
def powerSeries (P : ℕ) (next : ℕ → Ivl → Ivl) (z : Ivl) (N : ℕ) (c0 : Ivl) : Ivl :=
  powerSeriesFrom P next z N 0 c0 (one P) zero

/-- The interval `a` with its upper end raised by `τ`. -/
def widenHi (a : Ivl) (τ : ℕ) : Ivl := ⟨a.lo, iadd a.hi (Int.ofNat τ)⟩

variable {P N : ℕ} {next : ℕ → Ivl → Ivl} {z c0 : Ivl} {c : ℕ → ℝ} {x L : ℝ}

@[simp] theorem powerSeriesFrom_zero (n : ℕ) (ci zn acc : Ivl) :
    powerSeriesFrom P next z 0 n ci zn acc = acc := rfl
theorem powerSeriesFrom_succ (N n : ℕ) (ci zn acc : Ivl) :
    powerSeriesFrom P next z (N + 1) n ci zn acc =
      powerSeriesFrom P next z N (n + 1) (next n ci) (zn.mul P z) (acc.add (ci.mul P zn)) := rfl

/-- Proof: `Nat.shiftLeft_eq`, `Int.ofNat_eq_coe`, `Nat.cast_pow`, `one_mul`. -/
theorem one_sound : (one P).Contains P 1 := by
  have hs : Nat.shiftLeft 1 P = 2 ^ P := by
    rw [show Nat.shiftLeft 1 P = 1 <<< P from rfl, Nat.shiftLeft_eq, one_mul]
  have h : ((one P).lo : ℝ) = 1 * 2 ^ P ∧ ((one P).hi : ℝ) = 1 * 2 ^ P := by
    simp only [one, hs, Int.ofNat_eq_natCast, one_mul, and_self]
    push_cast; rfl
  exact ⟨h.1.le, h.2.symm.le⟩

/-- Proof: `0 * 2 ^ P = 0` and both ends are `0`. -/
theorem zero_sound : zero.Contains P 0 := by
  simp [Contains, zero]

/-- Proof: induction on `N` for all `n`, `ci`, `zn`, `acc`, `A`. Step: `powerSeriesFrom_succ`;
the new state encloses `c (n + 1)` (`hnext`), `x ^ (n + 1)` (`mul_sound`, `pow_succ`) and
`A + c n * x ^ n` (`add_sound`, `mul_sound`); the induction hypothesis and
`Finset.sum_range_succ'` (with `Nat.add_succ`, `add_assoc`) rearrange the sum. -/
theorem powerSeriesFrom_sound
    (hnext : ∀ n ci, ci.Contains P (c n) → (next n ci).Contains P (c (n + 1)))
    (hz : z.Contains P x) (N n : ℕ) {ci zn acc : Ivl} {A : ℝ} (hc : ci.Contains P (c n))
    (hzn : zn.Contains P (x ^ n)) (hacc : acc.Contains P A) :
    (powerSeriesFrom P next z N n ci zn acc).Contains P
      (A + ∑ i ∈ Finset.range N, c (n + i) * x ^ (n + i)) := by
  induction N generalizing n ci zn acc A with
  | zero => simpa using hacc
  | succ N ih =>
    rw [powerSeriesFrom_succ]
    have h := ih (n + 1) (hnext n ci hc) (by rw [pow_succ]; exact mul_sound hzn hz)
      (add_sound hacc (mul_sound hc hzn))
    convert h using 1
    rw [Finset.sum_range_succ', add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.add_succ, Nat.succ_add]

/-- The enclosure of the partial sum. Proof: `powerSeriesFrom_sound` with `n = 0`, `A = 0`,
`one_sound` (`pow_zero`), `zero_sound`; `zero_add`. -/
theorem powerSeries_sound (hc0 : c0.Contains P (c 0))
    (hnext : ∀ n ci, ci.Contains P (c n) → (next n ci).Contains P (c (n + 1)))
    (hz : z.Contains P x) (N : ℕ) :
    (powerSeries P next z N c0).Contains P (∑ n ∈ Finset.range N, c n * x ^ n) := by
  have h := powerSeriesFrom_sound (A := 0) hnext hz N 0 hc0 (by rw [pow_zero]; exact one_sound)
    zero_sound
  simpa [powerSeries] using h

/-- For nonnegative terms the lower end bounds the sum of the series. Proof:
`powerSeries_sound` and `sum_le_hasSum` (terms `c n * x ^ n ≥ 0` by `mul_nonneg`,
`pow_nonneg`), then `mul_le_mul_of_nonneg_right`. -/
theorem powerSeries_lo_le (hc0 : c0.Contains P (c 0))
    (hnext : ∀ n ci, ci.Contains P (c n) → (next n ci).Contains P (c (n + 1)))
    (hz : z.Contains P x) (hc : ∀ n, 0 ≤ c n) (hx : 0 ≤ x)
    (hL : HasSum (fun n => c n * x ^ n) L) (N : ℕ) :
    ((powerSeries P next z N c0).lo : ℝ) ≤ L * 2 ^ P := by
  have h := (powerSeries_sound hc0 hnext hz N).1
  have hs : ∑ n ∈ Finset.range N, c n * x ^ n ≤ L :=
    sum_le_hasSum _ (fun i _ => mul_nonneg (hc i) (pow_nonneg hx i)) hL
  exact h.trans (mul_le_mul_of_nonneg_right hs (by positivity))

/-- The enclosure of the sum of the series from a bound `τ / 2 ^ P` of its tail. Proof: the
lower end is `powerSeries_lo_le`; for the upper end, `L * 2 ^ P` is at most the upper end of
the partial sum plus `τ` (`powerSeries_sound`, `hτ`), and `iadd_eq`, `Int.cast_add`. -/
theorem powerSeries_contains_of_tail (hc0 : c0.Contains P (c 0))
    (hnext : ∀ n ci, ci.Contains P (c n) → (next n ci).Contains P (c (n + 1)))
    (hz : z.Contains P x) (hc : ∀ n, 0 ≤ c n) (hx : 0 ≤ x)
    (hL : HasSum (fun n => c n * x ^ n) L) (N : ℕ) {τ : ℕ}
    (hτ : (L - ∑ n ∈ Finset.range N, c n * x ^ n) * 2 ^ P ≤ (τ : ℝ)) :
    ((powerSeries P next z N c0).widenHi τ).Contains P L := by
  refine ⟨powerSeries_lo_le hc0 hnext hz hc hx hL N, ?_⟩
  have h := (powerSeries_sound hc0 hnext hz N).2
  simp only [widenHi, iadd_eq, Int.cast_add, Int.ofNat_eq_natCast, Int.cast_natCast]
  nlinarith

example : powerSeries 4 (fun _ ci => ci) (ofRat 4 (1 / 2)) 3 (one 4) = ⟨28, 28⟩ ∧
    powerSeries 4 (fun n ci => ci.divPos 4 (ofRat 4 (n + 1))) (ofRat 4 1) 4 (one 4) = ⟨42, 43⟩ := by
  decide +kernel

end Auctions.FixedPoint.Ivl
