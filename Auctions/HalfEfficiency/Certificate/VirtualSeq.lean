/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.ThresholdRow

/-!
# The virtual sequence

For a cumulative sequence `c : ℕ → ℝ` and a weight `z`, the *virtual sequence* is defined by

`virtualSeq z c 0 = 0`,
`virtualSeq z c (b + 1) = (1 - z / (b + 1)) * virtualSeq z c b + z * c (b + 1) / (2 * (b + 1))`.

For `c = cum f` and `z = (1 + α)⁻¹` it is the sequence of masses that makes every row function
vanish as long as the lowest seller alone can supply them (`atomSeq`): each term is the mass that
the seller with index `0`, whose virtual cost is zero, has to serve to buyer `b`.

## Main definitions

* `Discrete.virtualSeq z c`: the virtual sequence of `c`.  It reads `c (j + 1)` only and is
  linear in `c`.
* `Discrete.atomSeq α f`: the virtual sequence of `cum f` at `z = (1 + α)⁻¹`.
* `Discrete.spliceGap z c k`: `k` times the virtual sequence of the shifted sequence
  `fun j => c (j + 1)` at `k`, minus `k + 1` times the virtual sequence of `c` at `k + 1`,
  plus `z * c 1`.  Its sign decides whether a solution for the seller with the two lowest
  types merged can be continued from row `k + 1` on (`Auctions.HalfEfficiency.Certificate.Splice`).

## Main results

* `Discrete.atomSeq_identity`: `(1 + α) * b * atomSeq α f b` equals `α` times the sum of the
  earlier terms plus half of `cumArea f b`.
* `Discrete.virtualSeq_le_half`, `Discrete.virtualSeq_mono`: for `0 ≤ z ≤ 1` and a nonnegative
  nondecreasing `c`, the virtual sequence is nondecreasing and at most `c b / 2` (the bound
  needs `z ≤ 1` only).
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f : ℕ → ℝ} {α z : ℝ} {c e : ℕ → ℝ}

/-- The virtual sequence of the cumulative sequence `c` with weight `z`: a running average of
the halves `c (b + 1) / 2` in which the newest term has weight `z / (b + 1)`.  Only the values
`c (j + 1)` are read. -/
noncomputable def virtualSeq (z : ℝ) (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | b + 1 => (1 - z / ((b : ℝ) + 1)) * virtualSeq z c b + z * c (b + 1) / (2 * ((b : ℝ) + 1))

@[simp] theorem virtualSeq_zero (z : ℝ) (c : ℕ → ℝ) : virtualSeq z c 0 = 0 := rfl

theorem virtualSeq_succ (z : ℝ) (c : ℕ → ℝ) (b : ℕ) :
    virtualSeq z c (b + 1)
      = (1 - z / ((b : ℝ) + 1)) * virtualSeq z c b + z * c (b + 1) / (2 * ((b : ℝ) + 1)) :=
  rfl

theorem virtualSeq_one (z : ℝ) (c : ℕ → ℝ) : virtualSeq z c 1 = z * c 1 / 2 := by
  simp [virtualSeq]

/-- The virtual sequence depends on `c` through the values `c (j + 1)` only. -/
theorem virtualSeq_congr (h : ∀ j, c (j + 1) = e (j + 1)) (b : ℕ) :
    virtualSeq z c b = virtualSeq z e b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [virtualSeq_succ, virtualSeq_succ, ih, h]

/-- The virtual sequence is linear in the cumulative sequence. -/
theorem virtualSeq_sub_mul (z : ℝ) (c e : ℕ → ℝ) (r : ℝ) (b : ℕ) :
    virtualSeq z (fun j => c j - r * e j) b = virtualSeq z c b - r * virtualSeq z e b := by
  induction b with
  | zero => simp
  | succ b ih =>
    simp only [virtualSeq_succ, ih]
    ring

theorem virtualSeq_const_mul (z r : ℝ) (c : ℕ → ℝ) (b : ℕ) :
    virtualSeq z (fun j => r * c j) b = r * virtualSeq z c b := by
  induction b with
  | zero => simp
  | succ b ih =>
    simp only [virtualSeq_succ, ih]
    ring

/-- Each step of the virtual sequence is a convex combination of the previous term and
`c (b + 1) / 2`, so the bound `c b / 2` is kept. -/
theorem virtualSeq_le_half (hz1 : z ≤ 1) (h0 : 0 ≤ c 0) (hc : Monotone c) (b : ℕ) :
    virtualSeq z c b ≤ c b / 2 := by
  induction b with
  | zero =>
    rw [virtualSeq_zero]
    linarith
  | succ b ih =>
    have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
    have hw1 : z / ((b : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hb]
      linarith [Nat.cast_nonneg (α := ℝ) b]
    have e : z * c (b + 1) / (2 * ((b : ℝ) + 1)) = z / ((b : ℝ) + 1) * (c (b + 1) / 2) := by
      field_simp
    have hcb := hc (Nat.le_succ b)
    rw [virtualSeq_succ, e]
    nlinarith [mul_nonneg (sub_nonneg.2 hw1)
      (by linarith : 0 ≤ c (b + 1) / 2 - virtualSeq z c b)]

/-- The virtual sequence of a nonnegative nondecreasing sequence is nondecreasing: the step is
`z / (b + 1) * (c (b + 1) / 2 - virtualSeq z c b)`. -/
theorem virtualSeq_mono (hz : 0 ≤ z) (hz1 : z ≤ 1) (h0 : 0 ≤ c 0) (hc : Monotone c) :
    Monotone (virtualSeq z c) := by
  refine monotone_nat_of_le_succ fun b => ?_
  have hb : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hw0 : 0 ≤ z / ((b : ℝ) + 1) := div_nonneg hz hb.le
  have e : z * c (b + 1) / (2 * ((b : ℝ) + 1)) = z / ((b : ℝ) + 1) * (c (b + 1) / 2) := by
    field_simp
  have hcb := hc (Nat.le_succ b)
  have hle := virtualSeq_le_half hz1 h0 hc b
  rw [virtualSeq_succ, e]
  nlinarith [mul_nonneg hw0 (by linarith : 0 ≤ c (b + 1) / 2 - virtualSeq z c b)]

theorem virtualSeq_nonneg (hz : 0 ≤ z) (hz1 : z ≤ 1) (h0 : 0 ≤ c 0) (hc : Monotone c) (b : ℕ) :
    0 ≤ virtualSeq z c b :=
  virtualSeq_mono hz hz1 h0 hc (Nat.zero_le b)

/-! ### The splice gap -/

/-- The splice gap at `k`: `k` times the virtual sequence of the shifted sequence at `k`, minus
`k + 1` times the virtual sequence of `c` at `k + 1`, plus `z * c 1`.  For `c = cum f` the
shifted sequence is the cumulative sequence of the seller whose two lowest types are merged. -/
noncomputable def spliceGap (z : ℝ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
  k * virtualSeq z (fun j => c (j + 1)) k - ((k : ℝ) + 1) * virtualSeq z c (k + 1) + z * c 1

/-- The splice gap is linear in the cumulative sequence. -/
theorem spliceGap_sub_mul (z : ℝ) (c e : ℕ → ℝ) (r : ℝ) (k : ℕ) :
    spliceGap z (fun j => c j - r * e j) k = spliceGap z c k - r * spliceGap z e k := by
  have h := virtualSeq_sub_mul z (fun j => c (j + 1)) (fun j => e (j + 1)) r k
  beta_reduce at h
  rw [spliceGap, spliceGap, spliceGap, h, virtualSeq_sub_mul]
  ring

/-- The splice gap depends on `c` through the values `c (j + 1)` only. -/
theorem spliceGap_congr (h : ∀ j, c (j + 1) = e (j + 1)) (k : ℕ) :
    spliceGap z c k = spliceGap z e k := by
  rw [spliceGap, spliceGap, virtualSeq_congr h, h 0,
    virtualSeq_congr (c := fun j => c (j + 1)) (e := fun j => e (j + 1)) fun j => h (j + 1)]

/-! ### The virtual sequence of a seller -/

/-- The virtual sequence of the seller with masses `f` at the multiplier `α`: the masses that
the seller with index `0` alone would have to serve to make every row function vanish. -/
noncomputable def atomSeq (α : ℝ) (f : ℕ → ℝ) : ℕ → ℝ :=
  virtualSeq (1 + α)⁻¹ (cum f)

@[simp] theorem atomSeq_zero (α : ℝ) (f : ℕ → ℝ) : atomSeq α f 0 = 0 := rfl

theorem atomSeq_succ (α : ℝ) (f : ℕ → ℝ) (b : ℕ) :
    atomSeq α f (b + 1) = (1 - (1 + α)⁻¹ / ((b : ℝ) + 1)) * atomSeq α f b
      + (1 + α)⁻¹ * cum f (b + 1) / (2 * ((b : ℝ) + 1)) :=
  rfl

theorem atomSeq_one (α : ℝ) (f : ℕ → ℝ) : atomSeq α f 1 = (1 + α)⁻¹ * f 0 / 2 := by
  rw [atomSeq, virtualSeq_one, cum_one]

/-- The weight `(1 + α)⁻¹` lies in `(0, 1]` for `α ≥ 0`. -/
theorem inv_one_add_mem_Ioc (hα : 0 ≤ α) : (1 + α)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

theorem atomSeq_le_half (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (b : ℕ) :
    atomSeq α f b ≤ cum f b / 2 :=
  virtualSeq_le_half (inv_one_add_mem_Ioc hα).2 (cum_nonneg hf 0) (cum_mono hf) b

theorem atomSeq_mono (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) : Monotone (atomSeq α f) :=
  virtualSeq_mono (inv_one_add_mem_Ioc hα).1.le (inv_one_add_mem_Ioc hα).2
    (cum_nonneg hf 0) (cum_mono hf)

theorem atomSeq_nonneg (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (b : ℕ) : 0 ≤ atomSeq α f b :=
  atomSeq_mono hα hf (Nat.zero_le b)

/-- **The identity of the virtual sequence.**  `(1 + α) * b` times the term `b` equals `α` times
the sum of the earlier terms plus half of `cumArea f b`: served by the lowest seller alone,
the masses `atomSeq α f` make the row function of every buyer vanish. -/
theorem atomSeq_identity (hα : 0 ≤ α) (f : ℕ → ℝ) (b : ℕ) :
    (1 + α) * b * atomSeq α f b = α * ∑ j ∈ range b, atomSeq α f j + cumArea f b / 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : (1 + α) ≠ 0 := (by linarith : (0 : ℝ) < 1 + α).ne'
    have hb : (b : ℝ) + 1 ≠ 0 := by positivity
    have key : (1 + α) * ((b : ℝ) + 1) * atomSeq α f (b + 1)
        = (1 + α) * b * atomSeq α f b + α * atomSeq α f b + cum f (b + 1) / 2 := by
      rw [atomSeq_succ]
      field_simp
      ring
    rw [sum_range_succ, cumArea_succ, Nat.cast_succ, key, ih]
    ring

/-- With unit masses and `α = 1` the virtual sequence starts `0, 1 / 4, 7 / 16`. -/
example : atomSeq 1 (fun _ => (1 : ℝ)) 1 = 1 / 4 ∧ atomSeq 1 (fun _ => (1 : ℝ)) 2 = 7 / 16 := by
  refine ⟨?_, ?_⟩ <;> norm_num [atomSeq, virtualSeq, cum]

end Discrete

end BilateralTrade

end Auctions
