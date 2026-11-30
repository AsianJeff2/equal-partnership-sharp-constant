/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.VirtualSeq

/-!
# Mass solutions

By the row identity (`Discrete.H_thresholdRow`) a rule made of threshold rows is a certificate
as soon as its sequence of served masses `m : ℕ → ℝ` is nondecreasing, satisfies
`0 ≤ m b ≤ cum f b`, and has nonnegative *row slack* at every buyer.  Such a sequence is called
a mass solution.  This file defines the notion, shows that a mass solution gives a certificate
rule, and proves the two basic facts about the virtual sequence `atomSeq α f`: every mass
solution lies above it, and it is itself a mass solution as long as it stays below the mass of
the lowest seller.

## Main definitions

* `Discrete.rowSlack α f m b`: the row function of buyer `b` at `β = 1 / 2` for the threshold
  rule with masses `m`, as an expression in `m`.
* `Discrete.IsMassSolution α f m`: `m` is nondecreasing, `0 ≤ m b ≤ cum f b`, and every row
  slack is nonnegative.

## Main results

* `Discrete.exists_rule_of_isMassSolution`: a mass solution gives a rule with the five
  properties asked by `Discrete.HasCertificate`, if the support of `f` has no hole.
* `Discrete.exists_rule_zero`: at `α = 0` the rule that trades whenever `s < b` has them.
* `Discrete.pos_of_pos_succ`: for `α > 0` a weakly regular `f` with `0 < f 0` has no hole in
  its support.
* `Discrete.atomSeq_le`: a sequence with nonnegative row slacks dominates `atomSeq α f`.
* `Discrete.isMassSolution_atomSeq`: if `atomSeq α f b ≤ f 0` for all `b`, then `atomSeq α f`
  is a mass solution, with all row slacks equal to zero.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f : ℕ → ℝ} {α : ℝ} {m m' μ : ℕ → ℝ}

/-- The row function of buyer `b` at `β = 1 / 2` for the rule whose rows are the threshold
rows of masses `m` (see `H_thresholdRow_half`): the served mass valued at `(1 + α) * b`, minus
the virtual cost of the row, minus `α` times the masses served to lower buyers, minus half of
`cumArea f b`. -/
noncomputable def rowSlack (α : ℝ) (f : ℕ → ℝ) (m : ℕ → ℝ) (b : ℕ) : ℝ :=
  (1 + α) * b * m b - rowCost α f b (m b) - α * ∑ j ∈ range b, m j - cumArea f b / 2

@[simp] theorem rowSlack_zero (α : ℝ) (f m : ℕ → ℝ) : rowSlack α f m 0 = 0 := by
  simp [rowSlack, rowCost]

/-- The row slack at `b` depends on the masses up to `b` only. -/
theorem rowSlack_congr {b : ℕ} (h : ∀ j ≤ b, m j = m' j) :
    rowSlack α f m b = rowSlack α f m' b := by
  rw [rowSlack, rowSlack, h b le_rfl, sum_congr rfl fun j hj => h j (mem_range.1 hj).le]

/-- The row identity at `β = 1 / 2`: the row function of the threshold rule is the row
slack. -/
theorem H_thresholdRow_half (hf : ∀ s, 0 ≤ f s) (hm0 : ∀ b, 0 ≤ m b) (hm : ∀ b, m b ≤ cum f b)
    (b : ℕ) : H f α (1 / 2) b (fun s b => thresholdRow f (m b) s) = rowSlack α f m b := by
  rw [H_thresholdRow hf hm0 hm, rowSlack]
  ring

/-- A mass solution for the seller `f` at the multiplier `α`: a nondecreasing sequence of
served masses, the mass served to buyer `b` being nonnegative and at most the mass of the
sellers below `b`, with nonnegative row slack at every buyer. -/
structure IsMassSolution (α : ℝ) (f m : ℕ → ℝ) : Prop where
  /-- Higher buyers are served more. -/
  mono : Monotone m
  /-- Served masses are nonnegative. -/
  nonneg : ∀ b, 0 ≤ m b
  /-- Buyer `b` is served at most the mass of the sellers below `b`. -/
  le_cum : ∀ b, m b ≤ cum f b
  /-- Every row slack is nonnegative. -/
  slack : ∀ b, 0 ≤ rowSlack α f m b

/-- A mass solution serves nothing to buyer `0`. -/
theorem IsMassSolution.apply_zero (h : IsMassSolution α f m) : m 0 = 0 :=
  le_antisymm (by simpa using h.le_cum 0) (h.nonneg 0)

/-- **Mass solutions give certificates.**  If the support of `f` has no hole, the threshold
rule of a mass solution takes values in `[0, 1]`, is nondecreasing in the buyer, nonincreasing
in the seller, vanishes for `b ≤ s`, and has nonnegative row functions at `β = 1 / 2`. -/
theorem exists_rule_of_isMassSolution (hf : ∀ s, 0 ≤ f s) (hd : ∀ s, 0 < f (s + 1) → 0 < f s)
    (h : IsMassSolution α f m) :
    ∃ x : ℕ → ℕ → ℝ, (∀ s b, x s b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ s, Monotone (x s)) ∧
      (∀ b, Antitone fun s => x s b) ∧ (∀ s b, b ≤ s → x s b = 0) ∧
      ∀ b, 0 ≤ H f α (1 / 2) b x :=
  ⟨fun s b => thresholdRow f (m b) s, fun s b => thresholdRow_mem_Icc f (m b) s,
    fun s _ _ hb => thresholdRow_mono hf s (h.mono hb),
    fun b => thresholdRow_antitone hf hd (m b),
    fun _ b hb => thresholdRow_eq_zero hf ((h.le_cum b).trans (cum_mono hf hb)),
    fun b => by rw [H_thresholdRow_half hf h.nonneg h.le_cum]; exact h.slack b⟩

/-- At `α = 0` the rule that trades whenever `s < b` has the five properties of a certificate,
for all nonnegative masses.  Weak regularity is not used; the support may have holes. -/
theorem exists_rule_zero (hf : ∀ s, 0 ≤ f s) :
    ∃ x : ℕ → ℕ → ℝ, (∀ s b, x s b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ s, Monotone (x s)) ∧
      (∀ b, Antitone fun s => x s b) ∧ (∀ s b, b ≤ s → x s b = 0) ∧
      ∀ b, 0 ≤ H f 0 (1 / 2) b x := by
  refine ⟨fun s b => if s < b then 1 else 0, fun s b => ?_, fun s b b' hb => ?_,
    fun b s s' hs => ?_, fun s b hb => by simp [Nat.not_lt.2 hb],
    fun b => H_zero_half_indicator_nonneg hf b⟩
  · dsimp only
    split_ifs <;> simp
  · dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)
  · dsimp only
    split_ifs <;> first | exact le_rfl | exact zero_le_one | (exfalso; omega)

/-- For `α > 0`, weakly regular masses with `0 < f 0` have no hole in their support: at a zero
mass `f s` with `s ≥ 1`, weak regularity reads `α * cum f s * f (s + 1) ≤ 0`, and
`cum f s ≥ f 0 > 0`. -/
theorem pos_of_pos_succ (hα : 0 < α) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0)
    (hreg : IsWeaklyRegular α f) (s : ℕ) (h : 0 < f (s + 1)) : 0 < f s := by
  by_contra hs
  have hs0 : f s = 0 := le_antisymm (not_lt.1 hs) (hf s)
  have hpos : 0 < s := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hs0
    exact hf0.ne' hs0
  have hc : 0 < cum f s := hf0.trans_le (le_cum_of_pos hf hpos)
  have hr := hreg s
  rw [hs0] at hr
  simp only [mul_zero, zero_add] at hr
  linarith [mul_pos (mul_pos hα hc) h]

/-- **Every solution dominates the virtual sequence.**  A sequence `μ` with `0 ≤ μ 0` and
nonnegative row slacks satisfies `atomSeq α f j ≤ μ j` for all `j`.  Neither monotonicity nor
`μ j ≤ cum f j` is needed.

By strong induction: nonnegative slack and `rowCost ≥ 0` give
`(1 + α) * j * μ j ≥ α * ∑ i < j, μ i + cumArea f j / 2`, the induction hypothesis bounds the sum
below by that of `atomSeq`, and `atomSeq_identity` identifies the result with
`(1 + α) * j * atomSeq α f j`. -/
theorem atomSeq_le (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (h0 : 0 ≤ μ 0)
    (hμ : ∀ j, 0 ≤ rowSlack α f μ j) (j : ℕ) : atomSeq α f j ≤ μ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simpa using h0
    · have hs := hμ j
      have hc := rowCost_nonneg hα hf j (μ j)
      have hsum : ∑ i ∈ range j, atomSeq α f i ≤ ∑ i ∈ range j, μ i :=
        sum_le_sum fun i hi => ih i (mem_range.1 hi)
      have hid := atomSeq_identity hα f j
      rw [rowSlack] at hs
      have hj' : (0 : ℝ) < (1 + α) * j := mul_pos (by linarith) (Nat.cast_pos.2 hj)
      have hle : (1 + α) * j * atomSeq α f j ≤ (1 + α) * j * μ j := by
        nlinarith [mul_le_mul_of_nonneg_left hsum hα]
      exact le_of_mul_le_mul_left hle hj'

/-- While the lowest seller alone can supply the virtual sequence, its row slack vanishes. -/
theorem rowSlack_atomSeq (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) {b : ℕ} (h : atomSeq α f b ≤ f 0) :
    rowSlack α f (atomSeq α f) b = 0 := by
  rw [rowSlack, rowCost_eq_zero α hf h, atomSeq_identity hα f b]
  ring

/-- **The lowest seller alone.**  If the virtual sequence never exceeds the mass of the lowest
seller, it is a mass solution. -/
theorem isMassSolution_atomSeq (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s)
    (h : ∀ b, atomSeq α f b ≤ f 0) : IsMassSolution α f (atomSeq α f) where
  mono := atomSeq_mono hα hf
  nonneg := atomSeq_nonneg hα hf
  le_cum b := (atomSeq_le_half hα hf b).trans (by linarith [cum_nonneg hf b])
  slack b := (rowSlack_atomSeq hα hf (h b)).ge

/-- If the total mass is at most twice the mass of the lowest seller, the virtual sequence is
a mass solution, with no regularity assumption. -/
example (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (h : ∀ b, cum f b ≤ 2 * f 0) :
    IsMassSolution α f (atomSeq α f) :=
  isMassSolution_atomSeq hα hf fun b => by linarith [atomSeq_le_half hα hf b, h b]

end Discrete

end BilateralTrade

end Auctions
