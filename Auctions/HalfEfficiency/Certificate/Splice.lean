/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.Merge

/-!
# Splicing a solution of the merged seller

Let `k + 1` be the first row at which the virtual sequence of `f` exceeds the mass `f 0` of the
lowest seller.  Given a mass solution `μ` for the merged seller `mergeLow f`, the *spliced
sequence* follows the virtual sequence of `f` up to row `k` and continues with `μ`, shifted by
one row: `spliceSeq α f μ k b = if b ≤ k then atomSeq α f b else μ (b - 1)`.

The main result, `isMassSolution_spliceSeq`, says that the spliced sequence is a mass solution
for `f` as soon as the splice gap `spliceGap (1 + α)⁻¹ (cum f) k` is nonnegative.  Weak
regularity of `f` is not used in this file.

## Main definitions

* `Discrete.spliceSeq α f μ k`: the spliced sequence.

## Main results

* `Discrete.lt_of_spliceGap_nonneg`: at the junction, `f 0 < μ k`.
* `Discrete.rowSlack_spliceSeq_succ`: above the junction the row slack of the spliced sequence
  is at least that of `μ` one row lower plus `(1 + α)` times the splice gap.
* `Discrete.isMassSolution_spliceSeq`: the spliced sequence is a mass solution.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f μ : ℕ → ℝ} {α : ℝ} {k b : ℕ}

/-- The spliced sequence: the virtual sequence of `f` up to row `k`, then the sequence `μ`
shifted up by one row. -/
noncomputable def spliceSeq (α : ℝ) (f μ : ℕ → ℝ) (k b : ℕ) : ℝ :=
  if b ≤ k then atomSeq α f b else μ (b - 1)

theorem spliceSeq_of_le (h : b ≤ k) : spliceSeq α f μ k b = atomSeq α f b := by
  simp [spliceSeq, h]

theorem spliceSeq_succ (h : k ≤ b) : spliceSeq α f μ k (b + 1) = μ b := by
  simp [spliceSeq, Nat.not_le.2 (Nat.lt_succ_of_le h)]

/-- With `k = 1` the spliced sequence is `atomSeq α f 0, atomSeq α f 1, μ 1, μ 2, …`. -/
example : spliceSeq α f μ 1 1 = atomSeq α f 1 ∧ spliceSeq α f μ 1 2 = μ 1 :=
  ⟨spliceSeq_of_le le_rfl, spliceSeq_succ le_rfl⟩

/-- **Size at the junction.**  If the virtual sequence of `f` exceeds `f 0` at row `k + 1` and
the splice gap at `k` is nonnegative, every mass solution `μ` of the merged seller has
`f 0 < μ k`.

By `atomSeq_le`, `μ k` is at least the virtual sequence of the merged seller at `k`; by the
definition of the splice gap, `k` times the latter is at least
`(k + 1) * atomSeq α f (k + 1) - (1 + α)⁻¹ * f 0 > (k + 1) * f 0 - f 0`. -/
theorem lt_of_spliceGap_nonneg (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0) (hk : 1 ≤ k)
    (hb : f 0 < atomSeq α f (k + 1)) (hc : 0 ≤ spliceGap (1 + α)⁻¹ (cum f) k)
    (hμ : IsMassSolution α (mergeLow f) μ) : f 0 < μ k := by
  have h1 := atomSeq_le hα (mergeLow_nonneg hf) (hμ.nonneg 0) hμ.slack k
  rw [atomSeq_mergeLow] at h1
  have hz := mul_le_mul_of_nonneg_right (inv_one_add_mem_Ioc hα).2 hf0.le
  rw [spliceGap, cum_one] at hc
  have hA : f 0 < virtualSeq (1 + α)⁻¹ (cum f) (k + 1) := hb
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_contra hcon
  have h2 : virtualSeq (1 + α)⁻¹ (fun j => cum f (j + 1)) k ≤ f 0 := h1.trans (not_lt.1 hcon)
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ k) (sub_nonneg.2 h2),
    mul_pos (by linarith : (0 : ℝ) < (k : ℝ) + 1) (sub_pos.2 hA)]

/-- The sum of the spliced sequence over the rows up to `b ≥ k`.

Induction on `b` from `k` (`Nat.le_induction`): at `b = k` all terms are terms of `atomSeq`
(`Finset.sum_congr`, `spliceSeq_of_le`) and `Finset.Ico_self` empties the second sum; the step
adds `spliceSeq α f μ k (b + 1) = μ b` on the left (`Finset.sum_range_succ`, `spliceSeq_succ`)
and the same term on the right (`Finset.sum_Ico_succ_top`). -/
theorem sum_range_succ_spliceSeq (α : ℝ) (f μ : ℕ → ℝ) (hkb : k ≤ b) :
    ∑ j ∈ range (b + 1), spliceSeq α f μ k j
      = ∑ j ∈ range (k + 1), atomSeq α f j + ∑ i ∈ Ico k b, μ i := by
  induction b, hkb using Nat.le_induction with
  | base =>
    rw [Ico_self, sum_empty, add_zero]
    exact sum_congr rfl fun j hj => spliceSeq_of_le (Nat.lt_succ_iff.1 (mem_range.1 hj))
  | succ n hn ih =>
    rw [sum_range_succ, ih, spliceSeq_succ hn, sum_Ico_succ_top hn, add_assoc]

theorem spliceSeq_nonneg (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (hμ : ∀ b, 0 ≤ μ b) (k b : ℕ) :
    0 ≤ spliceSeq α f μ k b := by
  unfold spliceSeq
  split_ifs
  exacts [atomSeq_nonneg hα hf b, hμ _]

/-- The spliced sequence serves buyer `b` at most the mass of the sellers below `b`: up to
row `k` because `atomSeq α f b ≤ cum f b / 2`, above it because
`μ (b - 1) ≤ cum (mergeLow f) (b - 1) = cum f b` for `b ≥ 2`. -/
theorem spliceSeq_le_cum (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (hk : 1 ≤ k)
    (hμ : ∀ b, μ b ≤ cum (mergeLow f) b) (b : ℕ) : spliceSeq α f μ k b ≤ cum f b := by
  unfold spliceSeq
  split_ifs with h
  · linarith [atomSeq_le_half hα hf b, cum_nonneg hf b]
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 2 := ⟨b - 2, by omega⟩
    have h1 := hμ (c + 1)
    rw [cum_mergeLow_succ] at h1
    exact h1

/-- The spliced sequence is nondecreasing.

Take `b ≤ b'` (`Monotone` unfolds to this) and split on `b' ≤ k`, `k < b`, or `b ≤ k < b'`.
In the first case use `atomSeq_mono`; in the second `hμ` with `b - 1 ≤ b' - 1`
(`Nat.sub_le_sub_right`); in the third
`atomSeq α f b ≤ f 0 < μ k ≤ μ (b' - 1)` by `ha`, `hj` and `hμ` (`k ≤ b' - 1` by `omega`).
Rewrite the values with `spliceSeq_of_le` and `spliceSeq`, `if_neg`. -/
theorem spliceSeq_mono (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (ha : ∀ b ≤ k, atomSeq α f b ≤ f 0)
    (hj : f 0 < μ k) (hμ : Monotone μ) : Monotone (spliceSeq α f μ k) := by
  intro b b' hbb
  by_cases h' : b' ≤ k
  · rw [spliceSeq_of_le h', spliceSeq_of_le (hbb.trans h')]
    exact atomSeq_mono hα hf hbb
  · rw [show spliceSeq α f μ k b' = μ (b' - 1) by simp [spliceSeq, h']]
    by_cases h : b ≤ k
    · rw [spliceSeq_of_le h]
      exact ((ha b h).trans hj.le).trans (hμ (by omega))
    · rw [show spliceSeq α f μ k b = μ (b - 1) by simp [spliceSeq, h]]
      exact hμ (by omega)

/-- Up to row `k` the row slack of the spliced sequence vanishes: it is the row slack of the
virtual sequence, which the lowest seller alone supplies. -/
theorem rowSlack_spliceSeq_of_le (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s)
    (ha : ∀ b ≤ k, atomSeq α f b ≤ f 0) (hb : b ≤ k) :
    rowSlack α f (spliceSeq α f μ k) b = 0 := by
  rw [rowSlack_congr (m' := atomSeq α f) fun j hj => spliceSeq_of_le (hj.trans hb),
    rowSlack_atomSeq hα hf (ha b hb)]

/-- Above the junction, the row slack of the spliced sequence at row `b + 1` is at least the
row slack of `μ` at row `b` for the merged seller, plus a term that does not depend on `b`.

Proof sketch.  Write `b = c + 1` (possible as `1 ≤ k ≤ b`).  Unfold both `rowSlack`s and use
`spliceSeq_succ hkb`.  Four facts:
* `rowCost_le_mergeLow` at `m = μ (c + 1)`: its hypotheses are `f 0 ≤ μ (c + 1)` (from `hj` and
  `hμ.mono`) and `μ (c + 1) ≤ cum f (c + 2)` (`hμ.le_cum` and `cum_mergeLow_succ`);
* `cumArea_succ_mergeLow f (c + 1)`;
* `sum_range_succ_spliceSeq α f μ hkb` for the sum of the spliced sequence;
* `Finset.sum_range_add_sum_Ico μ hkb : ∑ i ∈ range k, μ i + ∑ i ∈ Ico k b, μ i
  = ∑ i ∈ range b, μ i`.
After `push_cast` the claim is linear in these quantities (`nlinarith` with the product of
`hα` and the equality of sums, or `linarith` after multiplying the sum identities by `α`). -/
theorem rowSlack_spliceSeq_succ_ge (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0)
    (hk : 1 ≤ k) (hj : f 0 < μ k) (hμ : IsMassSolution α (mergeLow f) μ) (hkb : k ≤ b) :
    rowSlack α (mergeLow f) μ b
        + (α * ∑ i ∈ range k, μ i - α * ∑ j ∈ range (k + 1), atomSeq α f j + f 0 / 2)
      ≤ rowSlack α f (spliceSeq α f μ k) (b + 1) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hjc : f 0 ≤ μ (c + 1) := hj.le.trans (hμ.mono hkb)
  have hle : μ (c + 1) ≤ cum f (c + 2) := by
    have h := hμ.le_cum (c + 1)
    rwa [cum_mergeLow_succ] at h
  have h1 := rowCost_le_mergeLow hα hf hf0 hjc hle
  have h2 := cumArea_succ_mergeLow f (c + 1)
  have h3 := congrArg (α * ·) (sum_range_succ_spliceSeq α f μ hkb)
  have h4 := congrArg (α * ·) (sum_range_add_sum_Ico μ hkb)
  simp only [mul_add] at h3 h4
  rw [rowSlack, rowSlack, spliceSeq_succ hkb]
  push_cast
  linarith

/-- **Row slack above the junction.**  The row slack of the spliced sequence at row `b + 1`
is at least the row slack of `μ` at row `b` plus `(1 + α)` times the splice gap: `μ` dominates
the virtual sequence of the merged seller (`atomSeq_le`), and `spliceGap_identity` evaluates
the remaining constant. -/
theorem rowSlack_spliceSeq_succ (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0) (hk : 1 ≤ k)
    (hj : f 0 < μ k) (hμ : IsMassSolution α (mergeLow f) μ) (hkb : k ≤ b) :
    rowSlack α (mergeLow f) μ b + (1 + α) * spliceGap (1 + α)⁻¹ (cum f) k
      ≤ rowSlack α f (spliceSeq α f μ k) (b + 1) := by
  have h1 := rowSlack_spliceSeq_succ_ge hα hf hf0 hk hj hμ hkb
  have h2 : ∑ i ∈ range k, atomSeq α (mergeLow f) i ≤ ∑ i ∈ range k, μ i :=
    sum_le_sum fun i _ => atomSeq_le hα (mergeLow_nonneg hf) (hμ.nonneg 0) hμ.slack i
  have h3 := spliceGap_identity hα f k
  have h4 := mul_le_mul_of_nonneg_left h2 hα
  linarith

/-- **Splicing.**  Suppose the virtual sequence of `f` stays below `f 0` up to row `k ≥ 1`,
exceeds it at row `k + 1`, and the splice gap at `k` is nonnegative.  Then every mass solution
of the merged seller, spliced in from row `k + 1` on, is a mass solution for `f`. -/
theorem isMassSolution_spliceSeq (hα : 0 ≤ α) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0) (hk : 1 ≤ k)
    (ha : ∀ b ≤ k, atomSeq α f b ≤ f 0) (hb : f 0 < atomSeq α f (k + 1))
    (hc : 0 ≤ spliceGap (1 + α)⁻¹ (cum f) k) (hμ : IsMassSolution α (mergeLow f) μ) :
    IsMassSolution α f (spliceSeq α f μ k) := by
  have hj := lt_of_spliceGap_nonneg hα hf hf0 hk hb hc hμ
  refine ⟨spliceSeq_mono hα hf ha hj hμ.mono, spliceSeq_nonneg hα hf hμ.nonneg k,
    spliceSeq_le_cum hα hf hk hμ.le_cum, fun b => ?_⟩
  rcases le_or_gt b k with h | h
  · exact (rowSlack_spliceSeq_of_le hα hf ha h).ge
  · obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have h1 := rowSlack_spliceSeq_succ hα hf hf0 hk hj hμ (Nat.lt_succ_iff.1 h)
    have h2 := hμ.slack c
    have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + α) hc
    linarith

end Discrete

end BilateralTrade

end Auctions
