/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# The fine scheme

Let `0 < c ≤ T`, `α > 0`, and let `Θ` be convex, continuous and nonnegative on `[0, T]` and
zero on `[0, c]` (`Discrete.IsFineCost c T Θ`).  This file defines a nondecreasing sequence
`fineCum α c T Θ j`, `j : ℕ`, in `[c, T]`, by `fineCum 0 = c` and

`fineCum (j + 1) = max {q ∈ [fineCum j, T] | 0 ≤ fineDefect (j + 1) q}`,
`fineDefect j q = (1 + α) * j * q - Θ q - ∑ i < j, fineCum i`.

It is read as the cumulative masses of a seller on a grid: `fineCum j` is the mass at the
indices `≤ j`, and `fineArea j = ∑ i < j, fineCum i`.  The maximum is written as a supremum, so
the definition needs no proof; under `IsFineCost` the supremum is attained
(`Discrete.fineCum_succ_mem`).  The sequence increases strictly until it reaches `T`
(`Discrete.fineCum_lt_succ`), which happens after finitely many steps
(`Discrete.exists_fineCum_eq`), and stays at `T` afterwards.

As long as `fineCum j < T`, the defect vanishes at the vertex, `fineDefect j (fineCum j) = 0`
(`Discrete.fineDefect_fineCum_eq_zero`), and on `[fineCum j, fineCum (j + 1)]` the next defect
satisfies `0 ≤ fineDefect (j + 1) q ≤ (1 + α) * q - fineCum j`
(`Discrete.fineDefect_succ_nonneg`, `Discrete.fineDefect_succ_le`).

## Main definitions

* `Discrete.IsFineCost c T Θ`: the hypotheses on the cost function.
* `Discrete.fineCum α c T Θ`, `Discrete.fineArea α c T Θ`, `Discrete.fineDefect α c T Θ`.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {α c T : ℝ} {Θ : ℝ → ℝ} {j : ℕ}

/-- The hypotheses on the cost function `Θ` of the fine scheme with lowest mass `c` and total
mass `T`: `0 < c ≤ T`, and `Θ` is convex, continuous and nonnegative on `[0, T]` and vanishes
on `[0, c]`. -/
structure IsFineCost (c T : ℝ) (Θ : ℝ → ℝ) : Prop where
  /-- The lowest mass is positive. -/
  pos : 0 < c
  /-- The lowest mass is at most the total mass. -/
  le : c ≤ T
  /-- The cost is convex on `[0, T]`. -/
  convexOn : ConvexOn ℝ (Set.Icc 0 T) Θ
  /-- The cost is continuous on `[0, T]`. -/
  continuousOn : ContinuousOn Θ (Set.Icc 0 T)
  /-- The cost is nonnegative on `[0, T]`. -/
  nonneg : ∀ q ∈ Set.Icc 0 T, 0 ≤ Θ q
  /-- The cost vanishes on `[0, c]`. -/
  eq_zero : ∀ q ∈ Set.Icc 0 c, Θ q = 0

/-- The state of the scheme after `j` steps: the pair of `fineCum j` and
`∑ i ≤ j, fineCum i`. -/
noncomputable def fineState (α c T : ℝ) (Θ : ℝ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (c, c)
  | j + 1 =>
    let p := fineState α c T Θ j
    let q := sSup {q : ℝ | p.1 ≤ q ∧ q ≤ T ∧ 0 ≤ (1 + α) * ((j + 1 : ℕ) : ℝ) * q - Θ q - p.2}
    (q, p.2 + q)

/-- The `j`-th cumulative mass of the fine scheme. -/
noncomputable def fineCum (α c T : ℝ) (Θ : ℝ → ℝ) (j : ℕ) : ℝ :=
  (fineState α c T Θ j).1

/-- The sum of the cumulative masses `fineCum i` over `i < j`. -/
noncomputable def fineArea (α c T : ℝ) (Θ : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, fineCum α c T Θ i

/-- The defect of the scheme at the index `j` and the mass `q`. -/
noncomputable def fineDefect (α c T : ℝ) (Θ : ℝ → ℝ) (j : ℕ) (q : ℝ) : ℝ :=
  (1 + α) * j * q - Θ q - fineArea α c T Θ j

@[simp] theorem fineCum_zero (α c T : ℝ) (Θ : ℝ → ℝ) : fineCum α c T Θ 0 = c :=
  rfl

@[simp] theorem fineArea_zero (α c T : ℝ) (Θ : ℝ → ℝ) : fineArea α c T Θ 0 = 0 := by
  simp [fineArea]

theorem fineArea_succ (α c T : ℝ) (Θ : ℝ → ℝ) (j : ℕ) :
    fineArea α c T Θ (j + 1) = fineArea α c T Θ j + fineCum α c T Θ j :=
  sum_range_succ _ _

theorem fineState_snd (α c T : ℝ) (Θ : ℝ → ℝ) (j : ℕ) :
    (fineState α c T Θ j).2 = fineArea α c T Θ (j + 1) := by
  induction j with
  | zero => simp [fineState, fineArea]
  | succ j ih =>
    rw [fineArea_succ, ← ih]
    rfl

/-- The recursion of the scheme in terms of the defect. -/
theorem fineCum_succ (α c T : ℝ) (Θ : ℝ → ℝ) (j : ℕ) :
    fineCum α c T Θ (j + 1)
      = sSup {q : ℝ | fineCum α c T Θ j ≤ q ∧ q ≤ T ∧ 0 ≤ fineDefect α c T Θ (j + 1) q} := by
  have h : ∀ q : ℝ, fineDefect α c T Θ (j + 1) q
      = (1 + α) * ((j + 1 : ℕ) : ℝ) * q - Θ q - (fineState α c T Θ j).2 := fun q => by
    rw [fineState_snd, fineDefect]
  simp only [h]
  rfl

theorem fineDefect_succ (α c T : ℝ) (Θ : ℝ → ℝ) (j : ℕ) (q : ℝ) :
    fineDefect α c T Θ (j + 1) q
      = fineDefect α c T Θ j q + (1 + α) * q - fineCum α c T Θ j := by
  simp only [fineDefect, fineArea_succ]
  push_cast
  ring

/-- The defect is continuous on `[0, T]`. -/
theorem continuousOn_fineDefect (h : IsFineCost c T Θ) (α : ℝ) (j : ℕ) :
    ContinuousOn (fineDefect α c T Θ j) (Set.Icc 0 T) := by
  unfold fineDefect
  exact ((continuousOn_const.mul continuousOn_id).sub h.continuousOn).sub continuousOn_const

/-- The supremum in the recursion is attained.

Proof sketch: let `S` be the set in `fineCum_succ`.  It contains `fineCum j`, because by
`fineDefect_succ` the defect there is `fineDefect j (fineCum j) + α * fineCum j ≥ 0`.  It is
the intersection of `Set.Icc (fineCum j) T` with the preimage of `Set.Ici 0` under
`fineDefect (j + 1)`, which is continuous on that interval (`h.continuousOn.mono`, the interval
lies in `Set.Icc 0 T` since `0 < c ≤ fineCum j`), so it is closed
(`ContinuousOn.preimage_isClosed_of_isClosed`, `isClosed_Icc`, `isClosed_Ici`) and bounded,
hence compact (`isCompact_Icc.of_isClosed_subset`).  Conclude with `IsCompact.sSup_mem`. -/
theorem fineCum_succ_mem (h : IsFineCost c T Θ) (hα : 0 < α) (h1 : c ≤ fineCum α c T Θ j)
    (h2 : fineCum α c T Θ j ≤ T) (h3 : 0 ≤ fineDefect α c T Θ j (fineCum α c T Θ j)) :
    fineCum α c T Θ j ≤ fineCum α c T Θ (j + 1) ∧ fineCum α c T Θ (j + 1) ≤ T ∧
      0 ≤ fineDefect α c T Θ (j + 1) (fineCum α c T Θ (j + 1)) := by
  set a := fineCum α c T Θ j with ha
  set S := {q : ℝ | a ≤ q ∧ q ≤ T ∧ 0 ≤ fineDefect α c T Θ (j + 1) q} with hS
  have hc := h.pos
  have hmem : a ∈ S := by
    refine ⟨le_rfl, h2, ?_⟩
    rw [fineDefect_succ]
    nlinarith
  have hSeq : S = Set.Icc a T ∩ fineDefect α c T Θ (j + 1) ⁻¹' Set.Ici 0 := by
    ext q
    simp [hS, and_assoc]
  have hcont : ContinuousOn (fineDefect α c T Θ (j + 1)) (Set.Icc a T) :=
    (continuousOn_fineDefect h α (j + 1)).mono (Set.Icc_subset_Icc (by linarith) le_rfl)
  have hclosed : IsClosed S := by
    rw [hSeq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hcpt : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hclosed (fun q hq => ⟨hq.1, hq.2.1⟩)
  have hsup := hcpt.sSup_mem ⟨a, hmem⟩
  rw [fineCum_succ]
  exact hsup

/-- To the right of the new vertex the defect is negative.

Proof sketch: if `0 ≤ fineDefect (j + 1) q`, then `q` belongs to the set in `fineCum_succ`
(using `fineCum j ≤ fineCum (j + 1) < q` from `fineCum_succ_mem`), which is bounded above by
`T`, so `q ≤ fineCum (j + 1)` by `le_csSup`; contradiction. -/
theorem fineDefect_succ_neg (h : IsFineCost c T Θ) (hα : 0 < α) (h1 : c ≤ fineCum α c T Θ j)
    (h2 : fineCum α c T Θ j ≤ T) (h3 : 0 ≤ fineDefect α c T Θ j (fineCum α c T Θ j)) {q : ℝ}
    (hq1 : fineCum α c T Θ (j + 1) < q) (hq2 : q ≤ T) : fineDefect α c T Θ (j + 1) q < 0 := by
  by_contra hneg
  rw [not_lt] at hneg
  have hle := (fineCum_succ_mem h hα h1 h2 h3).1
  set S := {q : ℝ | fineCum α c T Θ j ≤ q ∧ q ≤ T ∧ 0 ≤ fineDefect α c T Θ (j + 1) q} with hS
  have hq : q ∈ S := ⟨by linarith, hq2, hneg⟩
  have hbdd : BddAbove S := ⟨T, fun x hx => hx.2.1⟩
  have := le_csSup hbdd hq
  rw [← fineCum_succ] at this
  linarith

/-- **The invariant of the scheme.**  Every cumulative mass lies in `[c, T]`, the defect at
the vertex is nonnegative, and the defect is nonpositive to the right of the vertex.

Proof sketch: induction on `j`.  For `j = 0`: `fineCum 0 = c`, `fineDefect 0 q = -Θ q`
(`fineDefect`, `fineArea_zero`, `Nat.cast_zero`), `Θ c = 0` by `h.eq_zero` and `Θ q ≥ 0` on
`(c, T]` by `h.nonneg`.  For the step use `fineCum_succ_mem` and `fineDefect_succ_neg`. -/
theorem fineCum_inv (h : IsFineCost c T Θ) (hα : 0 < α) (j : ℕ) :
    c ≤ fineCum α c T Θ j ∧ fineCum α c T Θ j ≤ T ∧
      0 ≤ fineDefect α c T Θ j (fineCum α c T Θ j) ∧
      ∀ q, fineCum α c T Θ j < q → q ≤ T → fineDefect α c T Θ j q ≤ 0 := by
  induction j with
  | zero =>
    have hc := h.pos
    refine ⟨le_rfl, h.le, ?_, ?_⟩
    · simp [fineDefect, h.eq_zero c ⟨hc.le, le_rfl⟩]
    · intro q hq1 hq2
      simp only [fineCum_zero] at hq1
      have := h.nonneg q ⟨by linarith, hq2⟩
      simp [fineDefect]
      linarith
  | succ j ih =>
    obtain ⟨h1, h2, h3, -⟩ := ih
    obtain ⟨k1, k2, k3⟩ := fineCum_succ_mem h hα h1 h2 h3
    exact ⟨h1.trans k1, k2, k3, fun q hq1 hq2 => (fineDefect_succ_neg h hα h1 h2 h3 hq1 hq2).le⟩

theorem le_fineCum (h : IsFineCost c T Θ) (hα : 0 < α) (j : ℕ) : c ≤ fineCum α c T Θ j :=
  (fineCum_inv h hα j).1

theorem fineCum_le (h : IsFineCost c T Θ) (hα : 0 < α) (j : ℕ) : fineCum α c T Θ j ≤ T :=
  (fineCum_inv h hα j).2.1

theorem fineDefect_fineCum_nonneg (h : IsFineCost c T Θ) (hα : 0 < α) (j : ℕ) :
    0 ≤ fineDefect α c T Θ j (fineCum α c T Θ j) :=
  (fineCum_inv h hα j).2.2.1

theorem fineCum_mono (h : IsFineCost c T Θ) (hα : 0 < α) : Monotone (fineCum α c T Θ) :=
  monotone_nat_of_le_succ fun j =>
    (fineCum_succ_mem h hα (le_fineCum h hα j) (fineCum_le h hα j)
      (fineDefect_fineCum_nonneg h hα j)).1

/-- Once the scheme has reached `T` it stays there. -/
theorem fineCum_eq_of_le (h : IsFineCost c T Θ) (hα : 0 < α) {J : ℕ}
    (hJ : fineCum α c T Θ J = T) (hj : J ≤ j) : fineCum α c T Θ j = T :=
  le_antisymm (fineCum_le h hα j) (hJ.ge.trans (fineCum_mono h hα hj))

/-- The defect is concave on `[0, T]`.

Proof sketch: `fineDefect j` is `q ↦ (1 + α) * j * q - fineArea j` minus `Θ`.  The first
function is affine, hence concave (check `ConcaveOn` from the definition with `ring`, or use
`LinearMap.concaveOn` and `ConcaveOn.add_const`); subtract the convex `Θ` with
`ConcaveOn.sub` (`h.convexOn`). -/
theorem concaveOn_fineDefect (h : IsFineCost c T Θ) (α : ℝ) (j : ℕ) :
    ConcaveOn ℝ (Set.Icc 0 T) (fineDefect α c T Θ j) := by
  refine ⟨convex_Icc 0 T, fun x hx y hy a b ha hb hab => ?_⟩
  have hΘ := h.convexOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hΘ ⊢
  obtain rfl : b = 1 - a := by linarith
  simp only [fineDefect]
  nlinarith

/-- A concave function that is positive at the left end of an interval is positive at some
point to the right of it.

Proof sketch: if `0 < g b` take `q = b`.  Otherwise put `t = g a / (2 * (g a - g b))`, so
`0 < t ≤ 1 / 2`, and `q = (1 - t) * a + t * b`; concavity (`hg.2` with the weights `1 - t`,
`t`) gives `g q ≥ (1 - t) * g a + t * g b = g a / 2 > 0`. -/
theorem exists_pos_of_concaveOn {g : ℝ → ℝ} {a b : ℝ} (hg : ConcaveOn ℝ (Set.Icc a b) g)
    (hab : a < b) (ha : 0 < g a) : ∃ q, a < q ∧ q ≤ b ∧ 0 < g q := by
  rcases lt_or_ge 0 (g b) with hb | hb
  · exact ⟨b, hab, le_rfl, hb⟩
  set t := g a / (2 * (g a - g b)) with ht
  have hd : 0 < g a - g b := by linarith
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    rw [ht, div_le_iff₀ (by positivity)]
    linarith
  have htd : t * (g a - g b) = g a / 2 := by
    rw [ht]
    field_simp
  have key := hg.2 (x := a) (y := b) ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩
    (show (0 : ℝ) ≤ 1 - t by linarith) ht0.le (by ring)
  simp only [smul_eq_mul] at key
  refine ⟨(1 - t) * a + t * b, by nlinarith, by nlinarith, ?_⟩
  nlinarith

/-- Before the scheme reaches `T` the defect vanishes at the vertex.

Proof sketch: it is `≥ 0` by `fineCum_inv`.  If it were positive, `exists_pos_of_concaveOn` on
`Set.Icc (fineCum j) T` (concavity from `concaveOn_fineDefect` and `ConcaveOn.subset`, the
interval lies in `Set.Icc 0 T`) would give `q ∈ (fineCum j, T]` with positive defect,
contradicting the last part of `fineCum_inv`. -/
theorem fineDefect_fineCum_eq_zero (h : IsFineCost c T Θ) (hα : 0 < α)
    (hlt : fineCum α c T Θ j < T) : fineDefect α c T Θ j (fineCum α c T Θ j) = 0 := by
  obtain ⟨h1, -, h3, h4⟩ := fineCum_inv h hα j
  refine le_antisymm ?_ h3
  by_contra hpos
  rw [not_le] at hpos
  have hc := h.pos
  have hconc : ConcaveOn ℝ (Set.Icc (fineCum α c T Θ j) T) (fineDefect α c T Θ j) :=
    (concaveOn_fineDefect h α j).subset (Set.Icc_subset_Icc (by linarith) le_rfl)
      (convex_Icc _ _)
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_pos_of_concaveOn hconc hlt hpos
  linarith [h4 q hq1 hq2]

/-- Before the scheme reaches `T` it increases strictly.

Proof sketch: by `fineCum_mono` it suffices to exclude equality.  By `fineDefect_succ` and
`fineDefect_fineCum_nonneg`, `fineDefect (j + 1) (fineCum j) ≥ α * fineCum j > 0`
(`le_fineCum`, `h.pos`).  `exists_pos_of_concaveOn` on `Set.Icc (fineCum j) T` gives
`q ∈ (fineCum j, T]` with `0 < fineDefect (j + 1) q`; if `fineCum (j + 1) = fineCum j` this
contradicts `fineDefect_succ_neg`. -/
theorem fineCum_lt_succ (h : IsFineCost c T Θ) (hα : 0 < α) (hlt : fineCum α c T Θ j < T) :
    fineCum α c T Θ j < fineCum α c T Θ (j + 1) := by
  rcases (fineCum_mono h hα (Nat.le_succ j)).lt_or_eq with hlt' | heq
  · exact hlt'
  exfalso
  obtain ⟨h1, h2, h3, -⟩ := fineCum_inv h hα j
  have hc := h.pos
  have hpos : 0 < fineDefect α c T Θ (j + 1) (fineCum α c T Θ j) := by
    rw [fineDefect_succ]
    nlinarith
  have hconc : ConcaveOn ℝ (Set.Icc (fineCum α c T Θ j) T) (fineDefect α c T Θ (j + 1)) :=
    (concaveOn_fineDefect h α (j + 1)).subset (Set.Icc_subset_Icc (by linarith) le_rfl)
      (convex_Icc _ _)
  obtain ⟨q, hq1, hq2, hq3⟩ := exists_pos_of_concaveOn hconc hlt hpos
  have := fineDefect_succ_neg h hα h1 h2 h3 (q := q) (by rw [← heq]; exact hq1) hq2
  linarith

/-- Between two consecutive vertices the defect of the upper one is nonnegative.

Proof sketch: `ConcaveOn.min_le_of_mem_Icc` for `concaveOn_fineDefect h α (j + 1)` with the end
points `fineCum j` and `fineCum (j + 1)` (both in `Set.Icc 0 T`); at `fineCum j` the defect is
`fineDefect j (fineCum j) + α * fineCum j ≥ 0` (`fineDefect_succ`), at `fineCum (j + 1)` it is
`≥ 0` by `fineDefect_fineCum_nonneg`. -/
theorem fineDefect_succ_nonneg (h : IsFineCost c T Θ) (hα : 0 < α) {q : ℝ}
    (hq1 : fineCum α c T Θ j ≤ q) (hq2 : q ≤ fineCum α c T Θ (j + 1)) :
    0 ≤ fineDefect α c T Θ (j + 1) q := by
  obtain ⟨h1, h2, h3, -⟩ := fineCum_inv h hα j
  obtain ⟨k1, k2, k3, -⟩ := fineCum_inv h hα (j + 1)
  have hc := h.pos
  have hm := (concaveOn_fineDefect h α (j + 1)).min_le_of_mem_Icc
    (x := fineCum α c T Θ j) (y := fineCum α c T Θ (j + 1)) ⟨by linarith, h2⟩ ⟨by linarith, k2⟩
    ⟨hq1, hq2⟩
  have hl : 0 ≤ fineDefect α c T Θ (j + 1) (fineCum α c T Θ j) := by
    rw [fineDefect_succ]
    nlinarith
  exact (le_min hl k3).trans hm

/-- **The defect bound.**  Before the scheme reaches `T`, the next defect is at most
`(1 + α) * q - fineCum j` to the right of the vertex `j`. -/
theorem fineDefect_succ_le (h : IsFineCost c T Θ) (hα : 0 < α) (hlt : fineCum α c T Θ j < T)
    {q : ℝ} (hq1 : fineCum α c T Θ j ≤ q) (hq2 : q ≤ T) :
    fineDefect α c T Θ (j + 1) q ≤ (1 + α) * q - fineCum α c T Θ j := by
  rw [fineDefect_succ]
  have h0 : fineDefect α c T Θ j q ≤ 0 := by
    rcases hq1.eq_or_lt with rfl | hq
    · exact (fineDefect_fineCum_eq_zero h hα hlt).le
    · exact (fineCum_inv h hα j).2.2.2 q hq hq2
  linarith

/-- **Termination.**  The scheme reaches the total mass `T` after finitely many steps.

Proof sketch: otherwise `fineCum j < T` for all `j` (`fineCum_le`), so
`fineDefect j T ≤ 0` by `fineCum_inv`, that is `(1 + α) * j * T ≤ Θ T + fineArea j`.  Since
`fineArea j ≤ j * T` (each term is `≤ T`; `Finset.sum_le_card_nsmul`), `α * T * j ≤ Θ T` for
every `j`, which contradicts `exists_nat_gt (Θ T / (α * T))` as `0 < α * T`. -/
theorem exists_fineCum_eq (h : IsFineCost c T Θ) (hα : 0 < α) : ∃ J, fineCum α c T Θ J = T := by
  by_contra hne
  simp only [not_exists] at hne
  have hc := h.pos
  have hT : 0 < T := hc.trans_le h.le
  have hαT : 0 < α * T := mul_pos hα hT
  have hbound : ∀ j : ℕ, α * T * j ≤ Θ T := by
    intro j
    have hlt : fineCum α c T Θ j < T := lt_of_le_of_ne (fineCum_le h hα j) (hne j)
    have hD := (fineCum_inv h hα j).2.2.2 T hlt le_rfl
    have hA : fineArea α c T Θ j ≤ j * T := by
      have := Finset.sum_le_card_nsmul (range j) (fineCum α c T Θ) T
        (fun i _ => fineCum_le h hα i)
      simpa [fineArea] using this
    simp only [fineDefect] at hD
    nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (Θ T / (α * T))
  rw [div_lt_iff₀ hαT] at hn
  linarith [hbound n]

/-- With zero cost and `c = T = 1` the scheme stays at `1`. -/
example : fineCum 1 1 1 (fun _ => 0) 1 = 1 := by
  have e : {q : ℝ | fineCum 1 1 1 (fun _ => 0) 0 ≤ q ∧ q ≤ 1 ∧
      0 ≤ fineDefect 1 1 1 (fun _ => 0) (0 + 1) q} = {1} := by
    ext q
    simp only [fineCum_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2, -⟩
      linarith
    · rintro rfl
      norm_num [fineDefect, fineArea]
  rw [fineCum_succ, e, csSup_singleton]

end Discrete

end BilateralTrade

end Auctions
