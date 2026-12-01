/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Cover.OuterLow.Tree
import Auctions.Partnership.Scalar.Cover.OuterMidLeft.Tree
import Auctions.Partnership.Scalar.Cover.OuterMidRight.Tree
import Auctions.Partnership.Scalar.Cover.OuterMidTop.Tree
import Auctions.Partnership.Scalar.Cover.OuterHighA.Tree
import Auctions.Partnership.Scalar.Cover.OuterHighB.Tree
import Auctions.Partnership.Scalar.Cover.OuterHighC.Tree
import Auctions.Partnership.Scalar.Cover.Diag.Tree
import Auctions.Partnership.Scalar.Cover.Conv.Tree
import Auctions.Partnership.Scalar.Derivatives

/-!
# The certified inequalities of the scalar problem

The statements that the generated covers of `Auctions/Partnership/Scalar/Cover/` prove, with
explicit rational regions and constants.  Write `K = [1/2, 1]² × [1/32, 1/2]` for the box of
`(A, B, k)` and `C = [163/200, 7/8]² × [3/50, 1/10]`.

## Main statements

* `Scalar.outer_cover`: `968582 / 10 ^ 6 * DAB A B k ≤ psi A B` at every point of `K` that is
  not in the interior of `C`.
* `Scalar.anti_cover`: `4 ≤ 7 / 8 * (1 - k) * antiS A B k` and
  `A ^ (1 / k) + B ^ (1 / k) < 1` on `C`.
* `Scalar.diag_cover`: `968579669716 / 10 ^ 12 * DAB A A k ≤ psi A A` for `A ∈ [1/2, 1]`,
  `k ∈ [1/32, 1/2]`.
* `Scalar.upper_point`: `psi a a ≤ 968579669717 / 10 ^ 12 * DAB a a k` at the point
  `a = 1903315921165105 / 2 ^ 51`, `k = 5588413287807867 / 2 ^ 56`, which lies in `C`.

The outer cover is computed for `A ≤ B` and extended by the symmetry `DAB_comm`.
-/

open Set

namespace Auctions.Scalar

open Extremal Cover

/-- A statement on a box, applied at a point given by its six inequalities. -/
theorem Cover.OnBox.of_mem {p : ℝ → ℝ → ℝ → Prop} {a₀ a₁ b₀ b₁ k₀ k₁ : ℚ}
    (h : OnBox p a₀ a₁ b₀ b₁ k₀ k₁) {A B k : ℝ} (hA₀ : (a₀ : ℝ) ≤ A) (hA₁ : A ≤ a₁)
    (hB₀ : (b₀ : ℝ) ≤ B) (hB₁ : B ≤ b₁) (hk₀ : (k₀ : ℝ) ≤ k) (hk₁ : k ≤ k₁) : p A B k :=
  h A ⟨hA₀, hA₁⟩ B ⟨hB₀, hB₁⟩ k ⟨hk₀, hk₁⟩

/-- The outer cover at the points with `A ≤ B`: the seven generated regions. -/
theorem outer_cover_of_le {A B k : ℝ} (hA : A ∈ Icc (1 / 2 : ℝ) 1) (hB : B ∈ Icc (1 / 2 : ℝ) 1)
    (hk : k ∈ Icc (1 / 32 : ℝ) (1 / 2))
    (hC : ¬(A ∈ Ioo (163 / 200 : ℝ) (7 / 8) ∧ B ∈ Ioo (163 / 200 : ℝ) (7 / 8) ∧
      k ∈ Ioo (3 / 50 : ℝ) (1 / 10))) (hAB : A ≤ B) :
    968582 / 1000000 * DAB A B k ≤ psi A B := by
  obtain ⟨hA₀, hA₁⟩ := hA
  obtain ⟨hB₀, hB₁⟩ := hB
  obtain ⟨hk₀, hk₁⟩ := hk
  have hc : ((beta2 : ℚ) : ℝ) = 968582 / 1000000 := by norm_num [beta2]
  rw [← hc]
  rcases le_or_gt k (3 / 50) with h₁ | h₁
  · refine OuterLow.cover.of_mem ?_ ?_ ?_ ?_ ?_ ?_ hAB <;> push_cast <;> linarith
  rcases le_or_gt (1 / 10) k with h₂ | h₂
  · rcases le_or_gt k (1 / 8) with h₃ | h₃
    · refine OuterHighA.cover.of_mem ?_ ?_ ?_ ?_ ?_ ?_ hAB <;> push_cast <;> linarith
    rcases le_or_gt k (1 / 4) with h₄ | h₄
    · refine OuterHighB.cover.of_mem ?_ ?_ ?_ ?_ ?_ ?_ hAB <;> push_cast <;> linarith
    · refine OuterHighC.cover.of_mem ?_ ?_ ?_ ?_ ?_ ?_ hAB <;> push_cast <;> linarith
  rcases le_or_gt A (163 / 200) with h₃ | h₃
  · refine OuterMidLeft.cover.of_mem ?_ ?_ ?_ ?_ ?_ ?_ hAB <;> push_cast <;> linarith
  rcases le_or_gt (7 / 8) A with h₄ | h₄
  · refine OuterMidRight.cover.of_mem ?_ ?_ ?_ ?_ ?_ ?_ hAB <;> push_cast <;> linarith
  rcases le_or_gt (7 / 8) B with h₅ | h₅
  · refine OuterMidTop.cover.of_mem ?_ ?_ ?_ ?_ ?_ ?_ hAB <;> push_cast <;> linarith
  · exact absurd ⟨⟨h₃, h₄⟩, ⟨by linarith, h₅⟩, ⟨h₁, h₂⟩⟩ hC

/-- **Headline** The outer cover of the scalar problem.  For `A`, `B ∈ [1/2, 1]` and
`k ∈ [1/32, 1/2]`, if the point `(A, B, k)` is not in the open box
`(163/200, 7/8)² × (3/50, 1/10)`, then `968582 / 10 ^ 6 * DAB A B k ≤ psi A B`.  In particular
the inequality holds outside the closed box `[163/200, 7/8]² × [3/50, 1/10]`.  The proof is a
cover by 11,152 boxes with `A ≤ B` accepted by the evaluator at the precision `2 ^ 56`, and the
symmetry in `A` and `B`. -/
theorem outer_cover {A B k : ℝ} (hA : A ∈ Icc (1 / 2 : ℝ) 1) (hB : B ∈ Icc (1 / 2 : ℝ) 1)
    (hk : k ∈ Icc (1 / 32 : ℝ) (1 / 2))
    (hC : ¬(A ∈ Ioo (163 / 200 : ℝ) (7 / 8) ∧ B ∈ Ioo (163 / 200 : ℝ) (7 / 8) ∧
      k ∈ Ioo (3 / 50 : ℝ) (1 / 10))) :
    968582 / 1000000 * DAB A B k ≤ psi A B := by
  rcases le_total A B with h | h
  · exact outer_cover_of_le hA hB hk hC h
  · rw [DAB_comm, psi_comm]
    exact outer_cover_of_le hB hA hk (fun hh => hC ⟨hh.2.1, hh.1, hh.2.2⟩) h

/-- **Headline** The convexity condition along antidiagonals on the box
`[163/200, 7/8]² × [3/50, 1/10]`: there `4 ≤ 7 / 8 * (1 - k) * antiS A B k`, and the point
lies in the overlap region `A ^ (1 / k) + B ^ (1 / k) < 1`.  The proof is a cover by 64 boxes
accepted by the evaluator at the precision `2 ^ 48`. -/
theorem anti_cover {A B k : ℝ} (hA : A ∈ Icc (163 / 200 : ℝ) (7 / 8))
    (hB : B ∈ Icc (163 / 200 : ℝ) (7 / 8)) (hk : k ∈ Icc (3 / 50 : ℝ) (1 / 10)) :
    4 ≤ 7 / 8 * (1 - k) * antiS A B k ∧ A ^ (1 / k) + B ^ (1 / k) < 1 := by
  have h : Anti (7 / 8) A B k := by
    refine Conv.cover.of_mem ?_ ?_ ?_ ?_ ?_ ?_ <;> push_cast <;>
      linarith [hA.1, hA.2, hB.1, hB.2, hk.1, hk.2]
  have hc : (((7 / 8 : ℚ)) : ℝ) = 7 / 8 := by norm_num
  unfold Anti at h
  rwa [hc] at h

/-- **Headline** The cover of the diagonal of the scalar problem: for `A ∈ [1/2, 1]` and
`k ∈ [1/32, 1/2]`, `968579669716 / 10 ^ 12 * DAB A A k ≤ psi A A`.  The proof is a cover by
3,300 boxes accepted by the evaluator at the precision `2 ^ 64`. -/
theorem diag_cover {A k : ℝ} (hA : A ∈ Icc (1 / 2 : ℝ) 1) (hk : k ∈ Icc (1 / 32 : ℝ) (1 / 2)) :
    968579669716 / 10 ^ 12 * DAB A A k ≤ psi A A := by
  have hc : ((diagL : ℚ) : ℝ) = 968579669716 / 10 ^ 12 := by norm_num [diagL]
  rw [← hc]
  refine Diag.cover A ⟨?_, ?_⟩ k ⟨?_, ?_⟩ <;> push_cast <;> linarith [hA.1, hA.2, hk.1, hk.2]

/-- The test of the evaluator at the point of `upper_point`, at the precision `2 ^ 64`. -/
theorem checkUpper_point :
    checkUpper 64 (968579669717 / 10 ^ 12) (1903315921165105 / 2 ^ 51)
      (1903315921165105 / 2 ^ 51) (5588413287807867 / 2 ^ 56) = true := by
  decide +kernel

/-- **Headline** The upper bound at one point of the diagonal: at
`a = 1903315921165105 / 2 ^ 51` and `k = 5588413287807867 / 2 ^ 56`,
`psi a a ≤ 968579669717 / 10 ^ 12 * DAB a a k`.  The point lies in the box of `anti_cover`. -/
theorem upper_point :
    psi (1903315921165105 / 2 ^ 51) (1903315921165105 / 2 ^ 51) ≤
      968579669717 / 10 ^ 12 *
        DAB (1903315921165105 / 2 ^ 51) (1903315921165105 / 2 ^ 51)
          (5588413287807867 / 2 ^ 56) := by
  have h := checkUpper_sound checkUpper_point
  push_cast at h
  exact h

/-- The point of `upper_point` lies in the box of `anti_cover`. -/
theorem upper_point_mem :
    (1903315921165105 / 2 ^ 51 : ℝ) ∈ Icc (163 / 200 : ℝ) (7 / 8) ∧
      (5588413287807867 / 2 ^ 56 : ℝ) ∈ Icc (3 / 50 : ℝ) (1 / 10) := by
  constructor <;> constructor <;> norm_num

end Auctions.Scalar
