/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Eval.Sound

/-!
# Covers of the scalar problem: boxes, lists of leaves and splitting

The generated files of `Auctions/Partnership/Scalar/Cover/` prove inequalities of the scalar
problem on boxes of `(A, B, k)` in two steps.  A list of leaves is tested by the evaluator in
one evaluation by the kernel (`checkLeaves P c [...] = true`, `checkAntis P c [...] = true`),
and every leaf of the list then satisfies the inequality on its box (`leaf`, `leafLe`,
`leafDiag`, `leafAnti`, with `checkLeaves_tail` and `checkAntis_tail` to reach the later leaves).
A statement on a box follows from the statements on the two parts of the box cut at a point of
one coordinate (`splitA`, `splitB`, `splitK`, `splitD`, `splitDK`); these lemmas use the order
of the real numbers only, so the covering property of a subdivision needs no computation.

## Main definitions

* `Scalar.Cover.OnBox p a₀ a₁ b₀ b₁ k₀ k₁`: `p A B k` holds on the box
  `[a₀, a₁] × [b₀, b₁] × [k₀, k₁]` with rational ends.
* `Scalar.Cover.Gap c`: the inequality `c * DAB A B k ≤ psi A B`; `Scalar.Cover.GapLe c`: the
  same under the hypothesis `A ≤ B`; `Scalar.Cover.Anti c`: the convexity condition
  `4 ≤ c * (1 - k) * antiS A B k` together with `A ^ (1 / k) + B ^ (1 / k) < 1`.
* `Scalar.Cover.OnDiag c a₀ a₁ k₀ k₁`: `c * DAB A A k ≤ psi A A` for `A ∈ [a₀, a₁]`,
  `k ∈ [k₀, k₁]`.
* `Scalar.Cover.checkLeaves`, `Scalar.Cover.checkAntis`: the tests of the evaluator on every
  member of a list.
* `Scalar.Cover.beta2`, `Scalar.Cover.diagL`, `Scalar.Cover.diagU`: the rational constants
  `968582 / 10 ^ 6`, `968579669716 / 10 ^ 12`, `968579669717 / 10 ^ 12`.
-/

open Set

namespace Auctions.Scalar.Cover

open Extremal

/-- The constant `968582 / 10 ^ 6` of the outer cover. -/
def beta2 : ℚ := 968582 / 1000000

/-- The constant `968579669716 / 10 ^ 12` of the cover of the diagonal. -/
def diagL : ℚ := 968579669716 / 1000000000000

/-- The constant `968579669717 / 10 ^ 12` of the test at one point of the diagonal. -/
def diagU : ℚ := 968579669717 / 1000000000000

/-- The predicate `p` holds at every point of the box `[a₀, a₁] × [b₀, b₁] × [k₀, k₁]`. -/
def OnBox (p : ℝ → ℝ → ℝ → Prop) (a₀ a₁ b₀ b₁ k₀ k₁ : ℚ) : Prop :=
  ∀ A ∈ Icc (a₀ : ℝ) a₁, ∀ B ∈ Icc (b₀ : ℝ) b₁, ∀ k ∈ Icc (k₀ : ℝ) k₁, p A B k

/-- The scalar inequality `c * DAB A B k ≤ psi A B`. -/
def Gap (c : ℚ) (A B k : ℝ) : Prop := (c : ℝ) * DAB A B k ≤ psi A B

/-- The scalar inequality at the points with `A ≤ B`. -/
def GapLe (c : ℚ) (A B k : ℝ) : Prop := A ≤ B → (c : ℝ) * DAB A B k ≤ psi A B

/-- The convexity condition along antidiagonals, with the overlap condition. -/
def Anti (c : ℚ) (A B k : ℝ) : Prop :=
  4 ≤ (c : ℝ) * (1 - k) * antiS A B k ∧ A ^ (1 / k) + B ^ (1 / k) < 1

/-- The scalar inequality on the diagonal `B = A`, for `A ∈ [a₀, a₁]` and `k ∈ [k₀, k₁]`. -/
def OnDiag (c : ℚ) (a₀ a₁ k₀ k₁ : ℚ) : Prop :=
  ∀ A ∈ Icc (a₀ : ℝ) a₁, ∀ k ∈ Icc (k₀ : ℝ) k₁, (c : ℝ) * DAB A A k ≤ psi A A

variable {p : ℝ → ℝ → ℝ → Prop} {c a₀ a₁ b₀ b₁ k₀ k₁ : ℚ}

/-- A box cut at the point `m` of the first coordinate. -/
theorem splitA (m : ℚ) (h₁ : OnBox p a₀ m b₀ b₁ k₀ k₁) (h₂ : OnBox p m a₁ b₀ b₁ k₀ k₁) :
    OnBox p a₀ a₁ b₀ b₁ k₀ k₁ := by
  intro A hA B hB k hk
  rcases le_total A (m : ℝ) with h | h
  · exact h₁ A ⟨hA.1, h⟩ B hB k hk
  · exact h₂ A ⟨h, hA.2⟩ B hB k hk

/-- A box cut at the point `m` of the second coordinate. -/
theorem splitB (m : ℚ) (h₁ : OnBox p a₀ a₁ b₀ m k₀ k₁) (h₂ : OnBox p a₀ a₁ m b₁ k₀ k₁) :
    OnBox p a₀ a₁ b₀ b₁ k₀ k₁ := by
  intro A hA B hB k hk
  rcases le_total B (m : ℝ) with h | h
  · exact h₁ A hA B ⟨hB.1, h⟩ k hk
  · exact h₂ A hA B ⟨h, hB.2⟩ k hk

/-- A box cut at the point `m` of the third coordinate. -/
theorem splitK (m : ℚ) (h₁ : OnBox p a₀ a₁ b₀ b₁ k₀ m) (h₂ : OnBox p a₀ a₁ b₀ b₁ m k₁) :
    OnBox p a₀ a₁ b₀ b₁ k₀ k₁ := by
  intro A hA B hB k hk
  rcases le_total k (m : ℝ) with h | h
  · exact h₁ A hA B hB k ⟨hk.1, h⟩
  · exact h₂ A hA B hB k ⟨h, hk.2⟩

/-- A rectangle of the diagonal problem cut at the point `m` of the first coordinate. -/
theorem splitD (m : ℚ) (h₁ : OnDiag c a₀ m k₀ k₁) (h₂ : OnDiag c m a₁ k₀ k₁) :
    OnDiag c a₀ a₁ k₀ k₁ := by
  intro A hA k hk
  rcases le_total A (m : ℝ) with h | h
  · exact h₁ A ⟨hA.1, h⟩ k hk
  · exact h₂ A ⟨h, hA.2⟩ k hk

/-- A rectangle of the diagonal problem cut at the point `m` of the second coordinate. -/
theorem splitDK (m : ℚ) (h₁ : OnDiag c a₀ a₁ k₀ m) (h₂ : OnDiag c a₀ a₁ m k₁) :
    OnDiag c a₀ a₁ k₀ k₁ := by
  intro A hA k hk
  rcases le_total k (m : ℝ) with h | h
  · exact h₁ A hA k ⟨hk.1, h⟩
  · exact h₂ A hA k ⟨h, hk.2⟩

/-- A box that lies in `B < A` contains no point with `A ≤ B`. -/
theorem skipLe (h : b₁ < a₀) : OnBox (GapLe c) a₀ a₁ b₀ b₁ k₀ k₁ := by
  intro A hA B hB k _ hAB
  have h' : (b₁ : ℝ) < a₀ := by exact_mod_cast h
  linarith [hA.1, hB.2]

/-- The test of the evaluator on every leaf of a list. -/
def checkLeaves (P : ℕ) (c : ℚ) : List (LeafKind × Box) → Bool
  | [] => true
  | l :: L => checkLeaf P c l.1 l.2 && checkLeaves P c L

/-- The convexity test of the evaluator on every box of a list. -/
def checkAntis (P : ℕ) (c : ℚ) : List Box → Bool
  | [] => true
  | b :: L => checkAnti P c b && checkAntis P c L

variable {P : ℕ} {kind : LeafKind}

theorem checkLeaves_tail {l : LeafKind × Box} {L : List (LeafKind × Box)}
    (h : checkLeaves P c (l :: L) = true) : checkLeaves P c L = true := by
  rw [checkLeaves, Bool.and_eq_true] at h
  exact h.2

theorem checkAntis_tail {b : Box} {L : List Box} (h : checkAntis P c (b :: L) = true) :
    checkAntis P c L = true := by
  rw [checkAntis, Bool.and_eq_true] at h
  exact h.2

/-- The first leaf of an accepted list: the scalar inequality on its box
(`checkLeaf_sound`). -/
theorem leaf {L : List (LeafKind × Box)}
    (h : checkLeaves P c ((kind, ⟨(a₀, a₁), (b₀, b₁), (k₀, k₁)⟩) :: L) = true) :
    OnBox (Gap c) a₀ a₁ b₀ b₁ k₀ k₁ := by
  rw [checkLeaves, Bool.and_eq_true] at h
  intro A hA B hB k hk
  exact checkLeaf_sound (b := ⟨(a₀, a₁), (b₀, b₁), (k₀, k₁)⟩) h.1 A hA B hB k hk

/-- The first leaf of an accepted list, for the statement at the points with `A ≤ B`. -/
theorem leafLe {L : List (LeafKind × Box)}
    (h : checkLeaves P c ((kind, ⟨(a₀, a₁), (b₀, b₁), (k₀, k₁)⟩) :: L) = true) :
    OnBox (GapLe c) a₀ a₁ b₀ b₁ k₀ k₁ :=
  fun A hA B hB k hk _ => leaf h A hA B hB k hk

/-- The first leaf of an accepted list, when the intervals of `A` and `B` coincide: the scalar
inequality on the diagonal. -/
theorem leafDiag {L : List (LeafKind × Box)}
    (h : checkLeaves P c ((kind, ⟨(a₀, a₁), (a₀, a₁), (k₀, k₁)⟩) :: L) = true) :
    OnDiag c a₀ a₁ k₀ k₁ :=
  fun A hA k hk => leaf h A hA A hA k hk

/-- The first box of an accepted list of the convexity test (`checkAnti_sound`). -/
theorem leafAnti {L : List Box}
    (h : checkAntis P c ((⟨(a₀, a₁), (b₀, b₁), (k₀, k₁)⟩ : Box) :: L) = true) :
    OnBox (Anti c) a₀ a₁ b₀ b₁ k₀ k₁ := by
  rw [checkAntis, Bool.and_eq_true] at h
  intro A hA B hB k hk
  exact checkAnti_sound (b := ⟨(a₀, a₁), (b₀, b₁), (k₀, k₁)⟩) h.1 A hA B hB k hk

end Auctions.Scalar.Cover
