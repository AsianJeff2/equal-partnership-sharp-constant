/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Primitives of a function that is continuous on a rectangle

For `F : ℝ → ℝ → ℝ` continuous on the closed rectangle `[a, b] × [c, d]`, the partial primitive
`(x, y) ↦ ∫ t in c..y, F x t` is continuous on the rectangle.  Mathlib has this for functions
continuous on the whole plane (`intervalIntegral.continuous_parametric_primitive_of_continuous`);
the version on a rectangle follows by clamping the arguments to the rectangle.

This is the only place where the theory of affiliated signals handles joint continuity on a
closed square; everything else is one-variable calculus.

## Main statements

* `Auctions.continuousOn_parametric_primitive`: the partial primitive is continuous on the
  rectangle.
* `Auctions.continuousOn_primitive_diag`: `x ↦ ∫ t in a..x, F x t` is continuous on `[a, b]`.
* `Auctions.continuousOn_integral_left`: `x ↦ ∫ t in c..d, F x t` is continuous on `[a, b]`.
-/

open Set MeasureTheory intervalIntegral

namespace Auctions

/-- The partial primitive `(x, y) ↦ ∫ t in c..y, F x t` of a function continuous on the closed
rectangle `[a, b] × [c, d]` is continuous on the rectangle.  Proof: compose `F` with the
clamping map onto the rectangle, apply the version for continuous functions on the plane, and
note that the two integrals agree on the rectangle. -/
theorem continuousOn_parametric_primitive {F : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ t in c..p.2, F p.1 t) (Icc a b ×ˢ Icc c d) := by
  let cl : ℝ × ℝ → ℝ × ℝ := fun p => (max a (min b p.1), max c (min d p.2))
  have hcl : Continuous cl := by fun_prop
  have hmem : ∀ p, cl p ∈ Icc a b ×ˢ Icc c d := fun p =>
    ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, ⟨le_max_left _ _, max_le hcd (min_le_left _
        _)⟩⟩
  let F' : ℝ → ℝ → ℝ := fun x t => Function.uncurry F (cl (x, t))
  have hF' : Continuous (Function.uncurry F') := hF.comp_continuous hcl hmem
  have key := continuous_parametric_primitive_of_continuous (μ := volume) (a₀ := c) hF'
  refine key.continuousOn.congr ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hy.1] at ht
  have h1 : max a (min b x) = x := by rw [min_eq_right hx.2, max_eq_right hx.1]
  have h2 : max c (min d t) = t := by
    rw [min_eq_right (ht.2.trans hy.2), max_eq_right ht.1]
  simp [F', cl, h1, h2]

/-- On a square, the primitive along the diagonal `x ↦ ∫ t in a..x, F x t` is continuous. -/
theorem continuousOn_primitive_diag {F : ℝ → ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ t in a..x, F x t) (Icc a b) :=
  (continuousOn_parametric_primitive hab hab hF).comp (f := fun x : ℝ => (x, x))
    (by fun_prop) fun _ hx => ⟨hx, hx⟩

/-- The integral over the full second side `x ↦ ∫ t in c..d, F x t` is continuous. -/
theorem continuousOn_integral_left {F : ℝ → ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun x => ∫ t in c..d, F x t) (Icc a b) :=
  (continuousOn_parametric_primitive hab hcd hF).comp (f := fun x : ℝ => (x, d))
    (by fun_prop) fun _ hx => ⟨hx, right_mem_Icc.2 hcd⟩

end Auctions
