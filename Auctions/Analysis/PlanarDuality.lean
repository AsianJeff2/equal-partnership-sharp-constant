/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# Lagrangian duality in the plane

Let `C` be a convex set of pairs `(objective, constraint)` in `ℝ × ℝ`.  If the objective is at
most `c` at every point of `C` with nonnegative constraint value, and some point of `C` has a
positive constraint value (a Slater point), then there is a multiplier `κ ≥ 0` with
`objective + κ * constraint ≤ c` on all of `C` (`exists_multiplier_of_convex`): strong duality
with attainment of the multiplier, for one inequality constraint.

The proof separates `C` from the open quadrant `{(g, v) | c < g, 0 < v}` by a line
(`geometric_hahn_banach_open`); the Slater point excludes a vertical separating line.
-/

open Set

namespace Auctions

/-- A linear functional `(g, v) ↦ g * A + v * B` that is bounded above by `u` on the open
quadrant `{(g, v) | c < g, 0 < v}` has `A ≤ 0`. -/
theorem nonpos_left_of_forall_quadrant_lt {A B c u : ℝ}
    (h : ∀ g v : ℝ, c < g → 0 < v → g * A + v * B < u) : A ≤ 0 := by
  by_contra hA
  push Not at hA
  have h1 := h (max (c + 1) ((u - B) / A)) 1
    (lt_of_lt_of_le (lt_add_one c) (le_max_left _ _)) one_pos
  have h2 : (u - B) / A * A ≤ max (c + 1) ((u - B) / A) * A :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hA.le
  rw [div_mul_cancel₀ _ hA.ne'] at h2
  linarith

/-- A linear functional `(g, v) ↦ g * A + v * B` that is bounded above by `u` on the open
quadrant `{(g, v) | c < g, 0 < v}` has `B ≤ 0`. -/
theorem nonpos_right_of_forall_quadrant_lt {A B c u : ℝ}
    (h : ∀ g v : ℝ, c < g → 0 < v → g * A + v * B < u) : B ≤ 0 := by
  by_contra hB
  push Not at hB
  have h1 := h (c + 1) (max 1 ((u - (c + 1) * A) / B)) (lt_add_one c)
    (lt_of_lt_of_le one_pos (le_max_left _ _))
  have h2 : (u - (c + 1) * A) / B * B ≤ max 1 ((u - (c + 1) * A) / B) * B :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hB.le
  rw [div_mul_cancel₀ _ hB.ne'] at h2
  linarith

/-- A linear functional `(g, v) ↦ g * A + v * B` that is bounded above by `u` on the open
quadrant `{(g, v) | c < g, 0 < v}` is at most `u` at its corner `(c, 0)`. -/
theorem mul_le_of_forall_quadrant_lt {A B c u : ℝ}
    (h : ∀ g v : ℝ, c < g → 0 < v → g * A + v * B < u) : c * A ≤ u := by
  have hA0 := nonpos_left_of_forall_quadrant_lt h
  have hB0 := nonpos_right_of_forall_quadrant_lt h
  refine le_of_forall_pos_lt_add fun e he => ?_
  have hK : 0 ≤ -(A + B) := by linarith
  have h1 := h (c + e / (-(A + B) + 1)) (e / (-(A + B) + 1))
    (lt_add_of_pos_right c (div_pos he (by linarith))) (div_pos he (by linarith))
  have h2 : e / (-(A + B) + 1) * (-(A + B)) ≤ e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  nlinarith

/-- A convex set in the plane that misses the open quadrant `{(g, v) | c < g, 0 < v}` lies on
one side of a line `g * A + v * B = u` that has the quadrant strictly on the other side. -/
theorem exists_separation_quadrant {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {c : ℝ}
    (hd : ∀ z ∈ C, 0 ≤ z.2 → z.1 ≤ c) :
    ∃ A B u : ℝ, (∀ g v : ℝ, c < g → 0 < v → g * A + v * B < u) ∧
      ∀ z ∈ C, u ≤ z.1 * A + z.2 * B := by
  have hUc : Convex ℝ (Ioi c ×ˢ Ioi (0 : ℝ)) := (convex_Ioi c).prod (convex_Ioi 0)
  have hUo : IsOpen (Ioi c ×ˢ Ioi (0 : ℝ)) := isOpen_Ioi.prod isOpen_Ioi
  have hdisj : Disjoint (Ioi c ×ˢ Ioi (0 : ℝ)) C := by
    rw [Set.disjoint_left]
    rintro z ⟨h1, h2⟩ hz
    exact absurd (hd z hz (le_of_lt h2)) (not_le.2 h1)
  obtain ⟨f, u, hfU, hfC⟩ := geometric_hahn_banach_open hUc hUo hC hdisj
  have hf : ∀ g v : ℝ, f (g, v) = g * f (1, 0) + v * f (0, 1) := by
    intro g v
    have h : ((g, v) : ℝ × ℝ) = g • ((1 : ℝ), (0 : ℝ)) + v • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [h, map_add, map_smul, map_smul]
    simp
  refine ⟨f (1, 0), f (0, 1), u, fun g v hg hv => ?_, fun z hz => ?_⟩
  · rw [← hf]
    exact hfU _ ⟨hg, hv⟩
  · rw [← hf]
    exact hfC _ hz

/-- **Lagrangian duality in the plane with a Slater point.**  If the first coordinate is at
most `c` on the part of the convex set `C` where the second coordinate is nonnegative, and the
second coordinate is positive somewhere on `C`, then for some `κ ≥ 0` the combination
`z.1 + κ * z.2` is at most `c` on all of `C`. -/
theorem exists_multiplier_of_convex {C : Set (ℝ × ℝ)} (hC : Convex ℝ C) {c : ℝ}
    (hS : ∃ z ∈ C, 0 < z.2) (hd : ∀ z ∈ C, 0 ≤ z.2 → z.1 ≤ c) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ z ∈ C, z.1 + κ * z.2 ≤ c := by
  obtain ⟨A, B, u, hU', hC'⟩ := exists_separation_quadrant hC hd
  have hA0 : A ≤ 0 := nonpos_left_of_forall_quadrant_lt hU'
  have hB0 : B ≤ 0 := nonpos_right_of_forall_quadrant_lt hU'
  have hcu : c * A ≤ u := mul_le_of_forall_quadrant_lt hU'
  obtain ⟨z₀, hz₀, hz₀pos⟩ := hS
  have hAneg : A < 0 := by
    refine lt_of_le_of_ne hA0 fun hA' => ?_
    have h1 := hC' z₀ hz₀
    have h2 := hU' (c + 1) 1 (lt_add_one c) one_pos
    rw [hA'] at h1 h2 hcu
    have h3 : z₀.2 * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz₀pos.le hB0
    have hB' : B = 0 := by
      have h4 : z₀.2 * B = 0 := by linarith
      rcases mul_eq_zero.1 h4 with h5 | h5
      · exact absurd h5 hz₀pos.ne'
      · exact h5
    rw [hB'] at h2 h1
    linarith
  refine ⟨B / A, div_nonneg_of_nonpos hB0 hA0, fun z hz => ?_⟩
  have h1 := hC' z hz
  have hz : (z.1 + B / A * z.2) * A = z.1 * A + z.2 * B := by
    rw [add_mul, mul_right_comm (B / A) z.2 A, div_mul_cancel₀ _ hAneg.ne, mul_comm B]
  by_contra h
  have h3 := mul_lt_mul_of_neg_right (not_le.1 h) hAneg
  linarith

end Auctions
