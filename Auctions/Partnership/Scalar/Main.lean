/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Ratio
import Auctions.Partnership.Scalar.Antidiagonal
import Auctions.Partnership.Scalar.Cover.Assemble

/-!
# The scalar inequality at the constant `B (1 / 2)`

For `x, y ∈ [0, 1]` and `0 < k < 1`,

`B (1 / 2) * Dxy x y k ≤ psi (x ^ k) (y ^ k)` (`Extremal.B_half_mul_Dxy_le_psi`),

where `B (1 / 2)` is the infimum of the ratio `psi (x ^ k) (x ^ k) / Dxy x x k` over the
diagonal points with `0 < x < 1 / 2`, `0 < k < 1` (`B_half_eq_sInf`).  So at every point with
`0 < Dxy x y k` the ratio `psi (x ^ k) (y ^ k) / Dxy x y k` is at least `B (1 / 2)`
(`Extremal.B_half_le_psi_div_Dxy`).  The ratio is not defined at `(x, y) = (1, 0)` and
`(0, 1)`, where `Dxy` and `psi` are both `0`; the inequality in multiplied form holds there
too.

Write `A = x ^ k`, `B = y ^ k` and call *core* the box `[163/200, 7/8]² × [3/50, 1/10]` of
`(A, B, k)`.  The proof has three regions.

* Outside the box `1 / 2 ≤ A`, `1 / 2 ≤ B`, `1 / 32 ≤ k ≤ 1 / 2`, `x + y < 1` the inequality
  holds for every constant at most `31 / 32` (`mul_Dxy_le_psi_of_not_box`).
* In that box and outside the open core it holds for every constant at most `968582 / 10 ^ 6`
  (`Scalar.outer_cover`).  These two regions are `mul_Dxy_le_psi_of_not_core`; the constant
  `B (1 / 2)` is such a constant by `B_half_le`.
* On the core, for a constant `c ≥ 7 / 8`, the function `psi - c * DAB` at `(A, B, k)` is at
  least its value at the diagonal point `((A + B) / 2, (A + B) / 2, k)`
  (`psi_sub_mul_DAB_diag_le_of_core`, from `psi_sub_mul_DAB_antidiag` and `Scalar.anti_cover`),
  and at a diagonal point of the core the inequality with `c = B (1 / 2)` is the definition of
  the infimum (`B_half_mul_DAB_diag_le_psi_of_core`), because such a point comes from a
  parameter point of the family (`rpow_one_div_mem_params_of_core`).
-/

open Set

namespace Auctions

namespace Extremal

variable {x y k : ℝ}

/-- A point of the segment between two numbers of `[l, u]` lies in `[l, u]`. -/
theorem segment_mem_Icc {l u A B t : ℝ} (hA : A ∈ Icc l u) (hB : B ∈ Icc l u)
    (ht : t ∈ Icc (0:ℝ) 1) : t * A + (1 - t) * B ∈ Icc l u := by
  have h := (convex_Icc l u) hA hB ht.1 (sub_nonneg.2 ht.2) (by ring : t + (1 - t) = 1)
  simpa only [smul_eq_mul] using h

/-- A diagonal point of the core comes from a parameter point of the family: for
`a ∈ [163/200, 7/8]` and `k ∈ [3/50, 1/10]`, the pair `(a ^ (1 / k), k)` satisfies
`0 < a ^ (1 / k) < 1 / 2` and `0 < k < 1`.

Proof sketch.  `0 < a ^ (1 / k)` by `Real.rpow_pos_of_pos`.  The overlap condition
`(Scalar.anti_cover ha ha hk).2` is `a ^ (1 / k) + a ^ (1 / k) < 1`, hence
`a ^ (1 / k) < 1 / 2` (`linarith`).  The bounds on `k` are numerical.  The goal unfolds to the
four inequalities (`params`, `Set.mem_ofPred_eq` or `show _ ∧ _ ∧ _ ∧ _`). -/
theorem rpow_one_div_mem_params_of_core {a k : ℝ} (ha : a ∈ Icc (163 / 200 : ℝ) (7 / 8))
    (hk : k ∈ Icc (3 / 50 : ℝ) (1 / 10)) : (a ^ (1 / k), k) ∈ params := by
  have h := (Scalar.anti_cover ha ha hk).2
  have hpos : 0 < a ^ (1 / k) := Real.rpow_pos_of_pos (by linarith [ha.1]) _
  exact ⟨hpos, by linarith, by linarith [hk.1], by linarith [hk.2]⟩

/-- The denominator is positive at the diagonal points of the core: for `a ∈ [163/200, 7/8]`
and `k ∈ [3/50, 1/10]`, `0 < DAB a a k`.

Proof sketch.  `DAB a a k` is `Dxy (a ^ (1 / k)) (a ^ (1 / k)) k` by definition (`show`), and
`Dxy_diag_pos` applies with the four inequalities of `rpow_one_div_mem_params_of_core ha hk`. -/
theorem DAB_diag_pos_of_core {a k : ℝ} (ha : a ∈ Icc (163 / 200 : ℝ) (7 / 8))
    (hk : k ∈ Icc (3 / 50 : ℝ) (1 / 10)) : 0 < DAB a a k := by
  have hp := rpow_one_div_mem_params_of_core ha hk
  exact Dxy_diag_pos (x := a ^ (1 / k)) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

/-- The ratio of the family at the parameter point of a diagonal point of the core, in the atom
mass: for `a ∈ [163/200, 7/8]` and `k ∈ [3/50, 1/10]`,
`UB (1 / 2) (a ^ (1 / k)) k / FB (1 / 2) (a ^ (1 / k)) k = psi a a / DAB a a k`.

Proof sketch.  `obtain ⟨h1, h2, h3, h4⟩ := rpow_one_div_mem_params_of_core ha hk`;
`UB_div_FB_half_eq h1 h2 h3 h4`; rewrite `(a ^ (1 / k)) ^ k = a` with
`rpow_one_div_rpow h3.ne' (by linarith [ha.1])`; the denominator is `DAB a a k` by definition
(`rfl`). -/
theorem UB_div_FB_half_eq_of_core {a k : ℝ} (ha : a ∈ Icc (163 / 200 : ℝ) (7 / 8))
    (hk : k ∈ Icc (3 / 50 : ℝ) (1 / 10)) :
    UB (1 / 2) (a ^ (1 / k)) k / FB (1 / 2) (a ^ (1 / k)) k = psi a a / DAB a a k := by
  have hp := rpow_one_div_mem_params_of_core ha hk
  have h1 : 0 < a ^ (1 / k) := hp.1
  have h2 : a ^ (1 / k) < 1 / 2 := hp.2.1
  have h3 : 0 < k := hp.2.2.1
  have h4 : k < 1 := hp.2.2.2
  rw [UB_div_FB_half_eq h1 h2 h3 h4, rpow_one_div_rpow h3.ne' (by linarith [ha.1])]
  rfl

/-- Outside the open core every constant at most `968582 / 10 ^ 6` is admissible: for
`c ≤ 968582 / 10 ^ 6`, `x, y ∈ [0, 1]` and `0 < k < 1`, if the point `(x ^ k, y ^ k, k)` is not
in the open box `(163/200, 7/8)² × (3/50, 1/10)`, then `c * Dxy x y k ≤ psi (x ^ k) (y ^ k)`.

Proof sketch.  `0 ≤ Dxy x y k` (`Dxy_nonneg`), so it suffices to prove the inequality for
`c = 968582 / 10 ^ 6` (`mul_le_mul_of_nonneg_right hc`).  `by_cases` on the box
`1 / 2 ≤ x ^ k ∧ 1 / 2 ≤ y ^ k ∧ 1 / 32 ≤ k ∧ k ≤ 1 / 2 ∧ x + y < 1`.  Outside it:
`mul_Dxy_le_psi_of_not_box (by norm_num)`.  Inside it: `x ^ k`, `y ^ k ≤ 1`
(`rpow_mem_Icc_zero_one`), so `Scalar.outer_cover` applies at `(x ^ k, y ^ k, k)` with the
hypothesis `h`; rewrite `DAB (x ^ k) (y ^ k) k = Dxy x y k` with
`DAB_rpow hx.1 hy.1 hk.1.ne'`. -/
theorem mul_Dxy_le_psi_of_not_core {c : ℝ} (hc : c ≤ 968582 / 1000000) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hk : k ∈ Ioo (0:ℝ) 1)
    (h : ¬(x ^ k ∈ Ioo (163 / 200 : ℝ) (7 / 8) ∧ y ^ k ∈ Ioo (163 / 200 : ℝ) (7 / 8) ∧
      k ∈ Ioo (3 / 50 : ℝ) (1 / 10))) :
    c * Dxy x y k ≤ psi (x ^ k) (y ^ k) := by
  have hD := Dxy_nonneg hx hy hk
  have hc' : c * Dxy x y k ≤ 968582 / 1000000 * Dxy x y k := mul_le_mul_of_nonneg_right hc hD
  refine hc'.trans ?_
  by_cases hbox : 1 / 2 ≤ x ^ k ∧ 1 / 2 ≤ y ^ k ∧ 1 / 32 ≤ k ∧ k ≤ 1 / 2 ∧ x + y < 1
  · obtain ⟨hA, hB, hk1, hk2, -⟩ := hbox
    have h1 := Scalar.outer_cover ⟨hA, (rpow_mem_Icc_zero_one hx hk.1.le).2⟩
      ⟨hB, (rpow_mem_Icc_zero_one hy hk.1.le).2⟩ ⟨hk1, hk2⟩ h
    rwa [DAB_rpow hx.1 hy.1 hk.1.ne'] at h1
  · exact mul_Dxy_le_psi_of_not_box (by norm_num) hx hy hk hbox

/-- On the core the function `psi - c * DAB` decreases from a point to the diagonal point with
the same sum of masses, for every constant `c ≥ 7 / 8`: for `A, B ∈ [163/200, 7/8]` and
`k ∈ [3/50, 1/10]`,
`psi m m - c * DAB m m k ≤ psi A B - c * DAB A B k` with `m = (A + B) / 2`.

Proof sketch.  `psi_sub_mul_DAB_antidiag` with `0 ≤ c`, `k ∈ (0, 1)`, `A, B ∈ (0, 1)` (numerical
from the hypotheses).  For `t ∈ [0, 1]` both `t * A + (1 - t) * B` and `(1 - t) * A + t * B` lie
in `[163/200, 7/8]` (`segment_mem_Icc`; the second is the first with `A`, `B` exchanged, or
with `1 - t`), so `Scalar.anti_cover` applies there.  Its second part is the hypothesis `hov`.
Its first part is `4 ≤ 7 / 8 * (1 - k) * antiS _ _ k`; as `0 < 1 - k` this forces
`0 ≤ (1 - k) * antiS _ _ k` (`nlinarith`, or by contradiction), and then
`7 / 8 * ((1 - k) * antiS) ≤ c * ((1 - k) * antiS)` (`mul_le_mul_of_nonneg_right hc`) gives the
hypothesis `hS` after `mul_assoc`. -/
theorem psi_sub_mul_DAB_diag_le_of_core {c A B k : ℝ} (hc : 7 / 8 ≤ c)
    (hA : A ∈ Icc (163 / 200 : ℝ) (7 / 8)) (hB : B ∈ Icc (163 / 200 : ℝ) (7 / 8))
    (hk : k ∈ Icc (3 / 50 : ℝ) (1 / 10)) :
    psi ((A + B) / 2) ((A + B) / 2) - c * DAB ((A + B) / 2) ((A + B) / 2) k
      ≤ psi A B - c * DAB A B k := by
  have hk' : k ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hA' : A ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hA.1], by linarith [hA.2]⟩
  have hB' : B ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hB.1], by linarith [hB.2]⟩
  have hseg : ∀ t ∈ Icc (0:ℝ) 1, t * A + (1 - t) * B ∈ Icc (163 / 200 : ℝ) (7 / 8) ∧
      (1 - t) * A + t * B ∈ Icc (163 / 200 : ℝ) (7 / 8) := by
    intro t ht
    refine ⟨segment_mem_Icc hA hB ht, ?_⟩
    have h := segment_mem_Icc hB hA ht
    rwa [add_comm] at h
  refine psi_sub_mul_DAB_antidiag (by linarith) hk' hA' hB' ?_ ?_
  · intro t ht
    exact (Scalar.anti_cover (hseg t ht).1 (hseg t ht).2 hk).2
  · intro t ht
    have h := (Scalar.anti_cover (hseg t ht).1 (hseg t ht).2 hk).1
    have h2 : 0 ≤ (1 - k) * antiS (t * A + (1 - t) * B) ((1 - t) * A + t * B) k := by
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hc) h2]

/-- The scalar inequality at the constant `B (1 / 2)` at the diagonal points of the core: for
`a ∈ [163/200, 7/8]` and `k ∈ [3/50, 1/10]`, `B (1 / 2) * DAB a a k ≤ psi a a`.

Proof sketch.  `obtain ⟨h1, h2, h3, h4⟩ := rpow_one_div_mem_params_of_core ha hk`;
`B_half_le_UB_div_FB h1 h2 h3 h4` rewritten with `UB_div_FB_half_eq_of_core ha hk` is
`B (1 / 2) ≤ psi a a / DAB a a k`; conclude with
`(le_div_iff₀ (DAB_diag_pos_of_core ha hk)).1`. -/
theorem B_half_mul_DAB_diag_le_psi_of_core {a k : ℝ} (ha : a ∈ Icc (163 / 200 : ℝ) (7 / 8))
    (hk : k ∈ Icc (3 / 50 : ℝ) (1 / 10)) : B (1 / 2) * DAB a a k ≤ psi a a := by
  have hp := rpow_one_div_mem_params_of_core ha hk
  have h : B (1 / 2) ≤ UB (1 / 2) (a ^ (1 / k)) k / FB (1 / 2) (a ^ (1 / k)) k :=
    B_half_le_UB_div_FB hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  rw [UB_div_FB_half_eq_of_core ha hk] at h
  exact (le_div_iff₀ (DAB_diag_pos_of_core ha hk)).1 h

/-- **Headline** The scalar inequality at the constant `B (1 / 2)`: for `x, y ∈ [0, 1]` and
`0 < k < 1`, `B (1 / 2) * Dxy x y k ≤ psi (x ^ k) (y ^ k)`.  Here `B (1 / 2)` is the infimum of
`UB (1 / 2) x k / FB (1 / 2) x k = psi (x ^ k) (x ^ k) / Dxy x x k` over `0 < x < 1 / 2`,
`0 < k < 1` (`B_half_eq_sInf`).  The statement is in multiplied form: no positivity of
`Dxy x y k` is assumed, and `Dxy` is `0` at `(x, y) = (1, 0)` and `(0, 1)`.  The form with the
ratio `psi (x ^ k) (y ^ k) / Dxy x y k`, at the points with `0 < Dxy x y k`, is
`B_half_le_psi_div_Dxy`.

Proof sketch.  If `(x ^ k, y ^ k, k)` is not in the open core:
`mul_Dxy_le_psi_of_not_core B_half_le`.  Otherwise the point is in the closed core;
`psi_sub_mul_DAB_diag_le_of_core seven_eighths_le_B_half` compares it with the diagonal point
`m = (x ^ k + y ^ k) / 2 ∈ [163/200, 7/8]`, where `B_half_mul_DAB_diag_le_psi_of_core` gives
`0 ≤ psi m m - B (1 / 2) * DAB m m k`; rewrite `DAB (x ^ k) (y ^ k) k = Dxy x y k` with
`DAB_rpow` and conclude with `linarith`. -/
theorem B_half_mul_Dxy_le_psi (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hk : k ∈ Ioo (0:ℝ) 1) : B (1 / 2) * Dxy x y k ≤ psi (x ^ k) (y ^ k) := by
  by_cases hC : x ^ k ∈ Ioo (163 / 200 : ℝ) (7 / 8) ∧ y ^ k ∈ Ioo (163 / 200 : ℝ) (7 / 8) ∧
      k ∈ Ioo (3 / 50 : ℝ) (1 / 10)
  · obtain ⟨hA, hB, hk'⟩ := hC
    have hA' := Ioo_subset_Icc_self hA
    have hB' := Ioo_subset_Icc_self hB
    have hk'' := Ioo_subset_Icc_self hk'
    have h1 := psi_sub_mul_DAB_diag_le_of_core seven_eighths_le_B_half hA' hB' hk''
    have hm : (x ^ k + y ^ k) / 2 ∈ Icc (163 / 200 : ℝ) (7 / 8) :=
      ⟨by linarith [hA'.1, hB'.1], by linarith [hA'.2, hB'.2]⟩
    have h2 := B_half_mul_DAB_diag_le_psi_of_core hm hk''
    rw [DAB_rpow hx.1 hy.1 hk.1.ne'] at h1
    linarith
  · exact mul_Dxy_le_psi_of_not_core B_half_le hx hy hk hC

/-- The scalar inequality at the constant `B (1 / 2)` as a bound on the ratio: for
`x, y ∈ [0, 1]` and `0 < k < 1` with `0 < Dxy x y k`,
`B (1 / 2) ≤ psi (x ^ k) (y ^ k) / Dxy x y k`.

Proof sketch.  `(le_div_iff₀ hD).2` applied to `B_half_mul_Dxy_le_psi`. -/
theorem B_half_le_psi_div_Dxy (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hk : k ∈ Ioo (0:ℝ) 1) (hD : 0 < Dxy x y k) :
    B (1 / 2) ≤ psi (x ^ k) (y ^ k) / Dxy x y k :=
  (le_div_iff₀ hD).2 (B_half_mul_Dxy_le_psi hx hy hk)

/-- Sanity check: at the corner `(x, y) = (1, 0)` both sides of the scalar inequality are `0`,
so the ratio `psi / Dxy` is not defined there. -/
example (hk : 0 < k) : Dxy 1 0 k = 0 ∧ psi ((1:ℝ) ^ k) ((0:ℝ) ^ k) = 0 := by
  constructor
  · unfold Dxy
    split_ifs with h
    · norm_num at h
    · rw [Real.one_rpow, Real.zero_rpow hk.ne']
      ring
  · rw [Real.one_rpow, Real.zero_rpow hk.ne']
    unfold psi
    ring

/-- Sanity check: the open core is contained in the box left by the boundary statements, and
the core is contained in the open unit square of atom masses. -/
example : (1 / 2 : ℝ) ≤ 163 / 200 ∧ (7 / 8 : ℝ) < 1 ∧ (1 / 32 : ℝ) ≤ 3 / 50 ∧
    (1 / 10 : ℝ) ≤ 1 / 2 ∧ (0 : ℝ) < 163 / 200 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Sanity check: the hypothesis of `mul_Dxy_le_psi_of_not_core` holds at every point with
`k ≤ 3 / 50`, in particular on the boundary of the core. -/
example (hk : k ≤ 3 / 50) :
    ¬(x ^ k ∈ Ioo (163 / 200 : ℝ) (7 / 8) ∧ y ^ k ∈ Ioo (163 / 200 : ℝ) (7 / 8) ∧
      k ∈ Ioo (3 / 50 : ℝ) (1 / 10)) :=
  fun h => absurd h.2.2.1 (not_lt.2 hk)

/-- Sanity check: the midpoint of two masses of `[163/200, 7/8]` is the point `t = 1 / 2` of
their segment. -/
example (A B : ℝ) : (1 / 2 : ℝ) * A + (1 - 1 / 2) * B = (A + B) / 2 := by
  ring

end Extremal

end Auctions
