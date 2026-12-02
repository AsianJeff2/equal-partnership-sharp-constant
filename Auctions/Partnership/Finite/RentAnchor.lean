/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Finite.RentUtility

/-!
# The anchor weights at which the rent is attained

For one side of a finite instance with probabilities `w` and nondecreasing interim net shares
`X`, the anchor weights `rentAnchor w X` have the cumulative sums `rentCum w X`: `0` where the
chosen slope `slopeChoice X h` is negative, `1` where it is positive, and `cum w h` where it
vanishes.  When the net shares change sign strictly between two consecutive types this is a
split anchor, with positive weight on both types.

`rentAnchor_mem_anchors` says that these are anchor weights, and `sideRent_rentAnchor` computes
the rent at them; the value is the expectation of `rentUtility` (`sum_mul_rentUtility`).
-/

open Finset

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- The cumulative anchor weights: `0` where the chosen slope is negative, `1` where it is
positive, and the cumulative probability where it vanishes. -/
noncomputable def rentCum (w X : Fin N → ℝ) (i : Fin N) : ℝ :=
  if slopeChoice X i < 0 then 0 else if 0 < slopeChoice X i then 1 else cum w i

/-- The anchor weights with the cumulative sums `rentCum w X`. -/
noncomputable def rentAnchor (w X : Fin N → ℝ) (i : Fin N) : ℝ :=
  rentCum w X i - if (i : ℕ) = 0 then 0 else ext (rentCum w X) (i - 1)

/-- The cumulative sums of `rentAnchor w X` are `rentCum w X`. -/
theorem cum_rentAnchor (w X : Fin N → ℝ) : cum (rentAnchor w X) = rentCum w X :=
  cum_diff (rentCum w X)

/-- The cumulative anchor weights are nondecreasing.

Proof sketch. Let `i ≤ j`, so `slopeChoice X i ≤ slopeChoice X j` (`slopeChoice_mono hX`) and
`cum w i ≤ cum w j` (`cum_mono hw.1`), with both in `[0, 1]` (`cum_mem_Icc hw`).  Unfold
`rentCum` and `split_ifs`: the cases with a negative slope at `j` and a nonnegative slope at
`i`, or a positive slope at `i` and a nonpositive slope at `j`, are excluded by `linarith`;
the others are `le_rfl`, `zero_le_one`, the bounds of `cum_mem_Icc` or `cum_mono`. -/
theorem rentCum_mono {w X : Fin N → ℝ} (hw : w ∈ anchors N) (hX : Monotone X) :
    Monotone (rentCum w X) := by
  intro i j hij
  have hs := slopeChoice_mono hX (show (i : ℕ) ≤ j from hij) j.2
  have hc := cum_mono hw.1 hij
  have hi := cum_mem_Icc hw i
  have hj := cum_mem_Icc hw j
  simp only [rentCum]
  split_ifs <;> linarith [hi.1, hi.2, hj.1, hj.2]

/-- The last cumulative anchor weight is one.

Proof sketch. `N ≠ 0`, since otherwise `∑ i, w i = 0` (`Finset.univ_eq_empty`).  Rewrite with
`ext_of_lt` at `N - 1 < N` and unfold `rentCum`.  At the last index `ext X (N - 1 + 1) = 0`
(`ext_of_le`), so `slopeChoice X (N - 1) = max _ (min 0 0) ≥ 0` (`le_max_right`): the first
branch is excluded.  In the third branch the value is `cum w ⟨N - 1, _⟩ = ∑ i, w i = 1` by
`ext_cum_pred` (with `ext_of_lt`) and `hw1`. -/
theorem ext_rentCum_pred {w : Fin N → ℝ} (hw1 : ∑ i, w i = 1) (X : Fin N → ℝ) :
    ext (rentCum w X) (N - 1) = 1 := by
  have hN : N ≠ 0 := by
    rintro rfl
    simp at hw1
  have hlt : N - 1 < N := by omega
  rw [ext_of_lt _ hlt]
  have hlast : ext X (N - 1 + 1) = 0 := ext_of_le X (by omega)
  have hs : 0 ≤ slopeChoice X ((⟨N - 1, hlt⟩ : Fin N) : ℕ) := by
    simp only [slopeChoice, hlast, min_self]
    exact le_max_right _ _
  simp only [rentCum]
  rw [ite_eq_right (not_lt.mpr hs)]
  split_ifs
  · rfl
  · have h1 := ext_cum_pred w
    rw [ext_of_lt _ hlt] at h1
    rw [h1, hw1]

/-- `rentAnchor w X` is a vector of anchor weights.

Proof sketch. Nonnegativity at `i`: if `(i : ℕ) = 0` the claim is `0 ≤ rentCum w X i`, true in
each branch (`cum_mem_Icc hw`); otherwise `ext (rentCum w X) (i - 1) = rentCum w X ⟨i - 1, _⟩`
(`ext_of_lt`) and `rentCum_mono hw hX` applies (`Fin.mk_le_of_le_val`, `Nat.sub_le`).  Sum:
`∑ i, rentAnchor w X i = ext (cum (rentAnchor w X)) (N - 1)` (`ext_cum_pred`), which is
`ext (rentCum w X) (N - 1) = 1` by `cum_rentAnchor` and `ext_rentCum_pred hw.2 X`. -/
theorem rentAnchor_mem_anchors {w X : Fin N → ℝ} (hw : w ∈ anchors N) (hX : Monotone X) :
    rentAnchor w X ∈ anchors N := by
  refine ⟨fun i => ?_, ?_⟩
  · simp only [rentAnchor]
    split_ifs with hi
    · have h0 := cum_mem_Icc hw i
      rw [sub_zero]
      unfold rentCum
      split_ifs <;> linarith [h0.1]
    · rw [ext_of_lt _ (by omega : (i : ℕ) - 1 < N), sub_nonneg]
      exact rentCum_mono hw hX (Fin.le_iff_val_le_val.mpr (by simp))
  · have h1 := ext_cum_pred (rentAnchor w X)
    rw [cum_rentAnchor, ext_rentCum_pred hw.2 X] at h1
    exact h1.symm

/-- The rent of one gap at the anchor `rentCum`: with `θ` the point of `[a, b]` nearest to
zero and `C` equal to `0`, `1` or `F` according to the sign of `θ`,
`(C - F)⁺ * a - (C - F)⁻ * b = θ⁺ * (1 - F) + θ⁻ * F`.

Proof sketch. `subst hθ hC` and split on the sign of `θ`.  If `θ < 0` then `b < 0` and
`θ = b` (from `max_lt_iff`, `min_lt_iff`, `hab`), `C - F = -F ≤ 0`, and both sides are
`-(F * b)`.  If `0 < θ` then `0 < a` and `θ = a` (`lt_max_iff`, `min_le_right`),
`C - F = 1 - F ≥ 0`, and both sides are `(1 - F) * a`.  If `θ = 0` then `C - F = 0` and both
sides vanish.  In each case rewrite the maxima with `max_eq_left`, `max_eq_right` and close
with `ring` or `simp`. -/
theorem rent_term_eq {a b F θ C : ℝ} (hab : a ≤ b) (hF : F ∈ Set.Icc (0 : ℝ) 1)
    (hθ : θ = max a (min b 0)) (hC : C = if θ < 0 then 0 else if 0 < θ then 1 else F) :
    max (C - F) 0 * a - max (-(C - F)) 0 * b = max θ 0 * (1 - F) + max (-θ) 0 * F := by
  subst hθ hC
  rcases lt_trichotomy (max a (min b 0)) 0 with h | h | h
  · have hmin : min b 0 < 0 := lt_of_le_of_lt (le_max_right _ _) h
    have hb : b < 0 := by
      rcases min_lt_iff.mp hmin with h' | h'
      · exact h'
      · exact absurd h' (lt_irrefl 0)
    have hθ : max a (min b 0) = b := by rw [min_eq_left hb.le, max_eq_right hab]
    rw [ite_eq_left h, hθ, max_eq_right (show (0 : ℝ) - F ≤ 0 by linarith [hF.1]),
      max_eq_left (show (0 : ℝ) ≤ -(0 - F) by linarith [hF.1]), max_eq_right hb.le,
      max_eq_left (show (0 : ℝ) ≤ -b by linarith)]
    ring
  · rw [h]
    simp
  · have hmin : min b 0 ≤ 0 := min_le_right _ _
    have ha : 0 < a := by
      rcases lt_max_iff.mp h with h' | h'
      · exact h'
      · linarith
    have hθ : max a (min b 0) = a := max_eq_left (by linarith)
    rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h, hθ,
      max_eq_left (show (0 : ℝ) ≤ 1 - F by linarith [hF.2]),
      max_eq_right (show -((1 : ℝ) - F) ≤ 0 by linarith [hF.2]), max_eq_left ha.le,
      max_eq_right (show -a ≤ 0 by linarith)]
    ring

/-- The rent at the anchor weights `rentAnchor w X`.

Proof sketch. Unfold `sideRent`; `Finset.sum_congr rfl` and `congr 1`.  For
`h ∈ range (N - 1)` both `h` and `h + 1` are below `N`; by `ext_of_lt`, `gap` and
`cum_rentAnchor`, `ext (gap w (rentAnchor w X)) h = rentCum w X ⟨h, _⟩ - cum w ⟨h, _⟩`.  Apply
`rent_term_eq` with `a = ext X h`, `b = ext X (h + 1)` (`a ≤ b` from `hX`), `F = cum w ⟨h, _⟩`
(`cum_mem_Icc hw`), `θ = slopeChoice X h` (`rfl`) and `C = rentCum w X ⟨h, _⟩` (`rfl`). -/
theorem sideRent_rentAnchor (v : Fin N → ℝ) {w X : Fin N → ℝ} (hw : w ∈ anchors N)
    (hX : Monotone X) :
    sideRent v w (rentAnchor w X) X =
      ∑ h ∈ range (N - 1), (ext v (h + 1) - ext v h) *
        (max (slopeChoice X h) 0 * (1 - ext (cum w) h) +
          max (-slopeChoice X h) 0 * ext (cum w) h) := by
  unfold sideRent
  refine Finset.sum_congr rfl fun h hh => ?_
  have hh' : h + 1 < N := by
    rw [Finset.mem_range] at hh
    omega
  have h0 : h < N := by omega
  congr 1
  have hg : ext (gap w (rentAnchor w X)) h = rentCum w X ⟨h, h0⟩ - cum w ⟨h, h0⟩ := by
    rw [ext_of_lt _ h0]
    simp only [gap, cum_rentAnchor]
  rw [hg, ext_of_lt (cum w) h0]
  exact rent_term_eq (ext_le_ext_succ hX hh') (cum_mem_Icc hw _) rfl rfl

/-- Net shares of opposite signs at two equally likely types: the anchor is split. -/
example : rentCum ![1 / 2, 1 / 2] ![-1 / 10, 1 / 5] (0 : Fin 2) = 1 / 2 := by
  simp [rentCum, slopeChoice, ext, cum, Finset.sum_filter]

example : rentAnchor ![1 / 2, 1 / 2] ![-1 / 10, 1 / 5] (1 : Fin 2) = 1 / 2 := by
  simp [rentAnchor, rentCum, slopeChoice, ext, cum, Finset.sum_filter]
  norm_num

end FinPartnership

end Auctions
