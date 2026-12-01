/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.VirtualMap

/-!
# The threshold vector at a negative crossing

Fix a threshold `j` whose gap is negative, and let `i₁ > j` be the end of the maximal stretch of
negative gaps starting at `j` (the gaps at `j, …, i₁ - 1` are negative and the gap at `i₁` is
not).  `negThreshold k w M j i₁` is the mirror image of formula (24), written on natural
indices: `1` up to `j`, `0` above `i₁`, and for `j < i ≤ i₁` the product over `h ∈ (j, i]` of the
factors `k * (-D_{h - 1}) / (w_h + k * (-D_{h - 1}) + extra)`, where `D = gap w M` and the extra
weight `k * (D_{i₁})⁺` is present at `h = i₁` only.

The main statement `virtualValue_negThreshold` says that the virtual values of this vector are
the indicator of the types up to `j`; it is the vector `1 - v` for the threshold vector `v` of
the types above `j`.  It is checked type by type, as in the file for a positive crossing, and
directly (without reversing the order of the types); on the stretch the factor is the share of
the lower neighbour in formula (17) (`negFactor_eq_weights`).
-/

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- The factor of the mirror image of formula (24) at the type `h`, for a stretch that ends at
`i₁`. -/
noncomputable def negFactor (k : ℝ) (w M : Fin N → ℝ) (i₁ h : ℕ) : ℝ :=
  k * (-ext (gap w M) (h - 1)) /
    (ext w h + k * (-ext (gap w M) (h - 1)) +
      if h = i₁ then k * max (ext (gap w M) i₁) 0 else 0)

/-- The mirror image of the threshold vector on natural indices: `1` up to `j`, `0` above `i₁`,
and the product of the factors over `(j, i]` in between. -/
noncomputable def negThreshold (k : ℝ) (w M : Fin N → ℝ) (j i₁ i : ℕ) : ℝ :=
  if i ≤ j then 1 else if i₁ < i then 0 else ∏ h ∈ Finset.Ioc j i, negFactor k w M i₁ h

theorem negThreshold_of_le (k : ℝ) (w M : Fin N → ℝ) {j i : ℕ} (i₁ : ℕ) (h : i ≤ j) :
    negThreshold k w M j i₁ i = 1 := by
  simp [negThreshold, h]

theorem negThreshold_of_gt (k : ℝ) (w M : Fin N → ℝ) {j i₁ i : ℕ} (hji : j < i₁) (h : i₁ < i) :
    negThreshold k w M j i₁ i = 0 := by
  have h1 : ¬ i ≤ j := by omega
  simp [negThreshold, h, h1]

/-- On the stretch the vector at the next type is its factor times its value at the type. -/
theorem negThreshold_succ (k : ℝ) (w M : Fin N → ℝ) {j i₁ i : ℕ} (hj : j ≤ i) (hi : i < i₁) :
    negThreshold k w M j i₁ (i + 1) = negFactor k w M i₁ (i + 1) * negThreshold k w M j i₁ i := by
  have h1 : ¬ i + 1 ≤ j := by omega
  have h2 : ¬ i₁ < i + 1 := by omega
  have h3 : ¬ i₁ < i := by omega
  have hu : negThreshold k w M j i₁ i = ∏ h ∈ Finset.Ioc j i, negFactor k w M i₁ h := by
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · simp [negThreshold]
    · have h4 : ¬ i ≤ j := by omega
      simp only [negThreshold, h3, h4, ↓reduceIte]
  rw [hu, mul_comm, ← Finset.prod_Ioc_succ_top hj]
  simp only [negThreshold, h1, h2, ↓reduceIte]

/-- The mirror image of formula (24) in terms of the indices of `Fin N`. -/
theorem negThreshold_eq (k : ℝ) (w M : Fin N → ℝ) (j i₁ i : Fin N) :
    negThreshold k w M j i₁ i = if i ≤ j then 1 else if i₁ < i then 0 else
      ∏ h ∈ Finset.Ioc j i, k * (-ext (gap w M) (h - 1)) /
        (w h + k * (-ext (gap w M) (h - 1)) + if h = i₁ then k * max (gap w M i₁) 0 else 0) := by
  have hprod : ∏ h ∈ Finset.Ioc j i, k * (-ext (gap w M) (h - 1)) /
      (w h + k * (-ext (gap w M) (h - 1)) + if h = i₁ then k * max (gap w M i₁) 0 else 0) =
      ∏ h ∈ Finset.Ioc (j : ℕ) i, negFactor k w M i₁ h := by
    rw [← prod_Ioc_fin (negFactor k w M i₁) j i]
    refine Finset.prod_congr rfl fun h _ => ?_
    simp only [negFactor, ext_val, Fin.ext_iff]
  rw [hprod]
  simp only [negThreshold, Fin.lt_def, Fin.le_def]

/-- Up to the threshold the virtual value of the vector is one: the vector is one at the type
and at its neighbours, except at the upper neighbour of `j`, whose weight at `j` is zero. -/
theorem virtualValue_negThreshold_of_le {k : ℝ} {w M : Fin N → ℝ} {j i₁ : ℕ} (hji : j < i₁)
    (hneg : ∀ h, j ≤ h → h < i₁ → ext (gap w M) h < 0) (i : Fin N) (hi : (i : ℕ) ≤ j) :
    virtualValue k (fun l : Fin N => negThreshold k w M j i₁ l) w M i = 1 := by
  have h1 : negThreshold k w M j i₁ i = 1 := negThreshold_of_le k w M i₁ hi
  refine (virtualValue_restrict_eq_self (negThreshold k w M j i₁) i ?_ ?_).trans h1
  · rcases Nat.lt_or_ge (i : ℕ) j with h2 | h2
    · rw [negThreshold_of_le k w M i₁ (by omega : (i : ℕ) + 1 ≤ j), h1, sub_self, mul_zero]
    · have hg : gap w M i < 0 := by
        have h := hneg i h2 (by omega)
        rwa [ext_val] at h
      rw [upWeight_of_gap_nonpos k hg.le, zero_mul]
  · rw [h1, negThreshold_of_le k w M i₁ (by omega : (i : ℕ) - 1 ≤ j), sub_self, mul_zero]

/-- Above the stretch the virtual value of the vector is zero: the vector vanishes at the type
and at its neighbours, except at the lower neighbour `i₁`, whose weight is zero. -/
theorem virtualValue_negThreshold_of_gt {k : ℝ} {w M : Fin N → ℝ} {j i₁ : ℕ} (hji : j < i₁)
    (hend : 0 ≤ ext (gap w M) i₁) (i : Fin N) (hi : i₁ < (i : ℕ)) :
    virtualValue k (fun l : Fin N => negThreshold k w M j i₁ l) w M i = 0 := by
  have h0 : negThreshold k w M j i₁ i = 0 := negThreshold_of_gt k w M hji hi
  refine (virtualValue_restrict_eq_self (negThreshold k w M j i₁) i ?_ ?_).trans h0
  · rw [negThreshold_of_gt k w M hji (by omega : i₁ < (i : ℕ) + 1), h0, sub_zero, mul_zero]
  · rcases Nat.lt_or_ge i₁ ((i : ℕ) - 1) with h2 | h2
    · rw [negThreshold_of_gt k w M hji h2, h0, sub_zero, mul_zero]
    · have hg : 0 ≤ ext (gap w M) ((i : ℕ) - 1) := by
        have hii : (i : ℕ) - 1 = i₁ := by omega
        rw [hii]
        exact hend
      rw [downWeight_of_ext_nonneg k hg, zero_mul]

/-- On the stretch the upper weight of a type is the extra weight of its factor: the positive
part of the gap at `i₁` at the end of the stretch, and zero elsewhere.  If `i₁` is the last type
the gap at `i₁` is assumed nonpositive. -/
theorem upWeight_eq_of_mem_stretch {k : ℝ} {w M : Fin N → ℝ} {j i₁ : ℕ}
    (hneg : ∀ h, j ≤ h → h < i₁ → ext (gap w M) h < 0) (i : Fin N) (hj : j ≤ (i : ℕ))
    (hi : (i : ℕ) ≤ i₁)
    (hlast : (i : ℕ) = i₁ → (i : ℕ) + 1 = N → ext (gap w M) i₁ ≤ 0) :
    upWeight k w M i = if (i : ℕ) = i₁ then k * max (ext (gap w M) i₁) 0 else 0 := by
  split_ifs with h
  · rcases Nat.lt_or_ge ((i : ℕ) + 1) N with hN | hN
    · unfold upWeight
      rw [ite_eq_left hN, ← h, ext_val]
    · have hN' : (i : ℕ) + 1 = N := by have := i.2; omega
      rw [upWeight_of_last k w M hN', max_eq_right (hlast h hN'), mul_zero]
  · have hg : gap w M i < 0 := by
      have h' := hneg i hj (by omega)
      rwa [ext_val] at h'
    exact upWeight_of_gap_nonpos k hg.le

/-- On the stretch the factor of the mirror image of formula (24) is the share
`d i / (w i + c i + d i)` of the lower neighbour in formula (17). -/
theorem negFactor_eq_weights {k : ℝ} {w M : Fin N → ℝ} {j i₁ : ℕ}
    (hneg : ∀ h, j ≤ h → h < i₁ → ext (gap w M) h < 0) (i : Fin N) (hj : j < (i : ℕ))
    (hi : (i : ℕ) ≤ i₁)
    (hlast : (i : ℕ) = i₁ → (i : ℕ) + 1 = N → ext (gap w M) i₁ ≤ 0) :
    negFactor k w M i₁ i =
      downWeight k w M i / (w i + upWeight k w M i + downWeight k w M i) := by
  have hg : ext (gap w M) ((i : ℕ) - 1) ≤ 0 := (hneg _ (by omega) (by omega)).le
  rw [downWeight_of_ext_nonpos k (by omega) hg,
    upWeight_eq_of_mem_stretch hneg i hj.le hi hlast]
  simp only [negFactor, ext_val]
  ring

/-- On the stretch (its end included) the virtual value of the vector is zero. -/
theorem virtualValue_negThreshold_of_mem_stretch {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) {j i₁ : ℕ} (hneg : ∀ h, j ≤ h → h < i₁ → ext (gap w M) h < 0)
    (i : Fin N) (hj : j < (i : ℕ)) (hi : (i : ℕ) ≤ i₁)
    (hlast : (i : ℕ) = i₁ → (i : ℕ) + 1 = N → ext (gap w M) i₁ ≤ 0) :
    virtualValue k (fun l : Fin N => negThreshold k w M j i₁ l) w M i = 0 := by
  refine virtualValue_restrict_eq_zero_of_down hk (negThreshold k w M j i₁) (hw i) ?_ ?_
  · rcases Nat.eq_or_lt_of_le hi with h1 | h1
    · rw [negThreshold_of_gt k w M (by omega : j < i₁) (by omega : i₁ < (i : ℕ) + 1), mul_zero]
    · have hg : gap w M i < 0 := by
        have h := hneg i hj.le h1
        rwa [ext_val] at h
      rw [upWeight_of_gap_nonpos k hg.le, zero_mul]
  · rw [← negFactor_eq_weights hneg i hj hi hlast]
    have h := negThreshold_succ k w M (j := j) (i₁ := i₁) (i := (i : ℕ) - 1) (by omega)
      (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h

/-- Strictly inside the stretch the virtual value of the vector is zero. -/
theorem virtualValue_negThreshold_of_mem {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) {j i₁ : ℕ} (hneg : ∀ h, j ≤ h → h < i₁ → ext (gap w M) h < 0)
    (i : Fin N) (hj : j < (i : ℕ)) (hi : (i : ℕ) < i₁) :
    virtualValue k (fun l : Fin N => negThreshold k w M j i₁ l) w M i = 0 :=
  virtualValue_negThreshold_of_mem_stretch hk hw hneg i hj hi.le fun h => absurd h hi.ne

/-- At the end of the stretch the virtual value of the vector is zero. -/
theorem virtualValue_negThreshold_end {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) {j i₁ : ℕ} (hji : j < i₁)
    (hneg : ∀ h, j ≤ h → h < i₁ → ext (gap w M) h < 0)
    (hlast : i₁ + 1 = N → ext (gap w M) i₁ ≤ 0) (i : Fin N) (hi : (i : ℕ) = i₁) :
    virtualValue k (fun l : Fin N => negThreshold k w M j i₁ l) w M i = 0 :=
  virtualValue_negThreshold_of_mem_stretch hk hw hneg i (hi ▸ hji) hi.le
    fun _ h => hlast (hi ▸ h)

/-- The virtual values of the mirror image of the threshold vector are the indicator of the
types up to `j`: here `gap < 0` on `[j, i₁)`, the gap at `i₁` is nonnegative, and it is
nonpositive if `i₁` is the last type. -/
theorem virtualValue_negThreshold {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    {j i₁ : ℕ} (hji : j < i₁) (hneg : ∀ h, j ≤ h → h < i₁ → ext (gap w M) h < 0)
    (hend : 0 ≤ ext (gap w M) i₁) (hlast : i₁ + 1 = N → ext (gap w M) i₁ ≤ 0) :
    virtualValue k (fun l : Fin N => negThreshold k w M j i₁ l) w M =
      fun i : Fin N => if (i : ℕ) ≤ j then (1 : ℝ) else 0 := by
  funext i
  show _ = if (i : ℕ) ≤ j then (1 : ℝ) else 0
  rcases Nat.lt_or_ge j (i : ℕ) with h1 | h1
  · rcases Nat.lt_or_ge i₁ (i : ℕ) with h2 | h2
    · rw [virtualValue_negThreshold_of_gt hji hend i h2, ite_eq_right (by omega)]
    · rw [virtualValue_negThreshold_of_mem_stretch hk hw hneg i h1 h2
        fun h h' => hlast (by omega), ite_eq_right (by omega)]
  · rw [virtualValue_negThreshold_of_le hji hneg i h1, ite_eq_left h1]

/-- With a stretch of one edge, the vector at its upper type is `k * g / (w + k * g + extra)`,
`g` minus the gap at the lower type. -/
example (k : ℝ) (w M : Fin N → ℝ) :
    negThreshold k w M 0 1 1 =
      k * (-ext (gap w M) 0) /
        (ext w 1 + k * (-ext (gap w M) 0) + k * max (ext (gap w M) 1) 0) := by
  simp [negThreshold, negFactor]

end FinPartnership

end Auctions
