/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.VirtualMap
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The inverse kernel of the virtual map

For `k ≥ 0` and probabilities `w > 0` the virtual map `v ↦ virtualValue k v w M` is a linear
bijection of `Fin N → ℝ` (`exists_linearEquiv_virtualValue`).  Its inverse preserves
nondecreasing vectors (`monotone_of_monotone_virtualValue`): the edge between two neighbouring
types is used in one direction only, so a type that does not depend on its lower neighbour has
value at least its virtual value, a type that does not depend on its upper neighbour has value
at most its virtual value, and each edge is then compared by the sign of its gap.

The comparisons are made with formula (17) in the form of a weighted mean
(`weights_mul_self`, `le_mean_of_le`, `mean_le_of_le`).

`exists_kernel_of_nonneg` and `exists_kernel` collect the properties: the inverse is given by a matrix with nonnegative
entries and row sums one, which is a two-sided inverse of the virtual map and preserves
nondecreasing vectors.
-/

namespace Auctions

namespace FinPartnership

open Set

variable {N : ℕ}

/-! ### Weighted means -/

/-- A lower bound for a weighted mean: if `(w + c + d) * x = w * α + c * y + d * z` with `w > 0`
and `c, d ≥ 0`, and `m` is at most `α`, at most `y` unless `c = 0`, and at most `z` unless
`d = 0`, then `m ≤ x`. -/
theorem le_mean_of_le {w c d x α y z m : ℝ} (hw : 0 < w) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : (w + c + d) * x = w * α + c * y + d * z) (hα : m ≤ α) (hy : c = 0 ∨ m ≤ y)
    (hz : d = 0 ∨ m ≤ z) : m ≤ x := by
  have hcy : c * m ≤ c * y := by
    rcases hy with hy | hy
    · rw [hy, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left hy hc
  have hdz : d * m ≤ d * z := by
    rcases hz with hz | hz
    · rw [hz, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left hz hd
  have hwα : w * m ≤ w * α := mul_le_mul_of_nonneg_left hα hw.le
  have h1 : (w + c + d) * m ≤ (w + c + d) * x := by rw [h]; linarith
  exact le_of_mul_le_mul_left h1 (by linarith)

/-- An upper bound for a weighted mean: the mirror image of `le_mean_of_le`. -/
theorem mean_le_of_le {w c d x α y z m : ℝ} (hw : 0 < w) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : (w + c + d) * x = w * α + c * y + d * z) (hα : α ≤ m) (hy : c = 0 ∨ y ≤ m)
    (hz : d = 0 ∨ z ≤ m) : x ≤ m := by
  have hcy : c * y ≤ c * m := by
    rcases hy with hy | hy
    · rw [hy, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left hy hc
  have hdz : d * z ≤ d * m := by
    rcases hz with hz | hz
    · rw [hz, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left hz hd
  have hwα : w * α ≤ w * m := mul_le_mul_of_nonneg_left hα hw.le
  have h1 : (w + c + d) * x ≤ (w + c + d) * m := by rw [h]; linarith
  exact le_of_mul_le_mul_left h1 (by linarith)

/-! ### The neighbours of a type -/

/-- The upper neighbour of a type either has weight zero or has value at least the virtual
value of the type, if the virtual values are nondecreasing and the upper neighbour has value
at least its own virtual value whenever the gap between the two is positive. -/
theorem upWeight_eq_zero_or_le_succ {k : ℝ} {v w M : Fin N → ℝ}
    (hmono : Monotone (virtualValue k v w M)) (i : Fin N)
    (hnext : ∀ j : Fin N, (i : ℕ) + 1 = j → 0 < gap w M i → virtualValue k v w M j ≤ v j) :
    upWeight k w M i = 0 ∨ virtualValue k v w M i ≤ ext v ((i : ℕ) + 1) := by
  rcases Nat.lt_or_ge ((i : ℕ) + 1) N with hN | hN
  · rcases le_or_gt (gap w M i) 0 with hg | hg
    · exact Or.inl (upWeight_of_gap_nonpos k hg)
    · right
      have hij : (i : ℕ) + 1 = (⟨(i : ℕ) + 1, hN⟩ : Fin N) := rfl
      rw [ext_succ_of_eq v hij]
      exact (hmono (Fin.le_def.mpr (Nat.le_succ _))).trans (hnext _ hij hg)
  · exact Or.inl (upWeight_of_last k w M (by have := i.2; omega))

/-- The lower neighbour of a type either has weight zero or has value at most the virtual value
of the type, if the virtual values are nondecreasing and the lower neighbour has value at most
its own virtual value whenever the gap between the two is negative. -/
theorem downWeight_eq_zero_or_pred_le {k : ℝ} {v w M : Fin N → ℝ}
    (hmono : Monotone (virtualValue k v w M)) (i : Fin N)
    (hprev : ∀ l : Fin N, (l : ℕ) + 1 = i → gap w M l < 0 → v l ≤ virtualValue k v w M l) :
    downWeight k w M i = 0 ∨ ext v ((i : ℕ) - 1) ≤ virtualValue k v w M i := by
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
  · exact Or.inl (downWeight_of_first k w M h0)
  · have hl : (i : ℕ) - 1 < N := by have := i.2; omega
    have hli : ((⟨(i : ℕ) - 1, hl⟩ : Fin N) : ℕ) + 1 = i := by simp only; omega
    rcases le_or_gt 0 (gap w M ⟨(i : ℕ) - 1, hl⟩) with hg | hg
    · exact Or.inl (downWeight_of_gap_nonneg k hli hg)
    · right
      rw [ext_pred_of_eq v hli]
      exact (hprev _ hli hg).trans (hmono (Fin.le_def.mpr (Nat.sub_le _ _)))

/-- The lower weight vanishes at a type that does not depend on its lower neighbour. -/
theorem downWeight_eq_zero_of_forall {k : ℝ} {w M : Fin N → ℝ} (i : Fin N)
    (hi : ∀ h : Fin N, (h : ℕ) + 1 = i → 0 ≤ gap w M h) : downWeight k w M i = 0 := by
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
  · exact downWeight_of_first k w M h0
  · have hl : (i : ℕ) - 1 < N := by have := i.2; omega
    have hli : ((⟨(i : ℕ) - 1, hl⟩ : Fin N) : ℕ) + 1 = i := by simp only; omega
    exact downWeight_of_gap_nonneg k hli (hi _ hli)

/-- The upper weight vanishes at a type that does not depend on its upper neighbour. -/
theorem upWeight_eq_zero_of_imp {k : ℝ} {w M : Fin N → ℝ} (i : Fin N)
    (hi : (i : ℕ) + 1 < N → gap w M i ≤ 0) : upWeight k w M i = 0 := by
  rcases Nat.lt_or_ge ((i : ℕ) + 1) N with hN | hN
  · exact upWeight_of_gap_nonpos k (hi hN)
  · exact upWeight_of_last k w M (by have := i.2; omega)

/-! ### Values and virtual values at the ends of an edge -/

/-- One step of `virtualValue_le_self_of_monotone`: the statement at `i`, given the statement at
the upper neighbour when the gap at `i` is positive. -/
theorem virtualValue_le_self_of_succ {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hmono : Monotone (virtualValue k v w M)) (i : Fin N)
    (hi : ∀ h : Fin N, (h : ℕ) + 1 = i → 0 ≤ gap w M h)
    (hnext : ∀ j : Fin N, (i : ℕ) + 1 = j → 0 < gap w M i → virtualValue k v w M j ≤ v j) :
    virtualValue k v w M i ≤ v i :=
  le_mean_of_le (hw i) (upWeight_nonneg hk w M i) (downWeight_nonneg hk w M i)
    (weights_mul_self (hw i).ne') le_rfl (upWeight_eq_zero_or_le_succ hmono i hnext)
    (Or.inl (downWeight_eq_zero_of_forall i hi))

/-- A type that does not depend on its lower neighbour (the gap just below it is nonnegative,
or it is the first type) has value at least its virtual value, when the virtual values are
nondecreasing. -/
theorem virtualValue_le_self_of_monotone {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hmono : Monotone (virtualValue k v w M)) (i : Fin N)
    (hi : ∀ h : Fin N, (h : ℕ) + 1 = i → 0 ≤ gap w M h) : virtualValue k v w M i ≤ v i := by
  generalize hn : N - (i : ℕ) = n
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    refine virtualValue_le_self_of_succ hk hw hmono i hi fun j hij hgap => ?_
    refine ih (N - (j : ℕ)) (by have := j.2; omega) j (fun h hh => ?_) rfl
    have hhi : h = i := Fin.ext (by omega)
    rw [hhi]
    exact hgap.le

/-- One step of `self_le_virtualValue_of_monotone`: the statement at `i`, given the statement at
the lower neighbour when the gap just below `i` is negative. -/
theorem self_le_virtualValue_of_pred {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hmono : Monotone (virtualValue k v w M)) (i : Fin N)
    (hi : (i : ℕ) + 1 < N → gap w M i ≤ 0)
    (hprev : ∀ l : Fin N, (l : ℕ) + 1 = i → gap w M l < 0 → v l ≤ virtualValue k v w M l) :
    v i ≤ virtualValue k v w M i :=
  mean_le_of_le (hw i) (upWeight_nonneg hk w M i) (downWeight_nonneg hk w M i)
    (weights_mul_self (hw i).ne') le_rfl (Or.inl (upWeight_eq_zero_of_imp i hi))
    (downWeight_eq_zero_or_pred_le hmono i hprev)

/-- A type that does not depend on its upper neighbour (its gap is nonpositive, or it is the
last type) has value at most its virtual value, when the virtual values are nondecreasing. -/
theorem self_le_virtualValue_of_monotone {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hmono : Monotone (virtualValue k v w M)) (i : Fin N)
    (hi : (i : ℕ) + 1 < N → gap w M i ≤ 0) : v i ≤ virtualValue k v w M i := by
  generalize hn : (i : ℕ) = n
  induction n using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    refine self_le_virtualValue_of_pred hk hw hmono i hi fun l hli hgap => ?_
    exact ih (l : ℕ) (by omega) l (fun _ => hgap.le) rfl

/-- An edge with a positive gap: the lower type depends on the upper one, and `v i ≤ v j`. -/
theorem le_succ_of_gap_pos {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (hmono : Monotone (virtualValue k v w M)) {i j : Fin N} (hij : (i : ℕ) + 1 = j)
    (hgap : 0 < gap w M i) : v i ≤ v j := by
  have hαj : virtualValue k v w M j ≤ v j :=
    virtualValue_le_self_of_monotone hk hw hmono j fun h hh => by
      have hhi : h = i := Fin.ext (by omega)
      rw [hhi]
      exact hgap.le
  have hα : virtualValue k v w M i ≤ v j :=
    (hmono (Fin.le_def.mpr (by omega))).trans hαj
  have hd := downWeight_eq_zero_or_pred_le hmono i fun l _ hl =>
    self_le_virtualValue_of_monotone hk hw hmono l fun _ => hl.le
  have h3 := weights_mul_self (k := k) (v := v) (M := M) (hw i).ne'
  rw [ext_succ_of_eq v hij] at h3
  exact mean_le_of_le (hw i) (upWeight_nonneg hk w M i) (downWeight_nonneg hk w M i) h3 hα
    (Or.inr le_rfl) (hd.imp_right fun h => h.trans hα)

/-- An edge with a negative gap: the upper type depends on the lower one, and `v i ≤ v j`. -/
theorem le_succ_of_gap_neg {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (hmono : Monotone (virtualValue k v w M)) {i j : Fin N} (hij : (i : ℕ) + 1 = j)
    (hgap : gap w M i < 0) : v i ≤ v j := by
  have hαi : v i ≤ virtualValue k v w M i :=
    self_le_virtualValue_of_monotone hk hw hmono i fun _ => hgap.le
  have hα : v i ≤ virtualValue k v w M j :=
    hαi.trans (hmono (Fin.le_def.mpr (by omega)))
  have hc := upWeight_eq_zero_or_le_succ hmono j fun l hjl hl =>
    virtualValue_le_self_of_monotone hk hw hmono l fun h hh => by
      have hhj : h = j := Fin.ext (by omega)
      rw [hhj]
      exact hl.le
  have h3 := weights_mul_self (k := k) (v := v) (M := M) (hw j).ne'
  rw [ext_pred_of_eq v hij] at h3
  exact le_mean_of_le (hw j) (upWeight_nonneg hk w M j) (downWeight_nonneg hk w M j) h3 hα
    (hc.imp_right fun h => hα.trans h) (Or.inr le_rfl)

/-- Each step of `v` is nonnegative when the virtual values are nondecreasing. -/
theorem le_succ_of_monotone_virtualValue {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hmono : Monotone (virtualValue k v w M)) {i j : Fin N}
    (hij : (i : ℕ) + 1 = j) : v i ≤ v j := by
  rcases lt_trichotomy (gap w M i) 0 with hg | hg | hg
  · exact le_succ_of_gap_neg hk hw hmono hij hg
  · have h1 := self_le_virtualValue_of_monotone hk hw hmono i fun _ => hg.le
    have h2 : virtualValue k v w M i ≤ virtualValue k v w M j :=
      hmono (Fin.le_def.mpr (by omega))
    have h3 := virtualValue_le_self_of_monotone hk hw hmono j fun h hh => by
      have hhi : h = i := Fin.ext (by omega)
      rw [hhi]
      exact hg.ge
    exact h1.trans (h2.trans h3)
  · exact le_succ_of_gap_pos hk hw hmono hij hg

/-- A vector with nondecreasing virtual values is nondecreasing. -/
theorem monotone_of_monotone_virtualValue {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hmono : Monotone (virtualValue k v w M)) : Monotone v :=
  monotone_of_forall_succ_le fun _ _ hij => le_succ_of_monotone_virtualValue hk hw hmono hij

/-! ### The inverse and its matrix -/

/-- The virtual map is a linear bijection of `Fin N → ℝ`. -/
theorem exists_linearEquiv_virtualValue {k : ℝ} (w M : Fin N → ℝ) (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) :
    ∃ e : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ), ∀ v, e v = virtualValue k v w M :=
  ⟨LinearEquiv.ofInjectiveEndo (virtualMap k w M) (virtualValue_injective hk hw), fun _ => rfl⟩

/-- Every vector is the vector of virtual values of some vector. -/
theorem exists_virtualValue_eq {k : ℝ} (w M : Fin N → ℝ) (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (f : Fin N → ℝ) : ∃ v, virtualValue k v w M = f := by
  obtain ⟨e, he⟩ := exists_linearEquiv_virtualValue w M hk hw
  exact ⟨e.symm f, by rw [← he, LinearEquiv.apply_symm_apply]⟩

/-- The matrix of the inverse of the virtual map has nonnegative entries: its column `j` is the
vector whose virtual values are the indicator of `j`. -/
theorem toMatrix'_symm_nonneg {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (e : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ)) (he : ∀ v, e v = virtualValue k v w M) (i j : Fin N) :
    0 ≤ LinearMap.toMatrix' (e.symm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) i j := by
  rw [LinearMap.toMatrix'_apply]
  refine nonneg_of_virtualValue_nonneg (M := M) hk hw (fun l => ?_) i
  rw [← he, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, Pi.single_apply]
  split_ifs <;> norm_num

/-- The matrix of the inverse of the virtual map has row sums one: the constant vector `1` is
its own vector of virtual values. -/
theorem toMatrix'_symm_row_sum {k : ℝ} {w M : Fin N → ℝ}
    (e : (Fin N → ℝ) ≃ₗ[ℝ] (Fin N → ℝ)) (he : ∀ v, e v = virtualValue k v w M) (i : Fin N) :
    ∑ j, LinearMap.toMatrix' (e.symm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) i j = 1 := by
  have h1 : e.symm (fun _ => 1) = fun _ => 1 := by
    rw [LinearEquiv.symm_apply_eq, he, virtualValue_const]
  have h2 := congrFun (LinearMap.toMatrix'_mulVec
    (e.symm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (fun _ => 1)) i
  rw [LinearEquiv.coe_coe, h1] at h2
  simpa [Matrix.mulVec, dotProduct] using h2

/-- The inverse kernel for `k ≥ 0` and probabilities `w > 0`, with no condition on `M`: the
virtual map has an inverse given by a matrix `K` with nonnegative entries and row sums one; `K`
is a two-sided inverse and maps nondecreasing vectors to nondecreasing vectors. -/
theorem exists_kernel_of_nonneg {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i) :
    ∃ K : Matrix (Fin N) (Fin N) ℝ, (∀ i j, 0 ≤ K i j) ∧
      (∀ i, ∑ j, K i j = 1) ∧
      (∀ v, K.mulVec (virtualValue k v w M) = v) ∧
      (∀ f, virtualValue k (K.mulVec f) w M = f) ∧
      ∀ f : Fin N → ℝ, Monotone f → Monotone (K.mulVec f) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_virtualValue w M hk hw
  have hK : ∀ f, (LinearMap.toMatrix' (e.symm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))).mulVec f =
      e.symm f := fun f => LinearMap.toMatrix'_mulVec _ f
  refine ⟨_, toMatrix'_symm_nonneg hk hw e he, toMatrix'_symm_row_sum e he, fun v => ?_,
    fun f => ?_, fun f hf => ?_⟩
  · rw [hK, ← he, LinearEquiv.symm_apply_apply]
  · rw [hK, ← he, LinearEquiv.apply_symm_apply]
  · refine monotone_of_monotone_virtualValue (M := M) hk hw ?_
    rw [hK, ← he, LinearEquiv.apply_symm_apply]
    exact hf

set_option linter.unusedVariables false in
/-- **Headline** (inverse kernel).  For `k ∈ (0, 1)`, anchor weights `M` and probabilities
`w > 0` with sum one, the virtual map has an inverse given by a matrix `K` with nonnegative
entries and row sums one; `K` is a two-sided inverse and maps nondecreasing vectors to
nondecreasing vectors.

This is `exists_kernel_of_nonneg`; the hypotheses `hM`, `hw1` and `k < 1` are not used (the
linter is silenced for them), and they are kept so that the statement has the form in which it
is applied. -/
theorem exists_kernel {k : ℝ} {w M : Fin N → ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hM : M ∈ anchors N) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) : ∃ K : Matrix (Fin N) (Fin N) ℝ, (∀ i j, 0 ≤ K i j) ∧
      (∀ i, ∑ j, K i j = 1) ∧
      (∀ v, K.mulVec (virtualValue k v w M) = v) ∧
      (∀ f, virtualValue k (K.mulVec f) w M = f) ∧
      ∀ f : Fin N → ℝ, Monotone f → Monotone (K.mulVec f) :=
  exists_kernel_of_nonneg hk.1.le hw

end FinPartnership

end Auctions
