/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Virtual

/-!
# The virtual map is linear and injective

For fixed probabilities `w`, anchor weights `M` and multiplier `k`, the map
`v ↦ virtualValue k v w M` is linear and fixes the constants (`virtualMap`).  For `k ≥ 0` and
`w > 0` its matrix is strictly diagonally dominant with nonpositive entries off the diagonal,
which gives a minimum principle: at a type where `v` is smallest the virtual value is at most
the value (`virtualValue_le_of_forall_le`).  Hence a vector with nonnegative virtual values is
nonnegative (`nonneg_of_virtualValue_nonneg`) and the map is injective
(`virtualValue_injective`).  No condition on `M` is used in this file.
-/

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- The virtual map is additive. -/
theorem virtualValue_add (k : ℝ) (v v' w M : Fin N → ℝ) :
    virtualValue k (v + v') w M = virtualValue k v w M + virtualValue k v' w M := by
  funext i
  simp only [Pi.add_apply, virtualValue, ext_add]
  split_ifs <;> ring

/-- The virtual map commutes with multiplication by a constant. -/
theorem virtualValue_smul (k c : ℝ) (v w M : Fin N → ℝ) :
    virtualValue k (c • v) w M = c • virtualValue k v w M := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, virtualValue, ext_smul]
  split_ifs <;> ring

/-- The virtual value of a constant vector is that constant. -/
theorem virtualValue_const (k c : ℝ) (w M : Fin N → ℝ) :
    virtualValue k (fun _ => c) w M = fun _ => c := by
  funext i
  have h2 : ext (fun _ : Fin N => c) ((i : ℕ) - 1) = c :=
    ext_restrict (fun _ => c) (by have := i.2; omega)
  by_cases ha : (i : ℕ) + 1 < N
  · have h1 : ext (fun _ : Fin N => c) ((i : ℕ) + 1) = c := ext_restrict (fun _ => c) ha
    simp [virtualValue, h1, h2]
  · simp [virtualValue, ha, h2]

/-- The virtual map `v ↦ virtualValue k v w M` as a linear map. -/
noncomputable def virtualMap (k : ℝ) (w M : Fin N → ℝ) : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun v := virtualValue k v w M
  map_add' v v' := virtualValue_add k v v' w M
  map_smul' c v := virtualValue_smul k c v w M

@[simp]
theorem virtualMap_apply (k : ℝ) (w M v : Fin N → ℝ) :
    virtualMap k w M v = virtualValue k v w M :=
  rfl

/-- The virtual map commutes with negation. -/
theorem virtualValue_neg (k : ℝ) (v w M : Fin N → ℝ) :
    virtualValue k (-v) w M = -virtualValue k v w M :=
  map_neg (virtualMap k w M) v

/-- The virtual map commutes with subtraction. -/
theorem virtualValue_sub (k : ℝ) (v v' w M : Fin N → ℝ) :
    virtualValue k (v - v') w M = virtualValue k v w M - virtualValue k v' w M :=
  map_sub (virtualMap k w M) v v'

/-- The virtual value of `1 - v` is one minus the virtual value of `v`. -/
theorem virtualValue_one_sub (k : ℝ) (v w M : Fin N → ℝ) :
    virtualValue k (fun i => 1 - v i) w M = fun i => 1 - virtualValue k v w M i := by
  have h := virtualValue_sub k (fun _ => 1) v w M
  rw [virtualValue_const] at h
  exact h

/-- Minimum principle: at a type where `v` is smallest, the virtual value is at most the value:
in formula (17) the upper neighbour enters with a nonnegative difference and the lower one with
a nonpositive difference. -/
theorem virtualValue_le_of_forall_le {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) {i : Fin N} (hi : ∀ l, v i ≤ v l) : virtualValue k v w M i ≤ v i := by
  have h3 := mul_self_sub_virtualValue (k := k) (v := v) (M := M) (hw i).ne'
  have hc : 0 ≤ upWeight k w M i * (ext v ((i : ℕ) + 1) - v i) := by
    rcases Nat.lt_or_ge ((i : ℕ) + 1) N with hN | hN
    · rw [ext_of_lt _ hN]
      exact mul_nonneg (upWeight_nonneg hk w M i) (sub_nonneg.mpr (hi _))
    · rw [upWeight_of_last k w M (by have := i.2; omega), zero_mul]
  have hd : downWeight k w M i * (v i - ext v ((i : ℕ) - 1)) ≤ 0 := by
    have hl : (i : ℕ) - 1 < N := by have := i.2; omega
    rw [ext_of_lt _ hl]
    exact mul_nonpos_of_nonneg_of_nonpos (downWeight_nonneg hk w M i) (sub_nonpos.mpr (hi _))
  have h5 : w i * virtualValue k v w M i ≤ w i * v i := by
    rw [mul_sub] at h3
    linarith
  exact le_of_mul_le_mul_left h5 (hw i)

/-- A vector whose virtual values are nonnegative is nonnegative. -/
theorem nonneg_of_virtualValue_nonneg {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (h : ∀ i, 0 ≤ virtualValue k v w M i) (i : Fin N) : 0 ≤ v i := by
  have : Nonempty (Fin N) := ⟨i⟩
  obtain ⟨l, hl⟩ := Finite.exists_min v
  exact (h l).trans ((virtualValue_le_of_forall_le hk hw hl).trans (hl i))

/-- The virtual map is injective. -/
theorem virtualValue_injective {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i) :
    Function.Injective fun v : Fin N → ℝ => virtualValue k v w M := by
  intro v v' hvv
  have hvv' : virtualValue k v w M = virtualValue k v' w M := hvv
  funext i
  have h1 := nonneg_of_virtualValue_nonneg (v := v - v') (M := M) hk hw
    (fun l => by rw [virtualValue_sub, hvv', sub_self]; exact le_rfl) i
  have h2 := nonneg_of_virtualValue_nonneg (v := v' - v) (M := M) hk hw
    (fun l => by rw [virtualValue_sub, hvv', sub_self]; exact le_rfl) i
  simp only [Pi.sub_apply] at h1 h2
  linarith

/-- With multiplier `0` the virtual value is the value. -/
example (v w M : Fin N → ℝ) : virtualValue 0 v w M = v := by
  funext i
  simp [virtualValue]

end FinPartnership

end Auctions
