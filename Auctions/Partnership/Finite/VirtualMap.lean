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

/-- The virtual map is additive.

Proof sketch.  `funext i`; unfold `virtualValue`; rewrite `ext (v + v')` with `ext_add` and
`(v + v') i` with `Pi.add_apply`; `split_ifs <;> ring`. -/
theorem virtualValue_add (k : ℝ) (v v' w M : Fin N → ℝ) :
    virtualValue k (v + v') w M = virtualValue k v w M + virtualValue k v' w M := by
  sorry

/-- The virtual map commutes with multiplication by a constant.

Proof sketch.  `funext i`; unfold `virtualValue`; rewrite with `ext_smul`, `Pi.smul_apply`,
`smul_eq_mul`; `split_ifs <;> ring`. -/
theorem virtualValue_smul (k c : ℝ) (v w M : Fin N → ℝ) :
    virtualValue k (c • v) w M = c • virtualValue k v w M := by
  sorry

/-- The virtual value of a constant vector is that constant.

Proof sketch.  `funext i`; unfold `virtualValue`.  In the first bracket `i + 1 < N`, so
`ext (fun _ => c) (i + 1) = c` (`ext_of_lt`) and the difference is zero; in the second
`i - 1 < N`, likewise.  Both brackets vanish (`split_ifs`, `sub_self`, `mul_zero`). -/
theorem virtualValue_const (k c : ℝ) (w M : Fin N → ℝ) :
    virtualValue k (fun _ => c) w M = fun _ => c := by
  sorry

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

/-- Minimum principle: at a type where `v` is smallest, the virtual value is at most the value.

Proof sketch.  Unfold `virtualValue`; it suffices that `0 ≤ k / w i * (R - L)` (`sub_le_self`,
`mul_nonneg`, `div_nonneg`).  `R` is zero or `max (gap w M i) 0 * (ext v (i + 1) - v i)` with
`ext v (i + 1) = v ⟨i + 1, _⟩ ≥ v i` (`ext_of_lt`, `hi`), so `0 ≤ R` (`le_max_right`);
`L` is zero or `max _ 0 * (v i - ext v (i - 1))` with `ext v (i - 1) = v ⟨i - 1, _⟩ ≥ v i`, so
`L ≤ 0` (`mul_nonpos_of_nonneg_of_nonpos`). -/
theorem virtualValue_le_of_forall_le {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) {i : Fin N} (hi : ∀ l, v i ≤ v l) : virtualValue k v w M i ≤ v i := by
  sorry

/-- A vector whose virtual values are nonnegative is nonnegative.

Proof sketch.  The type `Fin N` is nonempty (it contains `i`); `Finite.exists_min v` gives
`l` with `v l ≤ v i'` for all `i'`.  Then
`0 ≤ virtualValue k v w M l ≤ v l ≤ v i` by `virtualValue_le_of_forall_le`. -/
theorem nonneg_of_virtualValue_nonneg {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (h : ∀ i, 0 ≤ virtualValue k v w M i) (i : Fin N) : 0 ≤ v i := by
  sorry

/-- The virtual map is injective.

Proof sketch.  If `v`, `v'` have the same virtual values then by `virtualValue_sub` the virtual
values of `v - v'` and of `v' - v` are zero; `nonneg_of_virtualValue_nonneg` applied to both gives
`v' i ≤ v i` and `v i ≤ v' i` for every `i` (`funext`, `le_antisymm`, `sub_nonneg`). -/
theorem virtualValue_injective {k : ℝ} {w M : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i) :
    Function.Injective fun v : Fin N → ℝ => virtualValue k v w M := by
  sorry

/-- With multiplier `0` the virtual value is the value. -/
example (v w M : Fin N → ℝ) : virtualValue 0 v w M = v := by
  funext i
  simp [virtualValue]

end FinPartnership

end Auctions
