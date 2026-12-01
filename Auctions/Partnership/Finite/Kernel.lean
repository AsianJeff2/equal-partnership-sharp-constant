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

`exists_kernel` collects the properties: the inverse is given by a matrix with nonnegative
entries and row sums one, which is a two-sided inverse of the virtual map and preserves
nondecreasing vectors.
-/

namespace Auctions

namespace FinPartnership

open Set

variable {N : ℕ}

/-- A type that does not depend on its lower neighbour (the gap just below it is nonnegative,
or it is the first type) has value at least its virtual value, when the virtual values are
nondecreasing.

Proof sketch.  Strong induction on `N - i`, for all `i`.  By `mul_virtualValue` and `hi` (the
second bracket vanishes: `max (-g) 0 = 0` for `0 ≤ g`, through `ext_of_lt`),
`w i * (v i - α i) = c * (ext v (i + 1) - v i)` with `c = k * max (gap w M i) 0` if `i + 1 < N`
and the right side zero otherwise.  If `i + 1 = N` or `gap w M i ≤ 0` then `v i = α i`.
Otherwise let `j = ⟨i + 1, _⟩`; its only lower neighbour is `i` with `0 < gap w M i`, so the
induction hypothesis gives `α j ≤ v j`, and `α i ≤ α j` by `hmono`; then
`(w i + c) * (v i - α i) = c * (v j - α i) ≥ 0` and `0 < w i + c`. -/
theorem virtualValue_le_self_of_monotone {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hmono : Monotone (virtualValue k v w M)) (i : Fin N)
    (hi : ∀ h : Fin N, (h : ℕ) + 1 = i → 0 ≤ gap w M h) : virtualValue k v w M i ≤ v i := by
  sorry

/-- A type that does not depend on its upper neighbour (its gap is nonpositive, or it is the
last type) has value at most its virtual value, when the virtual values are nondecreasing.

Proof sketch.  Strong induction on `i`, for all `i`.  By `mul_virtualValue` and `hi` (the first
bracket vanishes), `w i * (α i - v i) = d * (v i - ext v (i - 1))` with
`d = k * max (-gap w M ⟨i - 1, _⟩) 0` if `0 < i` and the right side zero otherwise.  If `i = 0`
or `0 ≤ gap w M ⟨i - 1, _⟩` then `v i = α i`.  Otherwise the type `l = ⟨i - 1, _⟩` has a negative
gap, so the induction hypothesis gives `v l ≤ α l ≤ α i`, and
`(w i + d) * (α i - v i) = d * (α i - v l) ≥ 0`. -/
theorem self_le_virtualValue_of_monotone {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hmono : Monotone (virtualValue k v w M)) (i : Fin N)
    (hi : (i : ℕ) + 1 < N → gap w M i ≤ 0) : v i ≤ virtualValue k v w M i := by
  sorry

/-- An edge with a positive gap: the lower type depends on the upper one, and `v i ≤ v j`.

Proof sketch.  Write `α = virtualValue k v w M`.  The type `j` does not depend on `i`, so
`α j ≤ v j` (`virtualValue_le_self_of_monotone`).  By `mul_virtualValue` at `i`,
`(w i + c + d) * v i = w i * α i + c * v j + d * ext v (i - 1)` with `c = k * gap w M i > 0`
(or `c = 0` if `k = 0`) and `d = k * max (-gap w M ⟨i - 1, _⟩) 0` (zero if `i = 0`).  It suffices
that `α i ≤ v j` (true: `α i ≤ α j ≤ v j`) and, when `d ≠ 0`, that `v ⟨i - 1, _⟩ ≤ v j`: then
the gap at `i - 1` is negative, `self_le_virtualValue_of_monotone` gives
`v ⟨i - 1, _⟩ ≤ α ⟨i - 1, _⟩ ≤ α j ≤ v j`.  Conclude with `nlinarith` or by dividing by
`w i + c + d > 0`. -/
theorem le_succ_of_gap_pos {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (hmono : Monotone (virtualValue k v w M)) {i j : Fin N} (hij : (i : ℕ) + 1 = j)
    (hgap : 0 < gap w M i) : v i ≤ v j := by
  sorry

/-- An edge with a negative gap: the upper type depends on the lower one, and `v i ≤ v j`.

Proof sketch.  Mirror image of `le_succ_of_gap_pos`.  The type `i` does not depend on `j`, so
`v i ≤ α i` (`self_le_virtualValue_of_monotone`).  By `mul_virtualValue` at `j`,
`(w j + c + d) * v j = w j * α j + c * ext v (j + 1) + d * v i` with `d = k * (-gap w M i)` and
`c = k * max (gap w M j) 0` (zero if `j + 1 = N`).  It suffices that `v i ≤ α j` (true:
`v i ≤ α i ≤ α j`) and, when `c ≠ 0`, that `v i ≤ v ⟨j + 1, _⟩`: then the gap at `j` is positive
and `virtualValue_le_self_of_monotone` gives `v i ≤ α i ≤ α ⟨j + 1, _⟩ ≤ v ⟨j + 1, _⟩`. -/
theorem le_succ_of_gap_neg {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k) (hw : ∀ i, 0 < w i)
    (hmono : Monotone (virtualValue k v w M)) {i j : Fin N} (hij : (i : ℕ) + 1 = j)
    (hgap : gap w M i < 0) : v i ≤ v j := by
  sorry

/-- Each step of `v` is nonnegative when the virtual values are nondecreasing.

Proof sketch.  `rcases lt_trichotomy (gap w M i) 0`: negative gap, `le_succ_of_gap_neg`;
positive gap, `le_succ_of_gap_pos`; zero gap: `v i ≤ α i` by
`self_le_virtualValue_of_monotone`, `α i ≤ α j` by `hmono`, and `α j ≤ v j` by
`virtualValue_le_self_of_monotone` (the only lower neighbour of `j` is `i`, by `Fin.ext`). -/
theorem le_succ_of_monotone_virtualValue {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hmono : Monotone (virtualValue k v w M)) {i j : Fin N}
    (hij : (i : ℕ) + 1 = j) : v i ≤ v j := by
  sorry

/-- A vector with nondecreasing virtual values is nondecreasing. -/
theorem monotone_of_monotone_virtualValue {k : ℝ} {v w M : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hmono : Monotone (virtualValue k v w M)) : Monotone v :=
  monotone_of_forall_succ_le fun _ _ hij => le_succ_of_monotone_virtualValue hk hw hmono hij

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

/-- **Headline** (inverse kernel).  For `k ∈ (0, 1)`, anchor weights `M` and probabilities
`w > 0` with sum one, the virtual map has an inverse given by a matrix `K` with nonnegative
entries and row sums one; `K` is a two-sided inverse and maps nondecreasing vectors to
nondecreasing vectors.

Proof sketch.  Take `e` from `exists_linearEquiv_virtualValue` and
`K = LinearMap.toMatrix' (e.symm : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ))`, so that
`K.mulVec f = e.symm f` (`LinearMap.toMatrix'_mulVec`).  Two-sided inverse:
`LinearEquiv.symm_apply_apply`, `LinearEquiv.apply_symm_apply`.  Entries:
`K i j = K.mulVec (Pi.single j 1) i` (`Matrix.mulVec_single_one`), and the virtual values of
`K.mulVec (Pi.single j 1)` are `Pi.single j 1 ≥ 0`, so `nonneg_of_virtualValue_nonneg` applies.
Row sums: `∑ j, K i j = K.mulVec (fun _ => 1) i` (unfold `Matrix.mulVec`, `dotProduct`,
`mul_one`), and `K.mulVec (fun _ => 1) = fun _ => 1` by `virtualValue_const` and the inverse
property.  Monotone vectors: `monotone_of_monotone_virtualValue` applied to `K.mulVec f`, whose
virtual values are `f`.  The hypotheses `hM`, `hw1` and `k < 1` are not needed. -/
theorem exists_kernel {k : ℝ} {w M : Fin N → ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (hM : M ∈ anchors N) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) : ∃ K : Matrix (Fin N) (Fin N) ℝ, (∀ i j, 0 ≤ K i j) ∧
      (∀ i, ∑ j, K i j = 1) ∧
      (∀ v, K.mulVec (virtualValue k v w M) = v) ∧
      (∀ f, virtualValue k (K.mulVec f) w M = f) ∧
      ∀ f : Fin N → ℝ, Monotone f → Monotone (K.mulVec f) := by
  sorry

end FinPartnership

end Auctions
