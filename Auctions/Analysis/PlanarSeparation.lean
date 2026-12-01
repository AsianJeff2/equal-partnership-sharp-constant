/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib

/-!
# A multiplier from strict separation in the plane

Let `H` be a closed convex set of pairs `(objective, constraint)` in `ℝ × ℝ` that is a lower
set in both coordinates and contains `(0, 0)`.  If `(c, 0) ∉ H`, there is a multiplier `κ ≥ 0`
with `objective + κ * constraint < c` on all of `H` (`exists_multiplier_of_isClosed_convex`).
No point with a positive constraint value is required: closedness of `H` takes its place, and
in the strict separation of the point `(c, 0)` from `H` (`geometric_hahn_banach_closed_point`)
the separating functional has a positive first coordinate, because `(0, 0) ∈ H` and `H` is a
lower set.

Sets of this kind come from a compact family: the pairs that lie below a continuous objective
and below continuous constraint functions at some point of a compact set form a closed set
(`isClosed_setOf_exists_le`).

`Auctions.exists_multiplier_of_convex` is the companion statement for a convex set that need
not be closed, with a point of positive constraint value.
-/

open Set

namespace Auctions

/-- A point outside a closed convex set of the plane is strictly separated from it by a line
`z.1 * A + z.2 * B = u`.

Proof sketch. `obtain ⟨f, u, hH, hx⟩ := geometric_hahn_banach_closed_point hc hcl hx` and take
`A = f (1, 0)`, `B = f (0, 1)`.  For every `z : ℝ × ℝ`, `f z = z.1 * A + z.2 * B`: write
`z = z.1 • (1, 0) + z.2 • (0, 1)` (`Prod.ext` with `simp`) and use `map_add`, `map_smul`,
`smul_eq_mul`. -/
theorem exists_strict_separation_of_isClosed {H : Set (ℝ × ℝ)} (hc : Convex ℝ H)
    (hcl : IsClosed H) {x : ℝ × ℝ} (hx : x ∉ H) :
    ∃ A B u : ℝ, (∀ z ∈ H, z.1 * A + z.2 * B < u) ∧ u < x.1 * A + x.2 * B := by
  obtain ⟨f, u, hH, hx⟩ := _root_.geometric_hahn_banach_closed_point hc hcl hx
  have hf : ∀ z : ℝ × ℝ, f z = z.1 * f (1, 0) + z.2 * f (0, 1) := by
    intro z
    have hz : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨f (1, 0), f (0, 1), u, fun z hz => ?_, ?_⟩
  · rw [← hf z]; exact hH z hz
  · rw [← hf x]; exact hx

/-- **Lagrangian duality in the plane for a closed convex lower set.**  If `H` is closed,
convex, a lower set in both coordinates and contains `(0, 0)` but not `(c, 0)`, then for some
`κ ≥ 0` the combination `z.1 + κ * z.2` is less than `c` on all of `H`.

Proof sketch. Take `A`, `B`, `u` from `exists_strict_separation_of_isClosed` at `x = (c, 0)`,
so `z.1 * A + z.2 * B < u` on `H` and `u < c * A`.  From `(0, 0) ∈ H`: `0 < u`.  `0 ≤ A`:
otherwise `(u / A, 0) ∈ H` by `hlow` from `(0, 0)` (`u / A ≤ 0`), and the inequality reads
`u < u` (`div_mul_cancel₀`).  `0 ≤ B` in the same way with `(0, u / B)`.  Then `0 < c * A`
gives `A ≠ 0`, so `0 < A`.  Take `κ = B / A` (`div_nonneg`); for `z ∈ H`,
`(z.1 + B / A * z.2) * A = z.1 * A + z.2 * B < c * A` (`field_simp`), and divide by `A`
(`lt_of_mul_lt_mul_right`). -/
theorem exists_multiplier_of_isClosed_convex {H : Set (ℝ × ℝ)} (hc : Convex ℝ H)
    (hcl : IsClosed H) (hlow : ∀ z ∈ H, ∀ z' : ℝ × ℝ, z'.1 ≤ z.1 → z'.2 ≤ z.2 → z' ∈ H)
    (h0 : ((0, 0) : ℝ × ℝ) ∈ H) {c : ℝ} (hc0 : ((c, 0) : ℝ × ℝ) ∉ H) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ z ∈ H, z.1 + κ * z.2 < c := by
  obtain ⟨A, B, u, hH, hcu⟩ := exists_strict_separation_of_isClosed hc hcl hc0
  simp only [zero_mul, add_zero] at hcu
  have hu : 0 < u := by simpa using hH _ h0
  have hA : 0 ≤ A := by
    by_contra hA
    push Not at hA
    have hmem : ((u / A, 0) : ℝ × ℝ) ∈ H :=
      hlow _ h0 _ (div_nonpos_of_nonneg_of_nonpos hu.le hA.le) le_rfl
    have := hH _ hmem
    simp only [zero_mul, add_zero] at this
    rw [div_mul_cancel₀ _ hA.ne] at this
    exact lt_irrefl _ this
  have hB : 0 ≤ B := by
    by_contra hB
    push Not at hB
    have hmem : ((0, u / B) : ℝ × ℝ) ∈ H :=
      hlow _ h0 _ le_rfl (div_nonpos_of_nonneg_of_nonpos hu.le hB.le)
    have := hH _ hmem
    simp only [zero_mul, zero_add] at this
    rw [div_mul_cancel₀ _ hB.ne] at this
    exact lt_irrefl _ this
  have hA0 : 0 < A := by
    rcases hA.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hcu; linarith
  refine ⟨B / A, div_nonneg hB hA0.le, fun z hz => ?_⟩
  have h1 : (z.1 + B / A * z.2) * A = z.1 * A + z.2 * B := by
    field_simp
  have h2 : (z.1 + B / A * z.2) * A < c * A := by
    rw [h1]; exact (hH z hz).trans hcu
  exact lt_of_mul_lt_mul_right h2 hA0.le

/-- The pairs that lie below a continuous function `f` and below every member of a family of
continuous functions `g i`, `i ∈ S`, at some point of a compact set `K`, form a closed subset of
the plane: the set is the image of a closed subset of `K × (ℝ × ℝ)` under the projection along
the compact factor, which is a closed map. -/
theorem isClosed_setOf_exists_le {Y ι : Type*} [TopologicalSpace Y] {K : Set Y}
    (hK : IsCompact K) {f : Y → ℝ} (hf : Continuous f) {g : ι → Y → ℝ} (S : Set ι)
    (hg : ∀ i ∈ S, Continuous (g i)) :
    IsClosed {z : ℝ × ℝ | ∃ y ∈ K, z.1 ≤ f y ∧ ∀ i ∈ S, z.2 ≤ g i y} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hC : IsClosed {q : K × (ℝ × ℝ) | q.2.1 ≤ f q.1 ∧ ∀ i ∈ S, q.2.2 ≤ g i q.1} := by
    have h1 : IsClosed {q : K × (ℝ × ℝ) | q.2.1 ≤ f q.1} :=
      isClosed_le (continuous_fst.comp continuous_snd)
        (hf.comp (continuous_subtype_val.comp continuous_fst))
    have h2 : IsClosed {q : K × (ℝ × ℝ) | ∀ i ∈ S, q.2.2 ≤ g i q.1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_biInter fun i hi =>
        isClosed_le (continuous_snd.comp continuous_snd)
          ((hg i hi).comp (continuous_subtype_val.comp continuous_fst))
    exact h1.inter h2
  convert isClosedMap_snd_of_compactSpace _ hC using 1
  ext z
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    exact ⟨(⟨y, hy⟩, z), ⟨h1, h2⟩, rfl⟩
  · rintro ⟨⟨y, z'⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨y.1, y.2, h1, h2⟩

/-- The closed lower quadrant with corner `(0, 0)` does not contain `(1, 0)`; the statement
then gives a multiplier (any `κ ≥ 0` works here). -/
example : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ z ∈ (Iic (0 : ℝ) ×ˢ Iic (0 : ℝ)), z.1 + κ * z.2 < 1 :=
  ⟨0, le_rfl, fun z hz => by
    have h1 : z.1 ≤ 0 := hz.1
    linarith⟩

end Auctions
