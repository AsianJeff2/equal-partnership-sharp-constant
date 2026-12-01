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
the strict separation of the point `(c, 0)` from `H` (`geometric_hahn_banach_closed_point`)
cannot be by a vertical line because `(0, 0) ∈ H`.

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
  sorry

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
  sorry

/-- The closed lower quadrant with corner `(0, 0)` does not contain `(1, 0)`; the statement
then gives a multiplier (any `κ ≥ 0` works here). -/
example : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ z ∈ (Iic (0 : ℝ) ×ˢ Iic (0 : ℝ)), z.1 + κ * z.2 < 1 :=
  ⟨0, le_rfl, fun z hz => by
    have h1 : z.1 ≤ 0 := hz.1
    linarith⟩

end Auctions
