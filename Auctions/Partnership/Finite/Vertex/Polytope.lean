/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Kernel
import Auctions.Partnership.Finite.Ironing

/-!
# The polytope of the vectors whose cumulative virtual values dominate a given sequence

Fix one side: probabilities `w > 0`, anchor weights `M`, a multiplier `k`, and a sequence `θ`.
`cumPolytope k w M θ` is the set of the nondecreasing vectors `x` whose weighted virtual values
have cumulative sums at least those of `w * θ`, with the same total:

  `∑ j ≤ i, w j * θ j ≤ ∑ j ≤ i, w j * virtualValue k x w M j` for all `i`, and
  `∑ i, w i * virtualValue k x w M i = ∑ i, w i * θ i`.

It is convex and closed, and for `k ∈ (0, 1)`, probabilities with sum one and anchor weights it
is bounded, hence compact.  A nondecreasing vector `v` belongs to the polytope of the ironing
`θ = iron w (virtualValue k v w M)` of its own virtual values (`mem_cumPolytope_iron`).

## Main statements

* `FinPartnership.cumPolytope`: the definition.
* `FinPartnership.convex_cumPolytope`, `FinPartnership.isClosed_cumPolytope`,
  `FinPartnership.isCompact_cumPolytope`.
* `FinPartnership.mem_cumPolytope_iron`.
-/

open Set

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- The nondecreasing vectors `x` whose weighted virtual values have cumulative sums at least
those of `w * θ`, with the same total. -/
def cumPolytope (k : ℝ) (w M θ : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {x | Monotone x ∧
    (∀ i, cum (fun j => w j * θ j) i ≤ cum (fun j => w j * virtualValue k x w M j) i) ∧
    ∑ i, w i * virtualValue k x w M i = ∑ i, w i * θ i}

/-- The cumulative sums of the weighted virtual values are linear in the vector.

Proof sketch. Unfold `cum`; `virtualValue_add`, `virtualValue_smul` (in `VirtualMap.lean`),
`Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`; then `Finset.mul_sum`,
`← Finset.sum_add_distrib` and `Finset.sum_congr` with `ring`. -/
theorem cum_mul_virtualValue_add_smul (k t : ℝ) (x y w M : Fin N → ℝ) (i : Fin N) :
    cum (fun j => w j * virtualValue k (x + t • y) w M j) i =
      cum (fun j => w j * virtualValue k x w M j) i +
        t * cum (fun j => w j * virtualValue k y w M j) i := by
  sorry

/-- The polytope is convex.

Proof sketch. Let `x, y` be members and `a + b = 1`, `a, b ≥ 0`.  Monotonicity: add the two
inequalities multiplied by `a` and `b`.  For the other two conditions,
`virtualValue k (a • x + b • y) w M = a • virtualValue k x w M + b • virtualValue k y w M`
(`virtualValue_add`, `virtualValue_smul`), so each cumulative sum and the total is the same
combination of those of `x` and `y`; the right sides are `(a + b)` times themselves. -/
theorem convex_cumPolytope (k : ℝ) (w M θ : Fin N → ℝ) : Convex ℝ (cumPolytope k w M θ) := by
  sorry

/-- The polytope is closed.

Proof sketch. `x ↦ virtualValue k x w M` is continuous
(`LinearMap.continuous_of_finiteDimensional (virtualMap k w M)`), hence so are its coordinates
and the finite sums.  The set is the intersection of `{x | Monotone x}` (closed: an
intersection over pairs `i ≤ j` of sets `{x | x i ≤ x j}`, `isClosed_le`, `continuous_apply`),
of the closed sets given by the cumulative inequalities (`isClosed_iInter`, `isClosed_le`) and
of one `isClosed_eq`. -/
theorem isClosed_cumPolytope (k : ℝ) (w M θ : Fin N → ℝ) : IsClosed (cumPolytope k w M θ) := by
  sorry

/-- Lower bound for the members of the polytope: every coordinate is at least the first entry
of `θ` (`ext θ 0`).

Proof sketch. Let `o : Fin N` be the index `0` (it exists because `i` does).  The cumulative
inequality at `o` reads `w o * θ o ≤ w o * virtualValue k x w M o` (`cum_zero`), so
`θ o ≤ virtualValue k x w M o ≤ x o` by `virtualValue_le_of_forall_le` (`x o` is the least
entry of the nondecreasing `x`), and `x o ≤ x i`.  Finally `ext θ 0 = θ o` (`ext_of_lt`). -/
theorem ext_zero_le_of_mem_cumPolytope {k : ℝ} {w M θ x : Fin N → ℝ} (hk : 0 ≤ k)
    (hw : ∀ i, 0 < w i) (hx : x ∈ cumPolytope k w M θ) (i : Fin N) : ext θ 0 ≤ x i := by
  sorry

/-- Upper bound for the members of the polytope.

Proof sketch. By `sum_mul_virtualValue_eq_sum` (with `∑ M = ∑ w = 1`) the total condition reads
`∑ j, c j * x j = T` with `c j = (1 - k) * w j + k * M j > 0`, `∑ j, c j = 1` and
`T = ∑ j, w j * θ j`.  Hence `∑ j, c j * (x j - ext θ 0) = T - ext θ 0`, every term is
nonnegative (`ext_zero_le_of_mem_cumPolytope`), and the term `i` gives
`(1 - k) * w i * (x i - ext θ 0) ≤ c i * (x i - ext θ 0) ≤ T - ext θ 0`
(`Finset.single_le_sum`); divide by `(1 - k) * w i > 0` (`le_div_iff₀`). -/
theorem le_of_mem_cumPolytope {k : ℝ} {w M θ x : Fin N → ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hM : M ∈ anchors N) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1)
    (hx : x ∈ cumPolytope k w M θ) (i : Fin N) :
    x i ≤ ext θ 0 + (∑ j, w j * θ j - ext θ 0) / ((1 - k) * w i) := by
  sorry

/-- The polytope is compact.

Proof sketch. It is closed (`isClosed_cumPolytope`) and contained in the box
`Set.Icc (fun _ => ext θ 0) (fun i => ext θ 0 + (∑ j, w j * θ j - ext θ 0) / ((1 - k) * w i))`
by `ext_zero_le_of_mem_cumPolytope` and `le_of_mem_cumPolytope` (`Pi.le_def`); the box is
compact (`isCompact_Icc`), so `IsCompact.of_isClosed_subset` applies. -/
theorem isCompact_cumPolytope {k : ℝ} {w M : Fin N → ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hM : M ∈ anchors N) (hw : ∀ i, 0 < w i) (hw1 : ∑ i, w i = 1) (θ : Fin N → ℝ) :
    IsCompact (cumPolytope k w M θ) := by
  sorry

/-- A nondecreasing vector belongs to the polytope of the ironing of its own virtual values.

Proof sketch. The three conditions are `hv`, `cum_iron_le` (after `unfold cum`) and
`(sum_iron w hw _).symm`. -/
theorem mem_cumPolytope_iron (k : ℝ) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (M : Fin N → ℝ)
    {v : Fin N → ℝ} (hv : Monotone v) :
    v ∈ cumPolytope k w M (iron w (virtualValue k v w M)) :=
  ⟨hv, fun i => cum_iron_le w hw _ i, (sum_iron w hw _).symm⟩

/-! ### Sanity checks -/

/-- Membership unfolds to the three conditions. -/
example (k : ℝ) (w M θ x : Fin N → ℝ) :
    x ∈ cumPolytope k w M θ ↔ Monotone x ∧
      (∀ i, ∑ j ∈ Finset.univ.filter (· ≤ i), w j * θ j ≤
        ∑ j ∈ Finset.univ.filter (· ≤ i), w j * virtualValue k x w M j) ∧
      ∑ i, w i * virtualValue k x w M i = ∑ i, w i * θ i :=
  Iff.rfl

/-- A constant vector belongs to its own polytope: its virtual values are that constant. -/
example (k c : ℝ) (w M : Fin N → ℝ) : (fun _ => c) ∈ cumPolytope k w M (fun _ => c) := by
  refine ⟨monotone_const, fun i => ?_, ?_⟩ <;> rw [virtualValue_const]

/-- If the virtual values of a nondecreasing vector are nondecreasing, the vector belongs to the
polytope of its own virtual values. -/
example (k : ℝ) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) (M : Fin N → ℝ) {v : Fin N → ℝ}
    (hv : Monotone v) (hα : Monotone (virtualValue k v w M)) :
    v ∈ cumPolytope k w M (virtualValue k v w M) := by
  have h := mem_cumPolytope_iron k hw M hv
  rwa [iron_of_monotone w _ hw hα] at h

end FinPartnership

end Auctions
