/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Vertex.Extreme
import Auctions.Partnership.Finite.Vertex.Tight

/-!
# The inequality for an arbitrary dual point of a finite instance

A finite instance at equal shares, a multiplier `k ∈ (0, 1)`, anchor weights `M₀`, `M₁`, and a
constant `c ∈ [0, 1]` with `c * Dxy x y k ≤ psi (x ^ k) (y ^ k)` on the unit square.  Let
`ᾱ = iron p (virtualValue k a p M₀)` and `β̄ = iron q (virtualValue k b q M₁)` be the ironed
virtual values.  Then (`FinPartnership.Instance.ironed_bound`)

  `c * (1 - k) * ∑ i, ∑ j, p i * q j * |a i - b j| ≤ ∑ i, ∑ j, p i * q j * |ᾱ i - β̄ j|`.

No monotonicity of the virtual values is assumed; for nondecreasing virtual values the
statement is `Instance.regular_bound`.

The proof.  The vector `a` belongs to the compact convex set `cumPolytope k p M₀ ᾱ`
(`mem_cumPolytope_iron`, `isCompact_cumPolytope`, `convex_cumPolytope`), and `b` to
`cumPolytope k q M₁ β̄`.  An extreme point of such a set is tight at its run ends
(`cum_eq_of_mem_extremePoints`), and for two vectors that are tight at their run ends the
inequality holds (`Instance.tight_bound`, by `Instance.regular_bound` for the instance merged
along the runs).  The left side is a convex continuous function of each of the two vectors, and
a compact convex set is the closed convex hull of its extreme points
(`closure_convexHull_extremePoints`), so the inequality passes from the extreme points to all
points of the two sets (`Instance.bound_of_mem_cumPolytope`), first in one vector and then in
the other.

The files of the folder `Vertex`: `Merge`, `MergeVirtual` (merging along a nondecreasing
surjection), `Runs` (run decomposition), `Polytope` (the set `cumPolytope`), `RunEnds` (the
inequalities at the run ends imply the others), `Extreme` (extreme points), `Tight` (the
inequality for tight vectors).
-/

open Set

namespace Auctions

namespace FinPartnership

variable {N n m : ℕ}

/-- A convex continuous function that is at most `C` at the extreme points of a compact convex
set of `Fin N → ℝ` is at most `C` on the set.

Proof sketch. The set `{x | f x ≤ C}` is convex (`ConvexOn.convex_le`) and closed
(`isClosed_le`), and contains the extreme points; so it contains the closure of their convex
hull (`convexHull_min`, `closure_minimal`), which is the set
(`closure_convexHull_extremePoints`). -/
theorem le_of_forall_mem_extremePoints {P : Set (Fin N → ℝ)} (hP : IsCompact P)
    (hconv : Convex ℝ P) {f : (Fin N → ℝ) → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) {C : ℝ} (h : ∀ x ∈ P.extremePoints ℝ, f x ≤ C) {x : Fin N → ℝ}
    (hx : x ∈ P) : f x ≤ C := by
  have hsub : closure (convexHull ℝ (P.extremePoints ℝ)) ⊆ {x | f x ≤ C} :=
    closure_minimal (convexHull_min h (by simpa using hf.convex_le C))
      (isClosed_le hcont continuous_const)
  rw [closure_convexHull_extremePoints hP hconv] at hsub
  exact hsub hx

/-- The weighted expected distance is convex in the first vector.

Proof sketch. `refine ⟨convex_univ, fun x _ x' _ a b ha hb hab => ?_⟩`; after
`Finset.mul_sum`/`Finset.sum_add_distrib` it suffices to compare terms
(`Finset.sum_le_sum` twice): `a * x i + b * x' i - y j = a * (x i - y j) + b * (x' i - y j)`
(uses `a + b = 1`), then `abs_add_le`, `abs_mul`, `abs_of_nonneg`, and multiply by
`t * A i j ≥ 0`. -/
theorem convexOn_expDist_left {t : ℝ} (ht : 0 ≤ t) {A : Fin n → Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (y : Fin m → ℝ) :
    ConvexOn ℝ Set.univ fun x : Fin n → ℝ => t * ∑ i, ∑ j, A i j * |x i - y j| := by
  refine ⟨convex_univ, fun x _ x' _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hsplit : a * x i + b * x' i - y j = a * (x i - y j) + b * (x' i - y j) := by
    linear_combination (y j) * hab
  have habs : |a * x i + b * x' i - y j| ≤ a * |x i - y j| + b * |x' i - y j| := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have htA : 0 ≤ t * A i j := mul_nonneg ht (hA i j)
  have := mul_le_mul_of_nonneg_left habs htA
  nlinarith [this]

/-- The weighted expected distance is convex in the second vector.

Proof sketch. As `convexOn_expDist_left`, with
`x i - (a * y j + b * y' j) = a * (x i - y j) + b * (x i - y' j)`. -/
theorem convexOn_expDist_right {t : ℝ} (ht : 0 ≤ t) {A : Fin n → Fin m → ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (x : Fin n → ℝ) :
    ConvexOn ℝ Set.univ fun y : Fin m → ℝ => t * ∑ i, ∑ j, A i j * |x i - y j| := by
  refine ⟨convex_univ, fun y _ y' _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hsplit : x i - (a * y j + b * y' j) = a * (x i - y j) + b * (x i - y' j) := by
    linear_combination (-(x i)) * hab
  have habs : |x i - (a * y j + b * y' j)| ≤ a * |x i - y j| + b * |x i - y' j| := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have htA : 0 ≤ t * A i j := mul_nonneg ht (hA i j)
  have := mul_le_mul_of_nonneg_left habs htA
  nlinarith [this]

/-- The weighted expected distance is continuous in the first vector. -/
theorem continuous_expDist_left (t : ℝ) (A : Fin n → Fin m → ℝ) (y : Fin m → ℝ) :
    Continuous fun x : Fin n → ℝ => t * ∑ i, ∑ j, A i j * |x i - y j| := by
  fun_prop

/-- The weighted expected distance is continuous in the second vector. -/
theorem continuous_expDist_right (t : ℝ) (A : Fin n → Fin m → ℝ) (x : Fin n → ℝ) :
    Continuous fun y : Fin m → ℝ => t * ∑ i, ∑ j, A i j * |x i - y j| := by
  fun_prop

namespace Instance

variable (I : Instance n m)

/-- The inequality on the two polytopes.  Let `θ₀`, `θ₁` be nondecreasing, `x` a point of
`cumPolytope k p M₀ θ₀` and `y` a point of `cumPolytope k q M₁ θ₁`.  Then `c * (1 - k)` times
the expected distance of `x` and `y` is at most the expected distance of `θ₀` and `θ₁`. -/
theorem bound_of_mem_cumPolytope {c k : ℝ} {M₀ : Fin n → ℝ} {M₁ : Fin m → ℝ}
    (hk : k ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hsc : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      c * Extremal.Dxy x y k ≤ Extremal.psi (x ^ k) (y ^ k))
    (hM₀ : M₀ ∈ anchors n) (hM₁ : M₁ ∈ anchors m) {θ₀ : Fin n → ℝ} {θ₁ : Fin m → ℝ}
    (hθ₀ : Monotone θ₀) (hθ₁ : Monotone θ₁) {x : Fin n → ℝ} {y : Fin m → ℝ}
    (hx : x ∈ cumPolytope k I.p M₀ θ₀) (hy : y ∈ cumPolytope k I.q M₁ θ₁) :
    c * (1 - k) * ∑ i, ∑ j, I.p i * I.q j * |x i - y j| ≤
      ∑ i, ∑ j, I.p i * I.q j * |θ₀ i - θ₁ j| := by
  have hck : 0 ≤ c * (1 - k) := mul_nonneg hc.1 (sub_nonneg.2 hk.2.le)
  have hA : ∀ i j, 0 ≤ I.p i * I.q j := fun i j => mul_nonneg (I.p_pos i).le (I.q_pos j).le
  -- the inequality at two extreme points
  have key : ∀ x' ∈ (cumPolytope k I.p M₀ θ₀).extremePoints ℝ,
      ∀ y' ∈ (cumPolytope k I.q M₁ θ₁).extremePoints ℝ,
        c * (1 - k) * ∑ i, ∑ j, I.p i * I.q j * |x' i - y' j| ≤
          ∑ i, ∑ j, I.p i * I.q j * |θ₀ i - θ₁ j| :=
    fun x' hx' y' hy' => I.tight_bound hk hc hsc hM₀ hM₁ hθ₀ hθ₁
      (extremePoints_subset hx').1 (extremePoints_subset hy').1
      (fun _ hi => cum_eq_of_mem_extremePoints hk.1.le I.p_pos hθ₀ hx' hi)
      (fun _ hi => cum_eq_of_mem_extremePoints hk.1.le I.q_pos hθ₁ hy' hi)
  -- from the extreme points to `x`, for an extreme `y'`
  have step : ∀ y' ∈ (cumPolytope k I.q M₁ θ₁).extremePoints ℝ,
      c * (1 - k) * ∑ i, ∑ j, I.p i * I.q j * |x i - y' j| ≤
        ∑ i, ∑ j, I.p i * I.q j * |θ₀ i - θ₁ j| :=
    fun y' hy' => le_of_forall_mem_extremePoints
      (isCompact_cumPolytope hk hM₀ I.p_pos I.sum_p θ₀) (convex_cumPolytope k I.p M₀ θ₀)
      (convexOn_expDist_left hck hA y') (continuous_expDist_left _ _ y')
      (fun x' hx' => key x' hx' y' hy') hx
  -- from the extreme points to `y`
  exact le_of_forall_mem_extremePoints
    (isCompact_cumPolytope hk hM₁ I.q_pos I.sum_q θ₁) (convex_cumPolytope k I.q M₁ θ₁)
    (convexOn_expDist_right hck hA x) (continuous_expDist_right _ _ x) step hy

/-- **Headline** (all dual points).  Let `k ∈ (0, 1)`, let `c ∈ [0, 1]` satisfy the scalar
inequality `c * Dxy x y k ≤ psi (x ^ k) (y ^ k)` on the unit square, and let `M₀`, `M₁` be
anchor weights.  Then `c * (1 - k)` times the expected distance of the values of the two
partners is at most the expected distance of their ironed virtual values
`iron p (virtualValue k a p M₀)` and `iron q (virtualValue k b q M₁)`. -/
theorem ironed_bound {c k : ℝ} {M₀ : Fin n → ℝ} {M₁ : Fin m → ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      c * Extremal.Dxy x y k ≤ Extremal.psi (x ^ k) (y ^ k))
    (hM₀ : M₀ ∈ anchors n) (hM₁ : M₁ ∈ anchors m) :
    c * (1 - k) * ∑ i, ∑ j, I.p i * I.q j * |I.a i - I.b j| ≤
      ∑ i, ∑ j, I.p i * I.q j *
        |iron I.p (virtualValue k I.a I.p M₀) i - iron I.q (virtualValue k I.b I.q M₁) j| :=
  I.bound_of_mem_cumPolytope hk hc hs hM₀ hM₁ (iron_monotone I.p I.p_pos _)
    (iron_monotone I.q I.q_pos _) (mem_cumPolytope_iron k I.p_pos M₀ I.strictMono_a.monotone)
    (mem_cumPolytope_iron k I.q_pos M₁ I.strictMono_b.monotone)

/-! ### Sanity checks -/

/-- For nondecreasing virtual values the right side of `ironed_bound` is the right side of
`regular_bound`: ironing does not change them. -/
example (k : ℝ) (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ)
    (hα : Monotone (virtualValue k I.a I.p M₀)) (hβ : Monotone (virtualValue k I.b I.q M₁)) :
    ∑ i, ∑ j, I.p i * I.q j *
        |iron I.p (virtualValue k I.a I.p M₀) i - iron I.q (virtualValue k I.b I.q M₁) j| =
      ∑ i, ∑ j, I.p i * I.q j * |virtualValue k I.a I.p M₀ i - virtualValue k I.b I.q M₁ j| := by
  rw [iron_of_monotone I.p _ I.p_pos hα, iron_of_monotone I.q _ I.q_pos hβ]

/-- The left side of `ironed_bound` is `2 * c * (1 - k)` times the first best `I.fb`. -/
example (c k : ℝ) :
    c * (1 - k) * ∑ i, ∑ j, I.p i * I.q j * |I.a i - I.b j| = 2 * c * (1 - k) * I.fb := by
  have h : I.fb = (∑ i, ∑ j, I.p i * I.q j * |I.a i - I.b j|) / 2 := by
    simp only [fb, Finset.sum_div]
  rw [h]
  ring

end Instance

end FinPartnership

end Auctions
