/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Derivatives

/-!
# Reduction of the scalar problem to its diagonal along antidiagonals

For `0 < k < 1` and atom masses `A`, `B ∈ (0, 1)` put `F c A B = psi A B - c * DAB A B k`.  The
function `F c` is symmetric in `(A, B)`.  Along the segment from `(B, A)` to `(A, B)`,

`antiSeg c k A B t = F c (t * A + (1 - t) * B) ((1 - t) * A + t * B)`,

the sum of the two arguments is constant, and on the overlap region the second derivative in
`t` is `(A - B) ^ 2 * (c * (1 - k) * antiS a b k - 4)` at the point `(a, b)` of the segment,
where, with `x = a ^ (1 / k)`, `y = b ^ (1 / k)`,

`antiS a b k = 4 * Hint x y k + x / (k * a ^ 2) * (2 * b * (1 - x) ^ (-k) - 1)
  + y / (k * b ^ 2) * (2 * a * (1 - y) ^ (-k) - 1)`.

So if the segment lies in the overlap region `a ^ (1 / k) + b ^ (1 / k) < 1` and
`4 ≤ c * (1 - k) * antiS` on the segment, then `antiSeg c k A B` is convex on `[0, 1]`
and takes equal values at `0` and `1`; hence its value at `1 / 2`, the value of `F c` at the
diagonal point `((A + B) / 2, (A + B) / 2)`, is at most its value at `1`, which is `F c A B`.
This is `psi_sub_mul_DAB_antidiag`; both conditions on the segment are hypotheses of it.

The first and second derivative of `antiSeg c k A B` are `hasDerivAt_antiSeg` (on the overlap
region) and `hasDerivAt_antiSegDeriv`; convexity is `convexOn_antiSeg`.

The file also records the first and second derivative of the diagonal function
`z ↦ psi z z - c * DAB z z k` (`hasDerivAt_psi_sub_mul_DAB_diag`,
`hasDerivAt_psi_sub_mul_DAB_diag_deriv`, `deriv_deriv_psi_sub_mul_DAB_diag`).
-/

open MeasureTheory Set Filter

open scoped Topology

namespace Auctions

namespace Extremal

/-- The antidiagonal curvature of the denominator: with `x = A ^ (1 / k)`, `y = B ^ (1 / k)`,
`(1 - k) * antiS A B k` is `-(∂²/∂A² + ∂²/∂B² - 2 ∂²/∂A∂B) DAB A B k` on the overlap region. -/
noncomputable def antiS (A B k : ℝ) : ℝ :=
  let x := A ^ (1 / k); let y := B ^ (1 / k)
  4 * Hint x y k + x / (k * A ^ 2) * (2 * B * (1 - x) ^ (-k) - 1)
    + y / (k * B ^ 2) * (2 * A * (1 - y) ^ (-k) - 1)

/-- `antiS` is symmetric in the two atom masses.

Proof sketch.  Unfold `antiS`, rewrite `Hint (B ^ (1 / k)) (A ^ (1 / k)) k` with `Hint_comm`,
and `ring`. -/
theorem antiS_comm (A B k : ℝ) : antiS A B k = antiS B A k := by
  simp only [antiS]
  rw [Hint_comm (B ^ (1 / k))]
  ring

/-- The function `psi - c * DAB` along the segment from `(B, A)` (at `t = 0`) to `(A, B)` (at
`t = 1`); the midpoint `t = 1 / 2` is the diagonal point `((A + B) / 2, (A + B) / 2)`. -/
noncomputable def antiSeg (c k A B t : ℝ) : ℝ :=
  psi (t * A + (1 - t) * B) ((1 - t) * A + t * B)
    - c * DAB (t * A + (1 - t) * B) ((1 - t) * A + t * B) k

/-- The derivative of `antiSeg c k A B` on the overlap region (`hasDerivAt_antiSeg`), written
with the first partial derivative `dDAB` of `DAB`. -/
noncomputable def antiSegDeriv (c k A B t : ℝ) : ℝ :=
  2 * (A - B) * (((1 - t) * A + t * B) - (t * A + (1 - t) * B))
    - c * (dDAB (t * A + (1 - t) * B) ((1 - t) * A + t * B) k * (A - B)
      + dDAB ((1 - t) * A + t * B) (t * A + (1 - t) * B) k * (B - A))

/-- A point of the segment between two numbers of `(0, 1)` lies in `(0, 1)`.

Proof sketch.  `t * A + (1 - t) * B` is a convex combination: `(convex_Ioo 0 1) hA hB ht.1
(sub_nonneg.2 ht.2) (by ring)` after `smul_eq_mul`, or directly with `nlinarith` from
`0 ≤ t`, `0 ≤ 1 - t` and the four bounds on `A`, `B` (split `t = 0` or `0 < t`). -/
theorem segment_mem_Ioo {A B t : ℝ} (hA : A ∈ Ioo (0:ℝ) 1) (hB : B ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) : t * A + (1 - t) * B ∈ Ioo (0:ℝ) 1 := by
  have h := (convex_Ioo (0:ℝ) 1) hA hB ht.1 (sub_nonneg.2 ht.2) (by ring : t + (1 - t) = 1)
  simpa only [smul_eq_mul] using h

/-- The values of `antiSeg c k A B` at `t = 1`, `t = 0` and `t = 1 / 2`: the value of
`psi - c * DAB` at `(A, B)`, the same number (by symmetry), and the value at the diagonal point
`((A + B) / 2, (A + B) / 2)`.

Proof sketch.  Unfold `antiSeg`.  At `t = 1`: `simp`.  At `t = 0`: `simp` gives
`psi B A - c * DAB B A k`; rewrite with `DAB_comm` and `psi B A = psi A B` (`unfold psi; ring`).
At `t = 1 / 2`: both arguments equal `(A + B) / 2` (`congr` and `ring`, or rewrite with
`show 1 / 2 * A + (1 - 1 / 2) * B = (A + B) / 2 by ring`). -/
theorem antiSeg_endpoints (c k A B : ℝ) :
    antiSeg c k A B 1 = psi A B - c * DAB A B k ∧
      antiSeg c k A B 0 = psi A B - c * DAB A B k ∧
      antiSeg c k A B (1 / 2)
        = psi ((A + B) / 2) ((A + B) / 2) - c * DAB ((A + B) / 2) ((A + B) / 2) k := by
  refine ⟨by simp [antiSeg], ?_, ?_⟩
  · have hpsi : psi B A = psi A B := by unfold psi; ring
    simp [antiSeg, DAB_comm B A, hpsi]
  · have h : (1 / 2 : ℝ) * A + (1 - 1 / 2) * B = (A + B) / 2 := by ring
    have h' : (1 - 1 / 2 : ℝ) * A + 1 / 2 * B = (A + B) / 2 := by ring
    rw [antiSeg, h, h']

/-- The two coordinates of the segment from `(B, A)` to `(A, B)`: `r ↦ r * A + (1 - r) * B` has
derivative `A - B` and `r ↦ (1 - r) * A + r * B` has derivative `B - A`, and for `t ∈ [0, 1]`
both values at `t` lie in `(0, 1)`.

Proof sketch.  `HasDerivAt.mul_const`, `HasDerivAt.const_sub`, `HasDerivAt.add` from
`hasDerivAt_id'`, then `convert … using 1; ring`.  The two memberships are `segment_mem_Ioo` at
`t` and at `1 - t` (`sub_sub_cancel`). -/
theorem hasDerivAt_segment {A B t : ℝ} (hA : A ∈ Ioo (0:ℝ) 1) (hB : B ∈ Ioo (0:ℝ) 1)
    (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (fun r : ℝ => r * A + (1 - r) * B) (A - B) t ∧
      HasDerivAt (fun r : ℝ => (1 - r) * A + r * B) (B - A) t ∧
      t * A + (1 - t) * B ∈ Ioo (0:ℝ) 1 ∧ (1 - t) * A + t * B ∈ Ioo (0:ℝ) 1 := by
  refine ⟨?_, ?_, segment_mem_Ioo hA hB ht, ?_⟩
  · have h : HasDerivAt (fun r : ℝ => r * A + (1 - r) * B) (1 * A + -1 * B) t :=
      ((hasDerivAt_id' t).mul_const A).add (((hasDerivAt_id' t).const_sub 1).mul_const B)
    convert h using 1
    ring
  · have h : HasDerivAt (fun r : ℝ => (1 - r) * A + r * B) (-1 * A + 1 * B) t :=
      (((hasDerivAt_id' t).const_sub 1).mul_const A).add ((hasDerivAt_id' t).mul_const B)
    convert h using 1
    ring
  · have h := segment_mem_Ioo hA hB (t := 1 - t) ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩
    rwa [sub_sub_cancel] at h

/-- The first derivative of `antiSeg c k A B` at a point `t ∈ [0, 1]` of the segment that lies
in the overlap region.

Proof sketch.  Put `a r = r * A + (1 - r) * B` and `b r = (1 - r) * A + r * B`, with
derivatives `A - B` and `B - A` (`HasDerivAt.add`, `HasDerivAt.mul_const`,
`(hasDerivAt_id t).const_sub 1`; `convert … using 1; ring`).  Both `a t`, `b t ∈ (0, 1)` by
`segment_mem_Ioo` (for `b t` use it with `1 - t`).  `hasDerivAt_DAB_comp hk.1` gives the
derivative `dDAB (a t) (b t) k * (A - B) + dDAB (b t) (a t) k * (B - A)` of the `DAB` term.
`psi (a r) (b r) = 1 - a r - b r + 2 * a r * b r` has derivative
`-(A - B) - (B - A) + 2 * ((A - B) * b t + a t * (B - A))` (`HasDerivAt.mul`), which is
`2 * (A - B) * (b t - a t)`.  Combine with `HasDerivAt.sub`, `HasDerivAt.const_mul`; finish by
`convert … using 1`, `unfold antiSegDeriv`, `ring`. -/
theorem hasDerivAt_antiSeg {c k A B t : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hov : (t * A + (1 - t) * B) ^ (1 / k) + ((1 - t) * A + t * B) ^ (1 / k) < 1) :
    HasDerivAt (antiSeg c k A B) (antiSegDeriv c k A B t) t := by
  obtain ⟨hat, hbt, hsa, hsb⟩ := hasDerivAt_segment hA hB ht
  have hD := hasDerivAt_DAB_comp hk.1 hat hbt hsa hsb hov
  have hpsi : HasDerivAt (fun r : ℝ => psi (r * A + (1 - r) * B) ((1 - r) * A + r * B)) _ t :=
    ((hat.const_sub 1).sub hbt).add ((hat.const_mul 2).mul hbt)
  have h : HasDerivAt (antiSeg c k A B) _ t := hpsi.sub (hD.const_mul c)
  convert h using 1
  unfold antiSegDeriv
  ring

/-- The second derivative of `antiSeg c k A B`: the derivative of `antiSegDeriv c k A B` at
`t ∈ [0, 1]` is `(A - B) ^ 2 * (c * (1 - k) * antiS a b k - 4)` at the point
`(a, b) = (t * A + (1 - t) * B, (1 - t) * A + t * B)` of the segment.

Proof sketch.  With `a`, `b` as in `hasDerivAt_antiSeg`: `hasDerivAt_dDAB_comp hk.1` applied
to `(a, b)` gives the derivative `D₁₁(a, b) * (A - B) + D₁₂(a, b) * (B - A)` of
`r ↦ dDAB (a r) (b r) k`, and applied to `(b, a)` it gives
`D₁₁(b, a) * (B - A) + D₁₂(b, a) * (A - B)` for `r ↦ dDAB (b r) (a r) k`, where
`D₁₁(a, b) = -((1 - k) * x / (k * a ^ 2) * (2 * b * (1 - x) ^ (-k) - 1))` and
`D₁₂(a, b) = 2 * (1 - k) * Hint x y k`.  The term `2 * (A - B) * (b r - a r)` has derivative
`-4 * (A - B) ^ 2`.  Assemble with `HasDerivAt.sub`, `HasDerivAt.const_mul`,
`HasDerivAt.mul_const`, `HasDerivAt.add`; rewrite `Hint y x k = Hint x y k` (`Hint_comm`);
then `convert … using 1`, `unfold antiS`, `ring`. -/
theorem hasDerivAt_antiSegDeriv {c k A B t : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    HasDerivAt (antiSegDeriv c k A B)
      ((A - B) ^ 2
        * (c * (1 - k) * antiS (t * A + (1 - t) * B) ((1 - t) * A + t * B) k - 4)) t := by
  obtain ⟨hat, hbt, hsa, hsb⟩ := hasDerivAt_segment hA hB ht
  have h1 := hasDerivAt_dDAB_comp hk.1 hat hbt hsa hsb
  have h2 := hasDerivAt_dDAB_comp hk.1 hbt hat hsb hsa
  have h3 : HasDerivAt
      (fun r : ℝ => 2 * (A - B) * (((1 - r) * A + r * B) - (r * A + (1 - r) * B))) _ t :=
    (hbt.sub hat).const_mul (2 * (A - B))
  have h4 : HasDerivAt (antiSegDeriv c k A B) _ t :=
    h3.sub (((h1.mul_const (A - B)).add (h2.mul_const (B - A))).const_mul c)
  convert h4 using 1
  simp only [antiS]
  rw [Hint_comm (((1 - t) * A + t * B) ^ (1 / k))]
  ring

/-- If the whole segment lies in the overlap region and `4 ≤ c * (1 - k) * antiS` on it, then
`antiSeg c k A B` is convex on `[0, 1]`.

Proof sketch.  `convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)` with
`f' = antiSegDeriv c k A B` and
`f'' t = (A - B) ^ 2 * (c * (1 - k) * antiS (t * A + (1 - t) * B) ((1 - t) * A + t * B) k - 4)`.
Continuity on `Icc 0 1`: `HasDerivAt.continuousAt` of `hasDerivAt_antiSeg` at every point
(`ContinuousAt.continuousWithinAt`).  `interior (Icc 0 1) = Ioo 0 1` (`interior_Icc`); the two
derivative hypotheses are `hasDerivAt_antiSeg` and `hasDerivAt_antiSegDeriv` with
`HasDerivAt.hasDerivWithinAt` (use `Ioo_subset_Icc_self`).  Nonnegativity: `mul_nonneg
(sq_nonneg _) (sub_nonneg.2 (hS t _))`. -/
theorem convexOn_antiSeg {c k A B : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1)
    (hov : ∀ t ∈ Icc (0:ℝ) 1,
      (t * A + (1 - t) * B) ^ (1 / k) + ((1 - t) * A + t * B) ^ (1 / k) < 1)
    (hS : ∀ t ∈ Icc (0:ℝ) 1,
      4 ≤ c * (1 - k) * antiS (t * A + (1 - t) * B) ((1 - t) * A + t * B) k) :
    ConvexOn ℝ (Icc (0:ℝ) 1) (antiSeg c k A B) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := antiSegDeriv c k A B)
    (f'' := fun t => (A - B) ^ 2
      * (c * (1 - k) * antiS (t * A + (1 - t) * B) ((1 - t) * A + t * B) k - 4)) ?_ ?_ ?_ ?_
  · exact fun t ht =>
      (hasDerivAt_antiSeg hk hA hB ht (hov t ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_antiSeg hk hA hB (Ioo_subset_Icc_self ht)
      (hov t (Ioo_subset_Icc_self ht))).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact (hasDerivAt_antiSegDeriv hk hA hB (Ioo_subset_Icc_self ht)).hasDerivWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hS t (Ioo_subset_Icc_self ht)))

-- The hypothesis `hc` belongs to the statement but is not needed by the proof.
set_option linter.unusedVariables false in
/-- **Headline** (reduction to the diagonal along an antidiagonal).  Let `0 < k < 1`,
`A`, `B ∈ (0, 1)` and `0 ≤ c`.  If every point `(a, b)` of the segment between `(A, B)` and
`(B, A)` lies in the overlap region `a ^ (1 / k) + b ^ (1 / k) < 1` and satisfies
`4 ≤ c * (1 - k) * antiS a b k`, then the value of `psi - c * DAB` at the diagonal point
`((A + B) / 2, (A + B) / 2)` is at most its value at `(A, B)`.

Proof sketch.  `convexOn_antiSeg hk hA hB hov hS` is convex on `[0, 1]`; its defining
inequality at the points `0`, `1` with weights `1 / 2`, `1 / 2` gives
`antiSeg c k A B (1 / 2) ≤ (1 / 2) * antiSeg c k A B 0 + (1 / 2) * antiSeg c k A B 1`
(`ConvexOn.2` with `left_mem_Icc`, `right_mem_Icc`; `smul_eq_mul`, `norm_num` for the point).
Rewrite the three values with `antiSeg_endpoints` and conclude with `linarith`.  The hypothesis
`hc` is not used by this argument. -/
theorem psi_sub_mul_DAB_antidiag {c k A B : ℝ} (hc : 0 ≤ c) (hk : k ∈ Ioo (0:ℝ) 1)
    (hA : A ∈ Ioo (0:ℝ) 1) (hB : B ∈ Ioo (0:ℝ) 1)
    (hov : ∀ t ∈ Icc (0:ℝ) 1,
      (t * A + (1 - t) * B) ^ (1 / k) + ((1 - t) * A + t * B) ^ (1 / k) < 1)
    (hS : ∀ t ∈ Icc (0:ℝ) 1,
      4 ≤ c * (1 - k) * antiS (t * A + (1 - t) * B) ((1 - t) * A + t * B) k) :
    psi ((A + B) / 2) ((A + B) / 2) - c * DAB ((A + B) / 2) ((A + B) / 2) k
      ≤ psi A B - c * DAB A B k := by
  have hconv := convexOn_antiSeg hk hA hB hov hS
  obtain ⟨h1, h0, hhalf⟩ := antiSeg_endpoints c k A B
  have h := hconv.2 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  rw [h0, h1, hhalf] at h
  linarith

/-- The first derivative of the diagonal function `z ↦ psi z z - c * DAB z z k` at a point `a`
with `a ^ (1 / k) < 1 / 2` (the diagonal part of the overlap region): `4 * a - 2 - 2 * c * dDAB
a a k`.

Proof sketch.  `hasDerivAt_DAB_comp hk.1 (hasDerivAt_id' a) (hasDerivAt_id' a) ha ha (by
linarith)` gives the derivative `dDAB a a k * 1 + dDAB a a k * 1` of `z ↦ DAB z z k`.
`psi z z = 1 - z - z + 2 * z * z` has derivative `4 * a - 2` (`unfold psi`, then
`HasDerivAt.sub`, `HasDerivAt.mul`, or `HasDerivAt.congr_of_eventuallyEq` with a polynomial
whose derivative `simp` computes).  Combine with `HasDerivAt.sub` and `HasDerivAt.const_mul`;
`convert … using 1; ring`. -/
theorem hasDerivAt_psi_sub_mul_DAB_diag {c k a : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (hov : a ^ (1 / k) < 1 / 2) :
    HasDerivAt (fun z => psi z z - c * DAB z z k) (4 * a - 2 - 2 * c * dDAB a a k) a := by
  have hid := hasDerivAt_id' a
  have hD := hasDerivAt_DAB_comp hk.1 (a := fun r => r) (b := fun r => r) hid hid ha ha
    (show a ^ (1 / k) + a ^ (1 / k) < 1 by linarith)
  have hpsi : HasDerivAt (fun z : ℝ => psi z z) _ a :=
    ((hid.const_sub 1).sub hid).add ((hid.const_mul 2).mul hid)
  have h : HasDerivAt (fun z => psi z z - c * DAB z z k) _ a := hpsi.sub (hD.const_mul c)
  convert h using 1
  ring

/-- The derivative of the first derivative `z ↦ 4 * z - 2 - 2 * c * dDAB z z k` of the diagonal
function: with `x = a ^ (1 / k)` it is
`4 - 4 * c * (1 - k) * Hint x x k
  + 2 * c * (1 - k) * x / (k * a ^ 2) * (2 * a * (1 - x) ^ (-k) - 1)`.

Proof sketch.  `hasDerivAt_dDAB_comp hk.1 (hasDerivAt_id' a) (hasDerivAt_id' a) ha ha` gives the
derivative
`-((1 - k) * x / (k * a ^ 2) * (2 * a * (1 - x) ^ (-k) - 1)) * 1 + 2 * (1 - k) * Hint x x k * 1`
of `z ↦ dDAB z z k`.  Combine with the derivative `4` of `z ↦ 4 * z - 2`
(`HasDerivAt.const_mul`, `HasDerivAt.sub_const`), `HasDerivAt.sub`, `HasDerivAt.const_mul`;
`convert … using 1; ring`. -/
theorem hasDerivAt_psi_sub_mul_DAB_diag_deriv {c k a : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun z => 4 * z - 2 - 2 * c * dDAB z z k)
      (4 - 4 * c * (1 - k) * Hint (a ^ (1 / k)) (a ^ (1 / k)) k
        + 2 * c * (1 - k) * a ^ (1 / k) / (k * a ^ 2)
          * (2 * a * (1 - a ^ (1 / k)) ^ (-k) - 1)) a := by
  have hid := hasDerivAt_id' a
  have hD := hasDerivAt_dDAB_comp hk.1 (a := fun r => r) (b := fun r => r) hid hid ha ha
  have h : HasDerivAt (fun z : ℝ => 4 * z - 2 - 2 * c * dDAB z z k) _ a :=
    ((hid.const_mul 4).sub_const 2).sub (hD.const_mul (2 * c))
  convert h using 1
  ring

/-- The second derivative of the diagonal function `z ↦ psi z z - c * DAB z z k` at a point `a`
with `a ^ (1 / k) < 1 / 2`: with `x = a ^ (1 / k)` it is
`4 - 4 * c * (1 - k) * Hint x x k
  + 2 * c * (1 - k) * x / (k * a ^ 2) * (2 * a * (1 - x) ^ (-k) - 1)`.

Proof sketch.  The hypotheses of `hasDerivAt_psi_sub_mul_DAB_diag` hold for all `z` near `a`:
`z ∈ Ioo 0 1` by `Ioo_mem_nhds`, and `z ^ (1 / k) < 1 / 2` by continuity of `z ↦ z ^ (1 / k)` at
`a ≠ 0` (`Real.continuousAt_rpow_const`, `ContinuousAt.eventually (gt_mem_nhds hov)` in the
form `(… ).eventually (Iio_mem_nhds hov)`).  So `deriv (fun z => psi z z - c * DAB z z k)`
equals `fun z => 4 * z - 2 - 2 * c * dDAB z z k` near `a` (`HasDerivAt.deriv` under
`Filter.Eventually.mono`), and `Filter.EventuallyEq.deriv_eq` with
`(hasDerivAt_psi_sub_mul_DAB_diag_deriv hk ha).deriv` gives the claim. -/
theorem deriv_deriv_psi_sub_mul_DAB_diag {c k a : ℝ} (hk : k ∈ Ioo (0:ℝ) 1)
    (ha : a ∈ Ioo (0:ℝ) 1) (hov : a ^ (1 / k) < 1 / 2) :
    deriv (deriv fun z => psi z z - c * DAB z z k) a
      = 4 - 4 * c * (1 - k) * Hint (a ^ (1 / k)) (a ^ (1 / k)) k
        + 2 * c * (1 - k) * a ^ (1 / k) / (k * a ^ 2)
          * (2 * a * (1 - a ^ (1 / k)) ^ (-k) - 1) := by
  have hev : deriv (fun z => psi z z - c * DAB z z k)
      =ᶠ[𝓝 a] fun z => 4 * z - 2 - 2 * c * dDAB z z k := by
    have hc : ContinuousAt (fun z : ℝ => z ^ (1 / k)) a :=
      Real.continuousAt_rpow_const a (1 / k) (Or.inl ha.1.ne')
    filter_upwards [Ioo_mem_nhds ha.1 ha.2, hc.eventually (gt_mem_nhds hov)] with z hz hz'
    exact (hasDerivAt_psi_sub_mul_DAB_diag hk hz hz').deriv
  rw [hev.deriv_eq]
  exact (hasDerivAt_psi_sub_mul_DAB_diag_deriv hk ha).deriv

/-- Sanity check: `antiS` unfolds to the stated closed form. -/
example (A B k : ℝ) :
    antiS A B k = 4 * Hint (A ^ (1 / k)) (B ^ (1 / k)) k
      + A ^ (1 / k) / (k * A ^ 2) * (2 * B * (1 - A ^ (1 / k)) ^ (-k) - 1)
      + B ^ (1 / k) / (k * B ^ 2) * (2 * A * (1 - B ^ (1 / k)) ^ (-k) - 1) :=
  rfl

/-- Sanity check: on the diagonal the Hint term of `antiS` is the incomplete beta integral of
`Auctions.Partnership.Extremal.Closed`. -/
example (A k : ℝ) :
    antiS A A k = 4 * betaInt (A ^ (1 / k)) k
      + 2 * (A ^ (1 / k) / (k * A ^ 2) * (2 * A * (1 - A ^ (1 / k)) ^ (-k) - 1)) := by
  simp only [antiS, Hint_self]
  ring

/-- Sanity check: the numerator along the segment is the diagonal value minus a square,
`psi a b = psi m m - (A - B) ^ 2 * (2 * t - 1) ^ 2 / 2` with `m = (A + B) / 2`. -/
example (A B t : ℝ) :
    psi (t * A + (1 - t) * B) ((1 - t) * A + t * B)
      = psi ((A + B) / 2) ((A + B) / 2) - (A - B) ^ 2 * (2 * t - 1) ^ 2 / 2 := by
  unfold psi
  ring

/-- Sanity check: `antiSegDeriv` vanishes at the midpoint when the two `dDAB` terms agree,
which is the case there because both arguments are equal. -/
example (c k A B : ℝ) : antiSegDeriv c k A B (1 / 2) = 0 := by
  unfold antiSegDeriv
  have h : (1 - 1 / 2 : ℝ) * A + 1 / 2 * B = 1 / 2 * A + (1 - 1 / 2) * B := by ring
  rw [h]
  ring

end Extremal

end Auctions
