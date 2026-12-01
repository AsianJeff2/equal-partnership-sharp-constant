/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Potential

/-!
# A block of a power law

For `0 < x ≤ y ≤ 1` the law of `V_x` (`Extremal.powerMeasure x k`), conditioned on `V_x ≥ y`, is
the law of `V_y`, and `P(V_x ≥ y) = (x / y) ^ k`.  The part of the law on the block `[x, y)` has
mass `blockMass x y k = 1 - (x / y) ^ k` and first moment
`blockMoment x y k = k / (1 - k) * (x ^ k * y ^ (1 - k) - x)`.  Hence, by the triangle inequality
on the block,

    |blockMoment x y k - τ * blockMass x y k| + (x / y) ^ k * E|V_y - τ| ≤ E|V_x - τ|

(`Extremal.abs_blockMoment_sub_add_le_potential`).  The proof given here does not use measures:
it uses the closed form of the potential in the four positions of `τ` relative to `x ≤ y ≤ 1`
and the weighted inequality between the geometric and the arithmetic mean.
-/

open Set

namespace Auctions

namespace Extremal

variable {x y k τ : ℝ}

/-- The mass `1 - (x / y) ^ k` of the law of `V_x` on the block `[x, y)`. -/
noncomputable def blockMass (x y k : ℝ) : ℝ :=
  1 - (x / y) ^ k

/-- The first moment `k / (1 - k) * (x ^ k * y ^ (1 - k) - x)` of the law of `V_x` on the block
`[x, y)`. -/
noncomputable def blockMoment (x y k : ℝ) : ℝ :=
  k / (1 - k) * (x ^ k * y ^ (1 - k) - x)

/-- The weighted inequality between the geometric and the arithmetic mean, in the form used
below. -/
theorem rpow_mul_rpow_le (hk : k ∈ Ioo (0 : ℝ) 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ k * v ^ (1 - k) ≤ k * u + (1 - k) * v :=
  Real.geom_mean_le_arith_mean2_weighted hk.1.le (by linarith [hk.2]) hu hv (by ring)

/-- The mass of a block is nonnegative.

Proof sketch.  `0 ≤ x / y ≤ 1` (`div_nonneg`, `div_le_one`), so `(x / y) ^ k ≤ 1` by
`Real.rpow_le_one`. -/
theorem blockMass_nonneg (hx : 0 < x) (hxy : x ≤ y) (hk : 0 ≤ k) : 0 ≤ blockMass x y k := by
  have hy : 0 < y := hx.trans_le hxy
  have h : (x / y) ^ k ≤ 1 :=
    Real.rpow_le_one (div_nonneg hx.le hy.le) ((div_le_one hy).2 hxy) hk
  unfold blockMass
  linarith

/-- The mean of a block is at least its left end: `x * blockMass ≤ blockMoment`.

Proof sketch.  With `(x / y) ^ k = x ^ k / y ^ k` (`Real.div_rpow`) and
`y ^ (1 - k) = y / y ^ k` (`Real.rpow_sub`, `Real.rpow_one`), `(1 - k)` times the difference is
`x ^ k / y ^ k * (k * y + (1 - k) * x - x ^ (1 - k) * y ^ k)`, using
`x ^ k * x ^ (1 - k) = x` (`Real.rpow_add`).  The bracket is nonnegative by `rpow_mul_rpow_le`
applied to `u = y`, `v = x` (after `mul_comm`).  Divide by `1 - k > 0`. -/
theorem mul_blockMass_le_blockMoment (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxy : x ≤ y) :
    x * blockMass x y k ≤ blockMoment x y k := by
  sorry

/-- The mean of a block is at most its right end: `blockMoment ≤ y * blockMass`.

Proof sketch.  `(1 - k) * (y * blockMass - blockMoment) = (1 - k) * y + k * x - x ^ k * y ^ (1 - k)`
after `(x / y) ^ k * y = x ^ k * y ^ (1 - k)` (`Real.div_rpow`, `Real.rpow_sub`,
`Real.rpow_one`); this is nonnegative by `rpow_mul_rpow_le` with `u = x`, `v = y`. -/
theorem blockMoment_le_mul_blockMass (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxy : x ≤ y) :
    blockMoment x y k ≤ y * blockMass x y k := by
  sorry

/-- Below the block, `τ ≤ x`: the difference of the potentials is affine in `τ`.

Proof sketch.  `potential_of_le` for `x` and for `y` (`τ ≤ x ≤ y`), `buyerMean`, then the
identities `(x / y) ^ k * y ^ k = x ^ k` and `(x / y) ^ k * y = x ^ k * y ^ (1 - k)`
(`Real.div_rpow`, `Real.rpow_sub`, `Real.rpow_one`); `field_simp` and `ring` with
`1 - k ≠ 0`, `y ^ k ≠ 0`. -/
theorem potential_sub_of_le (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1)
    (hτ : τ ≤ x) :
    potential x k τ - (x / y) ^ k * potential y k τ =
      blockMoment x y k - τ * blockMass x y k := by
  sorry

/-- Above the block and inside the support, `y ≤ τ ≤ 1`: the difference of the potentials is
affine in `τ`, with the opposite sign.

Proof sketch.  `potential_of_mem_Icc` for `x` (as `x ≤ y ≤ τ`) and for `y`; the terms
`x ^ k * τ ^ (1 - k)` cancel because `(x / y) ^ k * (y ^ k * τ ^ (1 - k)) = x ^ k * τ ^ (1 - k)`;
the rest is the algebra of `potential_sub_of_le`. -/
theorem potential_sub_of_mem_Icc (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxy : x ≤ y)
    (hyτ : y ≤ τ) (hτ1 : τ ≤ 1) :
    potential x k τ - (x / y) ^ k * potential y k τ =
      τ * blockMass x y k - blockMoment x y k := by
  sorry

/-- Above the support, `1 ≤ τ`: the same formula as in `potential_sub_of_mem_Icc`.

Proof sketch.  `potential_of_one_le` for `x` and for `y`, then the algebra of
`potential_sub_of_le`. -/
theorem potential_sub_of_one_le (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 1) (hτ : 1 ≤ τ) :
    potential x k τ - (x / y) ^ k * potential y k τ =
      τ * blockMass x y k - blockMoment x y k := by
  sorry

/-- Inside the block, `x ≤ τ ≤ y`: the first half of the triangle inequality.

Proof sketch.  `potential_of_mem_Icc` for `x` and `potential_of_le` for `y`.  The difference of
the two sides is `2 / (1 - k) * ((1 - k) * τ + k * x - x ^ k * τ ^ (1 - k))`, nonnegative by
`rpow_mul_rpow_le` with `u = x`, `v = τ`. -/
theorem blockMoment_sub_le_potential_sub (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxτ : x ≤ τ)
    (hτy : τ ≤ y) (hy : y ≤ 1) :
    blockMoment x y k - τ * blockMass x y k ≤
      potential x k τ - (x / y) ^ k * potential y k τ := by
  sorry

/-- Inside the block, `x ≤ τ ≤ y`: the second half of the triangle inequality.

Proof sketch.  `potential_of_mem_Icc` for `x` and `potential_of_le` for `y`.  The difference of
the two sides is `2 / (1 - k) * (x ^ k / y ^ k) * (k * y + (1 - k) * τ - y ^ k * τ ^ (1 - k))`,
nonnegative by `rpow_mul_rpow_le` with `u = y`, `v = τ`. -/
theorem sub_blockMoment_le_potential_sub (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxτ : x ≤ τ)
    (hτy : τ ≤ y) (hy : y ≤ 1) :
    τ * blockMass x y k - blockMoment x y k ≤
      potential x k τ - (x / y) ^ k * potential y k τ := by
  sorry

/-- The block inequality: for `0 < x ≤ y ≤ 1` and every `τ`,
`|blockMoment - τ * blockMass| + (x / y) ^ k * E|V_y - τ| ≤ E|V_x - τ|`.

Proof sketch.  `abs_le` reduces the claim to the two inequalities
`±(blockMoment - τ * blockMass) ≤ potential x k τ - (x / y) ^ k * potential y k τ`.  Cases:
`τ ≤ x` (`potential_sub_of_le`; the other sign from `mul_blockMass_le_blockMoment` and
`blockMass_nonneg`), `x ≤ τ ≤ y` (`blockMoment_sub_le_potential_sub`,
`sub_blockMoment_le_potential_sub`), `y ≤ τ ≤ 1` (`potential_sub_of_mem_Icc`; the other sign
from `blockMoment_le_mul_blockMass`), `1 ≤ τ` (`potential_sub_of_one_le`, likewise). -/
theorem abs_blockMoment_sub_add_le_potential (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ 1) (τ : ℝ) :
    |blockMoment x y k - τ * blockMass x y k| + (x / y) ^ k * potential y k τ ≤
      potential x k τ := by
  sorry

/-! ### Sanity checks -/

/-- A block of length zero has mass zero and moment zero. -/
example (hy : 0 < y) : blockMass y y k = 0 ∧ blockMoment y y k = 0 := by
  constructor
  · simp [blockMass, div_self hy.ne']
  · have h : y ^ k * y ^ (1 - k) = y := by
      rw [← Real.rpow_add hy]
      simp
    simp [blockMoment, h]

/-- The block `[x, 1)` carries everything except the atom at `1`: its mass is `1 - x ^ k` and
its moment is the mean of `V_x` minus the mass `x ^ k` of the atom. -/
example : blockMass x 1 k = 1 - x ^ k ∧ blockMoment x 1 k = k / (1 - k) * (x ^ k - x) := by
  simp [blockMass, blockMoment]

end Extremal

end Auctions
