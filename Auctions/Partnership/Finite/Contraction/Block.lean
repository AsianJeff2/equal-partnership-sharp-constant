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
mass `powerBlockMass x y k = 1 - (x / y) ^ k` and first moment
`powerBlockMoment x y k = k / (1 - k) * (x ^ k * y ^ (1 - k) - x)`.  Hence, by the triangle
inequality on the block,

    |powerBlockMoment x y k - τ * powerBlockMass x y k| + (x / y) ^ k * E|V_y - τ| ≤ E|V_x - τ|

(`Extremal.abs_powerBlockMoment_sub_add_le_potential`).  The proof given here does not use
measures: it uses the closed form of the potential in the four positions of `τ` relative to
`x ≤ y ≤ 1` and the weighted inequality between the geometric and the arithmetic mean.
-/

open Set

namespace Auctions

namespace Extremal

variable {x y k τ : ℝ}

/-- The mass `1 - (x / y) ^ k` of the law of `V_x` on the block `[x, y)`. -/
noncomputable def powerBlockMass (x y k : ℝ) : ℝ :=
  1 - (x / y) ^ k

/-- The first moment `k / (1 - k) * (x ^ k * y ^ (1 - k) - x)` of the law of `V_x` on the block
`[x, y)`. -/
noncomputable def powerBlockMoment (x y k : ℝ) : ℝ :=
  k / (1 - k) * (x ^ k * y ^ (1 - k) - x)

/-- The weighted inequality between the geometric and the arithmetic mean, in the form used
below. -/
theorem block_rpow_mul_rpow_le (hk : k ∈ Ioo (0 : ℝ) 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u ^ k * v ^ (1 - k) ≤ k * u + (1 - k) * v :=
  Real.geom_mean_le_arith_mean2_weighted hk.1.le (by linarith [hk.2]) hu hv (by ring)

/-- The mass of a block is nonnegative.

Proof sketch.  `0 ≤ x / y ≤ 1` (`div_nonneg`, `div_le_one`), so `(x / y) ^ k ≤ 1` by
`Real.rpow_le_one`. -/
theorem powerBlockMass_nonneg (hx : 0 < x) (hxy : x ≤ y) (hk : 0 ≤ k) :
    0 ≤ powerBlockMass x y k := by
  have hy : 0 < y := hx.trans_le hxy
  have h : (x / y) ^ k ≤ 1 :=
    Real.rpow_le_one (div_nonneg hx.le hy.le) ((div_le_one hy).2 hxy) hk
  unfold powerBlockMass
  linarith

/-- The mean of a block is at least its left end: `x * powerBlockMass ≤ powerBlockMoment`.

Proof sketch.  With `(x / y) ^ k = x ^ k / y ^ k` (`Real.div_rpow`) and
`y ^ (1 - k) = y / y ^ k` (`Real.rpow_sub`, `Real.rpow_one`), `(1 - k)` times the difference is
`x ^ k / y ^ k * (k * y + (1 - k) * x - x ^ (1 - k) * y ^ k)`, using
`x ^ k * x ^ (1 - k) = x` (`Real.rpow_add`).  The bracket is nonnegative by
`block_rpow_mul_rpow_le` applied to `u = y`, `v = x` (after `mul_comm`).  Divide by
`1 - k > 0`. -/
theorem mul_powerBlockMass_le_powerBlockMoment (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x)
    (hxy : x ≤ y) :
    x * powerBlockMass x y k ≤ powerBlockMoment x y k := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hk1 : 0 < 1 - k := by linarith [hk.2]
  have ha : 0 < x ^ k := Real.rpow_pos_of_pos hx k
  have hb : 0 < y ^ k := Real.rpow_pos_of_pos hy0 k
  have hyd : y ^ k * y ^ (1 - k) = y := by rw [← Real.rpow_add hy0]; simp
  have hxc : x ^ k * x ^ (1 - k) = x := by rw [← Real.rpow_add hx]; simp
  have hgm := block_rpow_mul_rpow_le hk hy0.le hx.le
  unfold powerBlockMass powerBlockMoment
  rw [Real.div_rpow hx.le hy0.le]
  generalize x ^ k = a at *
  generalize y ^ k = b at *
  generalize x ^ (1 - k) = c at *
  generalize y ^ (1 - k) = d at *
  subst hxc hyd
  rw [← sub_nonneg]
  have h : 0 ≤ a / ((1 - k) * b) * (k * (b * d) + (1 - k) * (a * c) - b * c) :=
    mul_nonneg (div_nonneg ha.le (mul_pos hk1 hb).le) (by linarith)
  convert h using 1
  field_simp
  ring

/-- The mean of a block is at most its right end: `powerBlockMoment ≤ y * powerBlockMass`.

Proof sketch.  `(1 - k) * (y * powerBlockMass - powerBlockMoment)` is
`(1 - k) * y + k * x - x ^ k * y ^ (1 - k)` after `(x / y) ^ k * y = x ^ k * y ^ (1 - k)`
(`Real.div_rpow`, `Real.rpow_sub`, `Real.rpow_one`); this is nonnegative by
`block_rpow_mul_rpow_le` with `u = x`, `v = y`. -/
theorem powerBlockMoment_le_mul_powerBlockMass (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x)
    (hxy : x ≤ y) :
    powerBlockMoment x y k ≤ y * powerBlockMass x y k := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hk1 : 0 < 1 - k := by linarith [hk.2]
  have ha : 0 < x ^ k := Real.rpow_pos_of_pos hx k
  have hb : 0 < y ^ k := Real.rpow_pos_of_pos hy0 k
  have hyd : y ^ k * y ^ (1 - k) = y := by rw [← Real.rpow_add hy0]; simp
  have hgm := block_rpow_mul_rpow_le hk hx.le hy0.le
  unfold powerBlockMass powerBlockMoment
  rw [Real.div_rpow hx.le hy0.le]
  generalize x ^ k = a at *
  generalize y ^ k = b at *
  generalize y ^ (1 - k) = d at *
  subst hyd
  rw [← sub_nonneg]
  have h : 0 ≤ 1 / (1 - k) * ((1 - k) * (b * d) + k * x - a * d) :=
    mul_nonneg (div_nonneg zero_le_one hk1.le) (by linarith)
  convert h using 1
  field_simp
  ring

/-- Below the block, `τ ≤ x`: the difference of the potentials is affine in `τ`.

Proof sketch.  `potential_of_le` for `x` and for `y` (`τ ≤ x ≤ y`), `buyerMean`, then the
identities `(x / y) ^ k * y ^ k = x ^ k` and `(x / y) ^ k * y = x ^ k * y ^ (1 - k)`
(`Real.div_rpow`, `Real.rpow_sub`, `Real.rpow_one`); `field_simp` and `ring` with
`1 - k ≠ 0`, `y ^ k ≠ 0`. -/
theorem potential_sub_mul_potential_of_le (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 1) (hτ : τ ≤ x) :
    potential x k τ - (x / y) ^ k * potential y k τ =
      powerBlockMoment x y k - τ * powerBlockMass x y k := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hk1 : 0 < 1 - k := by linarith [hk.2]
  have ha : 0 < x ^ k := Real.rpow_pos_of_pos hx k
  have hb : 0 < y ^ k := Real.rpow_pos_of_pos hy0 k
  have hyd : y ^ k * y ^ (1 - k) = y := by rw [← Real.rpow_add hy0]; simp
  rw [potential_of_le ⟨hx.le, hxy.trans hy⟩ hk hτ,
    potential_of_le ⟨hy0.le, hy⟩ hk (hτ.trans hxy)]
  unfold powerBlockMass powerBlockMoment buyerMean
  rw [Real.div_rpow hx.le hy0.le]
  generalize x ^ k = a at *
  generalize y ^ k = b at *
  generalize y ^ (1 - k) = d at *
  subst hyd
  have hk1' : 1 - k ≠ 0 := hk1.ne'
  field_simp
  ring

/-- Above the block and inside the support, `y ≤ τ ≤ 1`: the difference of the potentials is
affine in `τ`, with the opposite sign.

Proof sketch.  `potential_of_mem_Icc` for `x` (as `x ≤ y ≤ τ`) and for `y`; the terms
`x ^ k * τ ^ (1 - k)` cancel because `(x / y) ^ k * (y ^ k * τ ^ (1 - k)) = x ^ k * τ ^ (1 - k)`;
the rest is the algebra of `potential_sub_mul_potential_of_le`. -/
theorem potential_sub_mul_potential_of_mem_Icc (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxy : x ≤ y)
    (hyτ : y ≤ τ) (hτ1 : τ ≤ 1) :
    potential x k τ - (x / y) ^ k * potential y k τ =
      τ * powerBlockMass x y k - powerBlockMoment x y k := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hy : y ≤ 1 := hyτ.trans hτ1
  have hk1 : 0 < 1 - k := by linarith [hk.2]
  have ha : 0 < x ^ k := Real.rpow_pos_of_pos hx k
  have hb : 0 < y ^ k := Real.rpow_pos_of_pos hy0 k
  have hyd : y ^ k * y ^ (1 - k) = y := by rw [← Real.rpow_add hy0]; simp
  have hτ0 : 0 < τ := hy0.trans_le hyτ
  rw [potential_of_mem_Icc ⟨hx.le, hxy.trans hy⟩ hk (hxy.trans hyτ) hτ1,
    potential_of_mem_Icc ⟨hy0.le, hy⟩ hk hyτ hτ1]
  unfold powerBlockMass powerBlockMoment buyerMean
  rw [Real.div_rpow hx.le hy0.le]
  generalize x ^ k = a at *
  generalize y ^ k = b at *
  generalize y ^ (1 - k) = d at *
  generalize τ ^ (1 - k) = e at *
  subst hyd
  have hk1' : 1 - k ≠ 0 := hk1.ne'
  field_simp
  ring

/-- Above the support, `1 ≤ τ`: the same formula as in `potential_sub_mul_potential_of_mem_Icc`.

Proof sketch.  `potential_of_one_le` for `x` and for `y`, then the algebra of
`potential_sub_mul_potential_of_le`. -/
theorem potential_sub_mul_potential_of_one_le (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 1) (hτ : 1 ≤ τ) :
    potential x k τ - (x / y) ^ k * potential y k τ =
      τ * powerBlockMass x y k - powerBlockMoment x y k := by
  have hy0 : 0 < y := hx.trans_le hxy
  have hk1 : 0 < 1 - k := by linarith [hk.2]
  have ha : 0 < x ^ k := Real.rpow_pos_of_pos hx k
  have hb : 0 < y ^ k := Real.rpow_pos_of_pos hy0 k
  have hyd : y ^ k * y ^ (1 - k) = y := by rw [← Real.rpow_add hy0]; simp
  rw [potential_of_one_le ⟨hx.le, hxy.trans hy⟩ hk hτ,
    potential_of_one_le ⟨hy0.le, hy⟩ hk hτ]
  unfold powerBlockMass powerBlockMoment buyerMean
  rw [Real.div_rpow hx.le hy0.le]
  generalize x ^ k = a at *
  generalize y ^ k = b at *
  generalize y ^ (1 - k) = d at *
  subst hyd
  have hk1' : 1 - k ≠ 0 := hk1.ne'
  field_simp
  ring

/-- Inside the block, `x ≤ τ ≤ y`: the first half of the triangle inequality.

Proof sketch.  `potential_of_mem_Icc` for `x` and `potential_of_le` for `y`.  The difference of
the two sides is `2 / (1 - k) * ((1 - k) * τ + k * x - x ^ k * τ ^ (1 - k))`, nonnegative by
`block_rpow_mul_rpow_le` with `u = x`, `v = τ`. -/
theorem powerBlockMoment_sub_le_potential_sub (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxτ : x ≤ τ)
    (hτy : τ ≤ y) (hy : y ≤ 1) :
    powerBlockMoment x y k - τ * powerBlockMass x y k ≤
      potential x k τ - (x / y) ^ k * potential y k τ := by
  have hy0 : 0 < y := hx.trans_le (hxτ.trans hτy)
  have hk1 : 0 < 1 - k := by linarith [hk.2]
  have ha : 0 < x ^ k := Real.rpow_pos_of_pos hx k
  have hb : 0 < y ^ k := Real.rpow_pos_of_pos hy0 k
  have hyd : y ^ k * y ^ (1 - k) = y := by rw [← Real.rpow_add hy0]; simp
  have hτ0 : 0 < τ := hx.trans_le hxτ
  have hgm := block_rpow_mul_rpow_le hk hx.le hτ0.le
  rw [potential_of_mem_Icc ⟨hx.le, (hxτ.trans hτy).trans hy⟩ hk hxτ (hτy.trans hy),
    potential_of_le ⟨hy0.le, hy⟩ hk hτy]
  unfold powerBlockMass powerBlockMoment buyerMean
  rw [Real.div_rpow hx.le hy0.le]
  generalize x ^ k = a at *
  generalize y ^ k = b at *
  generalize y ^ (1 - k) = d at *
  generalize τ ^ (1 - k) = e at *
  subst hyd
  rw [← sub_nonneg]
  have h : 0 ≤ 2 / (1 - k) * ((1 - k) * τ + k * x - a * e) :=
    mul_nonneg (div_nonneg zero_le_two hk1.le) (by linarith)
  convert h using 1
  field_simp
  ring

/-- Inside the block, `x ≤ τ ≤ y`: the second half of the triangle inequality.

Proof sketch.  `potential_of_mem_Icc` for `x` and `potential_of_le` for `y`.  The difference of
the two sides is `2 / (1 - k) * (x ^ k / y ^ k) * (k * y + (1 - k) * τ - y ^ k * τ ^ (1 - k))`,
nonnegative by `block_rpow_mul_rpow_le` with `u = y`, `v = τ`. -/
theorem sub_powerBlockMoment_le_potential_sub (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x) (hxτ : x ≤ τ)
    (hτy : τ ≤ y) (hy : y ≤ 1) :
    τ * powerBlockMass x y k - powerBlockMoment x y k ≤
      potential x k τ - (x / y) ^ k * potential y k τ := by
  have hy0 : 0 < y := hx.trans_le (hxτ.trans hτy)
  have hk1 : 0 < 1 - k := by linarith [hk.2]
  have ha : 0 < x ^ k := Real.rpow_pos_of_pos hx k
  have hb : 0 < y ^ k := Real.rpow_pos_of_pos hy0 k
  have hyd : y ^ k * y ^ (1 - k) = y := by rw [← Real.rpow_add hy0]; simp
  have hτ0 : 0 < τ := hx.trans_le hxτ
  have hgm := block_rpow_mul_rpow_le hk hy0.le hτ0.le
  rw [potential_of_mem_Icc ⟨hx.le, (hxτ.trans hτy).trans hy⟩ hk hxτ (hτy.trans hy),
    potential_of_le ⟨hy0.le, hy⟩ hk hτy]
  unfold powerBlockMass powerBlockMoment buyerMean
  rw [Real.div_rpow hx.le hy0.le]
  generalize x ^ k = a at *
  generalize y ^ k = b at *
  generalize y ^ (1 - k) = d at *
  generalize τ ^ (1 - k) = e at *
  subst hyd
  rw [← sub_nonneg]
  have h : 0 ≤ 2 * a / ((1 - k) * b) * (k * (b * d) + (1 - k) * τ - b * e) :=
    mul_nonneg (div_nonneg (by linarith) (mul_pos hk1 hb).le) (by linarith)
  convert h using 1
  field_simp
  ring

/-- The block inequality: for `0 < x ≤ y ≤ 1` and every `τ`,
`|powerBlockMoment - τ * powerBlockMass| + (x / y) ^ k * E|V_y - τ| ≤ E|V_x - τ|`.

Proof sketch.  `abs_le` reduces the claim to the two inequalities
`±(powerBlockMoment - τ * powerBlockMass) ≤ potential x k τ - (x / y) ^ k * potential y k τ`.
Cases: `τ ≤ x` (`potential_sub_mul_potential_of_le`; the other sign from
`mul_powerBlockMass_le_powerBlockMoment` and `powerBlockMass_nonneg`), `x ≤ τ ≤ y`
(`powerBlockMoment_sub_le_potential_sub`, `sub_powerBlockMoment_le_potential_sub`), `y ≤ τ ≤ 1`
(`potential_sub_mul_potential_of_mem_Icc`; the other sign from
`powerBlockMoment_le_mul_powerBlockMass`), `1 ≤ τ` (`potential_sub_mul_potential_of_one_le`,
likewise). -/
theorem abs_powerBlockMoment_sub_add_le_potential (hk : k ∈ Ioo (0 : ℝ) 1) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ 1) (τ : ℝ) :
    |powerBlockMoment x y k - τ * powerBlockMass x y k| + (x / y) ^ k * potential y k τ ≤
      potential x k τ := by
  have hm := powerBlockMass_nonneg hx hxy hk.1.le
  have h1 := mul_powerBlockMass_le_powerBlockMoment hk hx hxy
  have h2 := powerBlockMoment_le_mul_powerBlockMass hk hx hxy
  rw [← le_sub_iff_add_le, abs_le]
  rcases le_total τ x with hτx | hxτ
  · rw [potential_sub_mul_potential_of_le hk hx hxy hy hτx]
    have := mul_le_mul_of_nonneg_right hτx hm
    constructor <;> linarith
  rcases le_total τ y with hτy | hyτ
  · have h3 := powerBlockMoment_sub_le_potential_sub hk hx hxτ hτy hy
    have h4 := sub_powerBlockMoment_le_potential_sub hk hx hxτ hτy hy
    constructor <;> linarith
  rcases le_total τ 1 with hτ1 | h1τ
  · rw [potential_sub_mul_potential_of_mem_Icc hk hx hxy hyτ hτ1]
    have := mul_le_mul_of_nonneg_right hyτ hm
    constructor <;> linarith
  · rw [potential_sub_mul_potential_of_one_le hk hx hxy hy h1τ]
    have := mul_le_mul_of_nonneg_right (hy.trans h1τ) hm
    constructor <;> linarith

/-! ### Sanity checks -/

/-- A block of length zero has mass zero and moment zero. -/
example (hy : 0 < y) : powerBlockMass y y k = 0 ∧ powerBlockMoment y y k = 0 := by
  constructor
  · simp [powerBlockMass, div_self hy.ne']
  · have h : y ^ k * y ^ (1 - k) = y := by
      rw [← Real.rpow_add hy]
      simp
    simp [powerBlockMoment, h]

/-- The block `[x, 1)` carries everything except the atom at `1`: its mass is `1 - x ^ k` and
its moment is the mean of `V_x` minus the mass `x ^ k` of the atom. -/
example : powerBlockMass x 1 k = 1 - x ^ k ∧
    powerBlockMoment x 1 k = k / (1 - k) * (x ^ k - x) := by
  simp [powerBlockMass, powerBlockMoment]

end Extremal

end Auctions
