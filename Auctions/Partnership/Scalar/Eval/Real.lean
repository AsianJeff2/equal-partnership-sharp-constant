/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.DerivK
import Auctions.Partnership.Scalar.PairInterior
import Auctions.Partnership.Scalar.Boundary

/-!
# Evaluator of the scalar problem: the real inequalities behind the tests

Statements about real numbers only, used by the soundness of the tests of
`Auctions.Partnership.Scalar.Eval.Leaf`.

* `Scalar.Dxy_sub_ordered_mem`: on the overlap region the denominator exceeds the ordered
  formula by at most `2 * (1 - k) * (1 - x - y) * (1 - x ^ k * (1 - y) ^ (-k)) *
  (1 - y ^ k * (1 - x) ^ (-k))` (the test of order zero);
* `Scalar.mul_DAB_le_psi_of_ordered`: the ordered region, for `c ≤ 1`;
* `Scalar.Hint_le_Hint`, `Scalar.HintK_le_HintK`: the integral `Hint` and its derivative in `k`
  decrease in the two endpoints and increase in `k` (the evaluation at two corners of a box);
* `Scalar.abs_gap_sub_le_left`, `Scalar.abs_gap_sub_le_right`, `Scalar.abs_gap_sub_le_k`: the
  mean value inequality for `gap c A B k = psi A B - c * DAB A B k` along each coordinate, on
  the overlap region, and `Scalar.gap_centred_bound`: the centred form of first order on a box.
-/

open Set

namespace Auctions.Scalar

open Extremal

/-- The function `psi A B - c * DAB A B k` whose sign the tests decide. -/
noncomputable def gap (c A B k : ℝ) : ℝ := psi A B - c * DAB A B k

variable {c A B k x y : ℝ}

/-- For `0 < x`, `0 < y`, `x + y < 1`, `0 < k < 1`, the two factors of the bound are in
`[0, 1]`.  Proof: `rpow_mul_rpow_neg_mem hx hk.le (hxt : x ≤ 1 - y) (ht1 : 1 - y ≤ 1)` gives
`x ^ k ≤ x ^ k * (1 - y) ^ (-k) ≤ 1`, and `0 ≤ x ^ k` (`Real.rpow_nonneg`). -/
theorem one_sub_rpow_mul_rpow_neg_mem (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 1)
    (hk : 0 < k) : 1 - x ^ k * (1 - y) ^ (-k) ∈ Icc (0:ℝ) 1 := by
  sorry

/-- The integral `revPair` is at most its length times the values of the two factors of the
integrand at the far ends: for `0 < x`, `0 < y`, `x + y ≤ 1`, `0 ≤ k`,
`revPair x y k ≤ (1 - x - y) * (1 - x ^ k * (1 - y) ^ (-k)) * (1 - y ^ k * (1 - x) ^ (-k))`.

Proof: as `revPair_le`.  For `t ∈ Icc x (1 - y)`, `(1 - y) ^ (-k) ≤ t ^ (-k)`
(`Real.rpow_le_rpow_of_exponent_nonpos` with `0 < t ≤ 1 - y`, `-k ≤ 0`), so the first factor
satisfies `0 ≤ 1 - x ^ k * t ^ (-k) ≤ 1 - x ^ k * (1 - y) ^ (-k)` (`rpow_mul_rpow_neg_mem`,
`mul_le_mul_of_nonneg_left`, `Real.rpow_nonneg`), and likewise the second with `1 - t ≤ 1 - x`;
`mul_le_mul`, then `intervalIntegral.integral_mono_on` with
`intervalIntegrable_revPairIntegrand` and `intervalIntegrable_const`,
`intervalIntegral.integral_const`, `smul_eq_mul`. -/
theorem revPair_le_ends (hx : 0 < x) (hy : 0 < y) (hxy : x + y ≤ 1) (hk : 0 ≤ k) :
    revPair x y k ≤
      (1 - x - y) * (1 - x ^ k * (1 - y) ^ (-k)) * (1 - y ^ k * (1 - x) ^ (-k)) := by
  sorry

/-- On the overlap region the denominator lies between the ordered formula and the ordered
formula plus `2 * (1 - k) * (1 - x - y) * (1 - x ^ k * (1 - y) ^ (-k)) *
(1 - y ^ k * (1 - x) ^ (-k))`: the difference is `2 * (1 - k) * revPair x y k`
(`Dxy_of_lt`, `DxyOverlap_eq_revPair`), and `0 ≤ revPair x y k` (`revPair_nonneg`) is at most
the bound of `revPair_le_ends`. -/
theorem Dxy_sub_ordered_mem (hx : 0 < x) (hy : 0 < y) (hxy : x + y < 1) (hk : k ∈ Ioo (0:ℝ) 1) :
    x ^ k + y ^ k - k * (x + y) - 1 + k ≤ Dxy x y k ∧
      Dxy x y k ≤ x ^ k + y ^ k - k * (x + y) - 1 + k +
        2 * (1 - k) * ((1 - x - y) * (1 - x ^ k * (1 - y) ^ (-k)) *
          (1 - y ^ k * (1 - x) ^ (-k))) := by
  have hk1 : 0 ≤ 1 - k := (sub_pos.2 hk.2).le
  have h0 := mul_nonneg hk1 (revPair_nonneg hx hy hxy.le hk.1.le)
  have h1 := mul_le_mul_of_nonneg_left (revPair_le_ends hx hy hxy.le hk.1.le) hk1
  rw [Dxy_of_lt hxy, DxyOverlap_eq_revPair hx hy hxy.le hk.2]
  constructor <;> linarith

/-- The bounds of `Dxy_sub_ordered_mem` in the atom masses, on both regions: with
`x = A ^ (1 / k)`, `y = B ^ (1 / k)` there is `ρ` with
`DAB A B k = A + B - k * (x + y) - 1 + k + 2 * (1 - k) * ρ`, where `ρ = 0` if `1 ≤ x + y`, and
`ρ = g * f₁ * f₂` with `0 ≤ g ≤ 1 - x - y`, `f₁ ∈ [0, 1 - A * (1 - y) ^ (-k)]`,
`f₂ ∈ [0, 1 - B * (1 - x) ^ (-k)]` if `x + y < 1`.

Proof: `(A ^ (1 / k)) ^ k = A` (`rpow_one_div_rpow`); for `1 ≤ x + y`, `Dxy_of_le`; for
`x + y < 1`, with `0 < x`, `0 < y` (`Real.rpow_pos_of_pos`) and `R = revPair x y k`
(`Dxy_of_lt`, `DxyOverlap_eq_revPair`, `revPair_nonneg`, `revPair_le_ends`): take
`g = 1 - x - y`, `f₁ = F₁ = 1 - A * (1 - y) ^ (-k)` (nonnegative by
`one_sub_rpow_mul_rpow_neg_mem`) and `f₂ = R / (g * F₁)`.  Then `0 ≤ f₂` (`div_nonneg`),
`f₂ ≤ F₂` (`div_le_iff₀` when `0 < g * F₁`, and `div_zero` otherwise), and
`g * f₁ * f₂ = R` (`mul_div_cancel₀` when `g * F₁ ≠ 0`; if `g * F₁ = 0` then `R = 0` because
`0 ≤ R ≤ g * F₁ * F₂`). -/
theorem DAB_eq_ordered_add (hA : 0 < A) (hB : 0 < B) (hk : k ∈ Ioo (0:ℝ) 1) :
    (1 ≤ A ^ (1 / k) + B ^ (1 / k) ∧
        DAB A B k = A + B - k * (A ^ (1 / k) + B ^ (1 / k)) - 1 + k) ∨
      (A ^ (1 / k) + B ^ (1 / k) < 1 ∧ ∃ g f₁ f₂ : ℝ,
        0 ≤ g ∧ g ≤ 1 - A ^ (1 / k) - B ^ (1 / k) ∧
        0 ≤ f₁ ∧ f₁ ≤ 1 - A * (1 - B ^ (1 / k)) ^ (-k) ∧
        0 ≤ f₂ ∧ f₂ ≤ 1 - B * (1 - A ^ (1 / k)) ^ (-k) ∧
        DAB A B k = A + B - k * (A ^ (1 / k) + B ^ (1 / k)) - 1 + k
          + 2 * (1 - k) * (g * f₁ * f₂)) := by
  sorry

/-- On the ordered region, `c * DAB A B k ≤ psi A B` for `c ≤ 1`.  Proof: with
`x = A ^ (1 / k)`, `y = B ^ (1 / k)` in `[0, 1]` (`Real.rpow_le_one`, `Real.rpow_nonneg`),
`Dxy_le_psi_of_ordered` and `rpow_one_div_rpow` give `DAB A B k ≤ psi A B`, and `Dxy_nonneg`
gives `c * DAB A B k ≤ DAB A B k` (`mul_le_of_le_one_left`). -/
theorem mul_DAB_le_psi_of_ordered (hc : c ≤ 1) (hA : A ∈ Icc (0:ℝ) 1) (hB : B ∈ Icc (0:ℝ) 1)
    (hk : k ∈ Ioo (0:ℝ) 1) (h : 1 ≤ A ^ (1 / k) + B ^ (1 / k)) : c * DAB A B k ≤ psi A B := by
  sorry

/-- On the overlap region both atom masses are below `1`.  Proof: if `1 ≤ A` then
`1 ≤ A ^ (1 / k)` (`Real.one_le_rpow`), and `0 < B ^ (1 / k)`. -/
theorem lt_one_of_overlap (hA : 0 < A) (hB : 0 < B) (hk : 0 < k)
    (hov : A ^ (1 / k) + B ^ (1 / k) < 1) : A < 1 ∧ B < 1 := by
  sorry

/-- The integral `Hint` decreases in its two endpoints and increases in `k`: for
`0 < x₁ ≤ x₂`, `0 < y₁ ≤ y₂`, `x₂ + y₂ ≤ 1` and `k₁ ≤ k₂ < 1`,
`Hint x₂ y₂ k₁ ≤ Hint x₁ y₁ k₂`.

Proof: first `Hint x₂ y₂ k₁ ≤ Hint x₂ y₂ k₂`: unfold `Hint`;
`intervalIntegral.integral_mono_on_of_le_Ioo` on `[x₂, 1 - y₂]` with
`intervalIntegrable_betaIntegrand_of_mem` at `k₁` and at `k₂`, and for `t ∈ (0, 1)` the
bases `t` and `1 - t` are in `(0, 1)`, so `Real.rpow_le_rpow_of_exponent_ge` with
`-k₂ ≤ -k₁` and `mul_le_mul` (as in `J_mono_k`).  Then `Hint x₂ y₂ k₂ ≤ Hint x₁ y₁ k₂`:
`Hint_eq_J_sub_J` twice and `J_mono_z` twice (`J (1 - y₂) ≤ J (1 - y₁)`, `J x₁ ≤ J x₂`). -/
theorem Hint_le_Hint {x₁ x₂ y₁ y₂ k₁ k₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (hy₁ : 0 < y₁)
    (hy : y₁ ≤ y₂) (hxy : x₂ + y₂ ≤ 1) (hk : k₁ ≤ k₂) (hk₂ : k₂ < 1) :
    Hint x₂ y₂ k₁ ≤ Hint x₁ y₁ k₂ := by
  sorry

/-- The integral `HintK` decreases in its two endpoints and increases in `k`: for
`0 < x₁ ≤ x₂`, `0 < y₁ ≤ y₂`, `x₂ + y₂ ≤ 1` and `k₁ ≤ k₂ < 1`,
`HintK x₂ y₂ k₁ ≤ HintK x₁ y₁ k₂`.

Proof: as `Hint_le_Hint`.  First step: unfold `HintK`;
`intervalIntegral.integral_mono_on_of_le_Ioo` with
`intervalIntegrable_logBetaIntegrand_of_mem` and `logBetaIntegrand_mono_k`.  Second step:
`HintK_eq_JK_sub_JK` twice; `JK (1 - y₂) k₂ ≤ JK (1 - y₁) k₂` and `JK x₁ k₂ ≤ JK x₂ k₂` from
`JK_sub_JK` and `intervalIntegral.integral_nonneg` with `logBetaIntegrand_nonneg`. -/
theorem HintK_le_HintK {x₁ x₂ y₁ y₂ k₁ k₂ : ℝ} (hx₁ : 0 < x₁) (hx : x₁ ≤ x₂) (hy₁ : 0 < y₁)
    (hy : y₁ ≤ y₂) (hxy : x₂ + y₂ ≤ 1) (hk : k₁ ≤ k₂) (hk₂ : k₂ < 1) :
    HintK x₂ y₂ k₁ ≤ HintK x₁ y₁ k₂ := by
  sorry

/-- The mean value inequality in `A`.  Proof: for `A₁ < A₂` in the segment,
`exists_hasDerivAt_eq_slope` applied to `a ↦ gap c a B k` on `[A₁, A₂]`, whose derivative at
every point of the segment is `2 * B - 1 - c * (…)` (`hasDerivAt_DAB_left` with
`lt_one_of_overlap`; `psi a B` has derivative `2 * B - 1`), gives the difference as the
derivative at a point times `A₂ - A₁`; the cases `A₂ < A₁` and `A₁ = A₂` by symmetry
(`abs_sub_comm`). -/
theorem abs_gap_sub_le_left {a₀ a₁ G A' : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hB : 0 < B) (ha₀ : 0 < a₀)
    (hov : ∀ a ∈ Icc a₀ a₁, a ^ (1 / k) + B ^ (1 / k) < 1)
    (hG : ∀ a ∈ Icc a₀ a₁, |2 * B - 1 - c * (1 + a ^ (1 / k) / a - 2 * (1 - B ^ (1 / k)) ^ (1 - k)
      + 2 * (1 - k) * B * Hint (a ^ (1 / k)) (B ^ (1 / k)) k)| ≤ G)
    (hA : A ∈ Icc a₀ a₁) (hA' : A' ∈ Icc a₀ a₁) :
    |gap c A' B k - gap c A B k| ≤ G * |A' - A| := by
  sorry

/-- The mean value inequality in `B`.  Proof: as `abs_gap_sub_le_left`, with
`hasDerivAt_DAB_right`; or from `abs_gap_sub_le_left` by the symmetries `psi_comm`, `DAB_comm`,
`Hint_comm`. -/
theorem abs_gap_sub_le_right {b₀ b₁ G B' : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : 0 < A) (hb₀ : 0 < b₀)
    (hov : ∀ b ∈ Icc b₀ b₁, A ^ (1 / k) + b ^ (1 / k) < 1)
    (hG : ∀ b ∈ Icc b₀ b₁, |2 * A - 1 - c * (1 + b ^ (1 / k) / b - 2 * (1 - A ^ (1 / k)) ^ (1 - k)
      + 2 * (1 - k) * A * Hint (A ^ (1 / k)) (b ^ (1 / k)) k)| ≤ G)
    (hB : B ∈ Icc b₀ b₁) (hB' : B' ∈ Icc b₀ b₁) :
    |gap c A B' k - gap c A B k| ≤ G * |B' - B| := by
  sorry

/-- The mean value inequality in `k`.  Proof: as `abs_gap_sub_le_left`, with
`hasDerivAt_DAB_k`; `psi A B` does not depend on `k`, so the derivative of `κ ↦ gap c A B κ`
is `-(c * DABk A B κ)` (`abs_neg`). -/
theorem abs_gap_sub_le_k {k₀ k₁ G k' : ℝ} (hA : 0 < A) (hB : 0 < B) (hk₀ : 0 < k₀) (hk₁ : k₁ < 1)
    (hov : ∀ κ ∈ Icc k₀ k₁, A ^ (1 / κ) + B ^ (1 / κ) < 1)
    (hG : ∀ κ ∈ Icc k₀ k₁, |c * DABk A B κ| ≤ G)
    (hk : k ∈ Icc k₀ k₁) (hk' : k' ∈ Icc k₀ k₁) :
    |gap c A B k' - gap c A B k| ≤ G * |k' - k| := by
  sorry

/-- The centred form of first order on a box in the overlap region: the value at a point of
the box is at least the value at any other point `(ac, bc, kc)` of the box minus the bounds of
the three partial derivatives times the distances.

Proof: go from `(ac, bc, kc)` to `(A, bc, kc)`, `(A, B, kc)` and `(A, B, k)`; the three
differences are bounded by `abs_gap_sub_le_left`, `abs_gap_sub_le_right` and
`abs_gap_sub_le_k` (their hypotheses are the restrictions of `hov`, `hGA`, `hGB`, `hGK`);
`abs_le` and `linarith`. -/
theorem gap_centred_bound {a₀ a₁ b₀ b₁ k₀ k₁ ac bc kc GA GB GK : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hk₀ : 0 < k₀) (hk₁ : k₁ < 1)
    (hov : ∀ a ∈ Icc a₀ a₁, ∀ b ∈ Icc b₀ b₁, ∀ κ ∈ Icc k₀ k₁, a ^ (1 / κ) + b ^ (1 / κ) < 1)
    (hGA : ∀ a ∈ Icc a₀ a₁, ∀ b ∈ Icc b₀ b₁, ∀ κ ∈ Icc k₀ k₁,
      |2 * b - 1 - c * (1 + a ^ (1 / κ) / a - 2 * (1 - b ^ (1 / κ)) ^ (1 - κ)
        + 2 * (1 - κ) * b * Hint (a ^ (1 / κ)) (b ^ (1 / κ)) κ)| ≤ GA)
    (hGB : ∀ a ∈ Icc a₀ a₁, ∀ b ∈ Icc b₀ b₁, ∀ κ ∈ Icc k₀ k₁,
      |2 * a - 1 - c * (1 + b ^ (1 / κ) / b - 2 * (1 - a ^ (1 / κ)) ^ (1 - κ)
        + 2 * (1 - κ) * a * Hint (a ^ (1 / κ)) (b ^ (1 / κ)) κ)| ≤ GB)
    (hGK : ∀ a ∈ Icc a₀ a₁, ∀ b ∈ Icc b₀ b₁, ∀ κ ∈ Icc k₀ k₁, |c * DABk a b κ| ≤ GK)
    (hac : ac ∈ Icc a₀ a₁) (hbc : bc ∈ Icc b₀ b₁) (hkc : kc ∈ Icc k₀ k₁)
    (hA : A ∈ Icc a₀ a₁) (hB : B ∈ Icc b₀ b₁) (hk : k ∈ Icc k₀ k₁) :
    gap c ac bc kc - (GA * |A - ac| + GB * |B - bc| + GK * |k - kc|) ≤ gap c A B k := by
  sorry

/-- Sanity check: `gap` unfolds to the difference of the two sides of the scalar inequality. -/
example : 0 ≤ gap c A B k ↔ c * DAB A B k ≤ psi A B := by
  unfold gap
  exact sub_nonneg

end Auctions.Scalar
