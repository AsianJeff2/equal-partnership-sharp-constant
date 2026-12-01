/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.PowerMeasure

/-!
# The potential of a power law

`Extremal.potential x k τ = E|V_x - τ|` for the law `Extremal.powerMeasure x k` of `V_x`.  With
`m = buyerMean x k`, for `x ∈ [0, 1]` and `0 < k < 1`:

* `potential x k τ = m - τ` for `τ ≤ x` (`Extremal.potential_of_le`);
* `potential x k τ = m + τ - 2 * x - 2 * (x ^ k * τ ^ (1 - k) - x) / (1 - k)` for `x ≤ τ ≤ 1`
  (`Extremal.potential_of_mem_Icc`);
* `potential x k τ = τ - m` for `1 ≤ τ` (`Extremal.potential_of_one_le`).

As a function of `τ` the potential is convex (`Extremal.convexOn_potential`) and `1`-Lipschitz
(`Extremal.lipschitzWith_potential`), and `|potential x k τ| ≤ 1 + |τ|`
(`Extremal.abs_potential_le`).  As a function of `x` it is continuous on `[0, 1]`, including the
two endpoints, where the law is a point mass (`Extremal.continuousOn_potential`).
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

/-- The potential `E|V_x - τ|` of the law of `V_x`. -/
noncomputable def potential (x k τ : ℝ) : ℝ := ∫ v, |v - τ| ∂powerMeasure x k

variable {x k τ : ℝ}

theorem potential_nonneg (x k τ : ℝ) : 0 ≤ potential x k τ :=
  integral_nonneg fun _ => abs_nonneg _

/-- `v ↦ |v - τ|` is integrable for the law of `V_x`. -/
theorem integrable_abs_sub_powerMeasure (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) (τ : ℝ) :
    Integrable (fun v : ℝ => |v - τ|) (powerMeasure x k) := by
  refine integrable_powerMeasure hx hk (C := 1 + |τ|) (by fun_prop) fun v hv => ?_
  rw [abs_abs]
  calc |v - τ| ≤ |v| + |τ| := abs_sub v τ
    _ ≤ 1 + |τ| := by
      have : |v| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
      linarith

/-- Below the support: `E|V_x - τ| = E[V_x] - τ` for `τ ≤ x`.

Proof sketch.  Unfold `potential`.  By `ae_mem_Icc_powerMeasure hx hk.1`, almost surely
`τ ≤ x ≤ v`, so `|v - τ| = v - τ` (`abs_of_nonneg`, `integral_congr_ae`).  Then `integral_sub`
(the identity is integrable by `integrable_powerMeasure` with the bound `1`, constants by
`integrable_const`), `integral_id_powerMeasure hx hk`, `integral_const`, `probReal_univ` with
`isProbabilityMeasure_powerMeasure hx hk.1`. -/
theorem potential_of_le (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) (hτ : τ ≤ x) :
    potential x k τ = buyerMean x k - τ := by
  sorry

/-- Above the support: `E|V_x - τ| = τ - E[V_x]` for `1 ≤ τ`.

Proof sketch.  As `potential_of_le`: almost surely `v ≤ 1 ≤ τ`, so `|v - τ| = τ - v`
(`abs_of_nonpos`, `neg_sub`). -/
theorem potential_of_one_le (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) (hτ : 1 ≤ τ) :
    potential x k τ = τ - buyerMean x k := by
  sorry

/-- Inside the support: for `x ≤ τ ≤ 1`,
`E|V_x - τ| = m + τ - 2 * x - 2 * (x ^ k * τ ^ (1 - k) - x) / (1 - k)` with `m = buyerMean x k`.

Proof sketch.  `eq_zero_or_eq_one_or_mem_Ioo hx`.  At `x = 0`: `potential`, `powerMeasure_zero`,
`integral_dirac` give `|0 - τ| = τ`; on the right `buyerMean 0 k = 0` and `0 ^ k = 0`
(`Real.zero_rpow hk.1.ne'`).  At `x = 1`: `τ = 1`, the left side is `|1 - 1| = 0`, and
`buyerMean 1 k = 1` (`Real.one_rpow`, `div_self`).  For `0 < x < 1`: pointwise
`|v - τ| = (v - τ) + 2 * max (τ - v) 0`; `powerMeasure_of_mem_Ioo`, `integral_add`,
`integral_sub`, `integral_const_mul` (integrability from `integrable_buyerMeasure` or
`Integrable.of_bound` on the support), the mean by `integral_id_powerMeasure` (or
`mean_buyerLaw`), and `integral_posPart_sub_buyerMeasure`; `ring`. -/
theorem potential_of_mem_Icc (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) (hxτ : x ≤ τ)
    (hτ1 : τ ≤ 1) :
    potential x k τ =
      buyerMean x k + τ - 2 * x - 2 * (x ^ k * τ ^ (1 - k) - x) / (1 - k) := by
  sorry

/-- `E|V_x| = E[V_x]`. -/
theorem potential_zero (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    potential x k 0 = buyerMean x k := by
  rw [potential_of_le hx hk hx.1, sub_zero]

/-- `E|V_x - 1| = 1 - E[V_x]`. -/
theorem potential_one (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    potential x k 1 = 1 - buyerMean x k :=
  potential_of_one_le hx hk le_rfl

/-- The potential is convex in `τ`.

Proof sketch.  `ConvexOn` on `univ`: for `a, b ≥ 0` with `a + b = 1`, pointwise
`|v - (a * τ₁ + b * τ₂)| = |a * (v - τ₁) + b * (v - τ₂)| ≤ a * |v - τ₁| + b * |v - τ₂|`
(`abs_add_le`, `abs_mul`, `abs_of_nonneg`).  Integrate: `integral_mono` with
`integrable_abs_sub_powerMeasure`, then `integral_add`, `integral_const_mul`; `smul_eq_mul`. -/
theorem convexOn_potential (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    ConvexOn ℝ univ fun τ => potential x k τ := by
  sorry

/-- The potential is `1`-Lipschitz in `τ`.

Proof sketch.  `LipschitzWith.of_dist_le_mul`, `Real.dist_eq`.  With
`integrable_abs_sub_powerMeasure`, `potential x k τ₁ - potential x k τ₂ =
∫ v, (|v - τ₁| - |v - τ₂|)` (`integral_sub`); `abs_integral_le_integral_abs`, then
`integral_mono` against the constant `|τ₁ - τ₂|` (pointwise `abs_abs_sub_abs_le_abs_sub`, with
`(v - τ₁) - (v - τ₂) = τ₂ - τ₁` and `abs_sub_comm`), `integral_const`, `probReal_univ`. -/
theorem lipschitzWith_potential (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    LipschitzWith 1 fun τ => potential x k τ := by
  sorry

/-- The potential is continuous in `τ`. -/
theorem continuous_potential (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    Continuous fun τ => potential x k τ :=
  (lipschitzWith_potential hx hk).continuous

/-- `|E|V_x - τ|| ≤ 1 + |τ|`.

Proof sketch.  `abs_of_nonneg (potential_nonneg x k τ)`; `integral_mono_ae` against the constant
`1 + |τ|` (`integrable_abs_sub_powerMeasure`, `integrable_const`): almost surely `v ∈ [0, 1]`
(`ae_mem_unitInterval_powerMeasure`), so `|v - τ| ≤ |v| + |τ| ≤ 1 + |τ|`; `integral_const`,
`probReal_univ`. -/
theorem abs_potential_le (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) (τ : ℝ) :
    |potential x k τ| ≤ 1 + |τ| := by
  sorry

/-- The potential is continuous in the parameter `x` on `[0, 1]`: the law of `V_x` tends to the
point mass at `0` as `x → 0` and to the point mass at `1` as `x → 1`.

Proof sketch.  `x ↦ x ^ k` is continuous (`Real.continuous_rpow_const hk.1.le`), hence so is
`x ↦ buyerMean x k`.  Three cases, each closed by `ContinuousOn.congr` from a function that is
continuous on the whole line.
`τ ≤ 0`: on `[0, 1]`, `potential x k τ = buyerMean x k - τ` (`potential_of_le`, `τ ≤ 0 ≤ x`).
`1 ≤ τ`: `potential x k τ = τ - buyerMean x k` (`potential_of_one_le`).
`0 < τ < 1`: on `[0, 1]` the potential is
`if τ ≤ x then buyerMean x k - τ else buyerMean x k + τ - 2 * x - 2 * (x ^ k * τ ^ (1 - k) - x) /
(1 - k)` (`potential_of_le`, `potential_of_mem_Icc`); this function of `x` is continuous by
`Continuous.if_le` (with `continuous_const`, `continuous_id`): the two branches agree at `x = τ`
because `τ ^ k * τ ^ (1 - k) = τ` (`Real.rpow_add`, `Real.rpow_one`). -/
theorem continuousOn_potential (hk : k ∈ Ioo (0 : ℝ) 1) (τ : ℝ) :
    ContinuousOn (fun x => potential x k τ) (Icc (0 : ℝ) 1) := by
  sorry

/-- Sanity check: the potentials of the two point masses are `|τ|` and `|1 - τ|`. -/
example (k τ : ℝ) : potential 0 k τ = |τ| ∧ potential 1 k τ = |1 - τ| := by
  simp [potential]

/-- Sanity check: the three closed forms agree at `τ = x` and at `τ = 1`. -/
example (hx : 0 < x) (hk1 : k < 1) :
    buyerMean x k - x = buyerMean x k + x - 2 * x - 2 * (x ^ k * x ^ (1 - k) - x) / (1 - k) ∧
      buyerMean x k + 1 - 2 * x - 2 * (x ^ k * (1 : ℝ) ^ (1 - k) - x) / (1 - k) =
        1 - buyerMean x k := by
  have h : 1 - k ≠ 0 := by linarith
  constructor
  · rw [← Real.rpow_add hx, show k + (1 - k) = 1 by ring, Real.rpow_one]
    ring
  · rw [Real.one_rpow, buyerMean]
    field_simp
    ring

end Extremal

end Auctions
