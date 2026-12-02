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
  have := isProbabilityMeasure_powerMeasure hx hk.1
  have hid : Integrable (fun v : ℝ => v) (powerMeasure x k) :=
    integrable_powerMeasure hx hk.1 (C := 1) measurable_id fun v hv => by
      rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
  have hae : (fun v : ℝ => |v - τ|) =ᵐ[powerMeasure x k] fun v => v - τ :=
    (ae_mem_Icc_powerMeasure hx hk.1).mono fun v hv => abs_of_nonneg (by linarith [hv.1])
  rw [potential, integral_congr_ae hae, integral_sub hid (integrable_const τ),
    integral_id_powerMeasure hx hk, integral_const, probReal_univ, one_smul]

/-- Above the support: `E|V_x - τ| = τ - E[V_x]` for `1 ≤ τ`.

Proof sketch.  As `potential_of_le`: almost surely `v ≤ 1 ≤ τ`, so `|v - τ| = τ - v`
(`abs_of_nonpos`, `neg_sub`). -/
theorem potential_of_one_le (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) (hτ : 1 ≤ τ) :
    potential x k τ = τ - buyerMean x k := by
  have := isProbabilityMeasure_powerMeasure hx hk.1
  have hid : Integrable (fun v : ℝ => v) (powerMeasure x k) :=
    integrable_powerMeasure hx hk.1 (C := 1) measurable_id fun v hv => by
      rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
  have hae : (fun v : ℝ => |v - τ|) =ᵐ[powerMeasure x k] fun v => τ - v :=
    (ae_mem_Icc_powerMeasure hx hk.1).mono fun v hv => by
      show |v - τ| = τ - v
      rw [abs_of_nonpos (by linarith [hv.2]), neg_sub]
  rw [potential, integral_congr_ae hae, integral_sub (integrable_const τ) hid,
    integral_id_powerMeasure hx hk, integral_const, probReal_univ, one_smul]

/-- The interior case of `potential_of_mem_Icc`: for `0 < x < 1` and `x ≤ τ ≤ 1`,
`E|V_x - τ| = m + τ - 2 * x - 2 * (x ^ k * τ ^ (1 - k) - x) / (1 - k)` with `m = buyerMean x k`.

Pointwise `|v - τ| = (v - τ) + 2 * (τ - v)⁺`; the mean is `mean_buyerLaw` and the positive part
is `integral_posPart_sub_buyerMeasure`. -/
theorem integral_abs_sub_buyerMeasure (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k) (hk1 : k < 1)
    (hxτ : x ≤ τ) (hτ1 : τ ≤ 1) :
    ∫ v, |v - τ| ∂buyerMeasure x k =
      buyerMean x k + τ - 2 * x - 2 * (x ^ k * τ ^ (1 - k) - x) / (1 - k) := by
  have := isProbabilityMeasure_buyerMeasure hx hx1 hk
  have hid : Integrable (fun v : ℝ => v) (buyerMeasure x k) :=
    integrable_buyerMeasure_of_forall_mem_Icc hx hx1 hk (C := 1) measurable_id fun v hv => by
      rw [abs_le]
      constructor <;> linarith [hv.1, hv.2]
  have hpos : Integrable (fun v : ℝ => max (τ - v) 0) (buyerMeasure x k) :=
    integrable_buyerMeasure_of_forall_mem_Icc hx hx1 hk (C := 1) (by fun_prop) fun v hv => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hv.1]) zero_le_one
  have hpt : ∀ v : ℝ, |v - τ| = (v - τ) + 2 * max (τ - v) 0 := fun v => by
    rcases le_total v τ with h | h
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
      ring
  have hmean : ∫ v, v ∂buyerMeasure x k = buyerMean x k := mean_buyerLaw hx hx1 hk hk1
  have e1 : ∫ v, (v - τ + 2 * max (τ - v) 0) ∂buyerMeasure x k =
      (∫ v, (v - τ) ∂buyerMeasure x k) + ∫ v, 2 * max (τ - v) 0 ∂buyerMeasure x k :=
    integral_add (hid.sub (integrable_const τ)) (hpos.const_mul 2)
  have e2 : ∫ v, (v - τ) ∂buyerMeasure x k =
      (∫ v, v ∂buyerMeasure x k) - ∫ _, τ ∂buyerMeasure x k :=
    integral_sub hid (integrable_const τ)
  simp_rw [hpt]
  rw [e1, e2, integral_const_mul, hmean, integral_const, probReal_univ,
    integral_posPart_sub_buyerMeasure hx hx1 hk hk1 hxτ hτ1, one_smul]
  ring

/-- Inside the support: for `x ≤ τ ≤ 1`,
`E|V_x - τ| = m + τ - 2 * x - 2 * (x ^ k * τ ^ (1 - k) - x) / (1 - k)` with `m = buyerMean x k`.

At `x = 0` both sides are `τ`; at `x = 1` (so `τ = 1`) both sides are `0`; for `0 < x < 1` this
is `integral_abs_sub_buyerMeasure`. -/
theorem potential_of_mem_Icc (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) (hxτ : x ≤ τ)
    (hτ1 : τ ≤ 1) :
    potential x k τ =
      buyerMean x k + τ - 2 * x - 2 * (x ^ k * τ ^ (1 - k) - x) / (1 - k) := by
  have h1k : (1 : ℝ) - k ≠ 0 := by linarith [hk.2]
  rcases eq_zero_or_eq_one_or_mem_Ioo hx with rfl | rfl | h
  · rw [potential, powerMeasure_zero, integral_dirac, zero_sub, abs_neg, abs_of_nonneg hxτ,
      buyerMean, Real.zero_rpow hk.1.ne']
    simp
  · obtain rfl : τ = 1 := le_antisymm hτ1 hxτ
    have hm : buyerMean 1 k = 1 := by rw [buyerMean, Real.one_rpow, mul_one, div_self h1k]
    rw [potential, powerMeasure_one, integral_dirac, hm, Real.one_rpow]
    norm_num
  · rw [potential, powerMeasure_of_mem_Ioo h]
    exact integral_abs_sub_buyerMeasure h.1 h.2 hk.1 hk.2 hxτ hτ1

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
  refine ⟨convex_univ, fun τ₁ _ τ₂ _ a b ha hb hab => ?_⟩
  have h1 := integrable_abs_sub_powerMeasure hx hk τ₁
  have h2 := integrable_abs_sub_powerMeasure hx hk τ₂
  simp only [smul_eq_mul, potential]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul a) (h2.const_mul b)]
  refine integral_mono (integrable_abs_sub_powerMeasure hx hk _)
    ((h1.const_mul a).add (h2.const_mul b)) fun v => ?_
  have e : v - (a * τ₁ + b * τ₂) = a * (v - τ₁) + b * (v - τ₂) := by
    linear_combination (-v) * hab
  simp only
  rw [e]
  calc |a * (v - τ₁) + b * (v - τ₂)| ≤ |a * (v - τ₁)| + |b * (v - τ₂)| := abs_add_le _ _
    _ = a * |v - τ₁| + b * |v - τ₂| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The potential is `1`-Lipschitz in `τ`.

Proof sketch.  `LipschitzWith.of_dist_le_mul`, `Real.dist_eq`.  With
`integrable_abs_sub_powerMeasure`, `potential x k τ₁ - potential x k τ₂ =
∫ v, (|v - τ₁| - |v - τ₂|)` (`integral_sub`); `abs_integral_le_integral_abs`, then
`integral_mono` against the constant `|τ₁ - τ₂|` (pointwise `abs_abs_sub_abs_le_abs_sub`, with
`(v - τ₁) - (v - τ₂) = τ₂ - τ₁` and `abs_sub_comm`), `integral_const`, `probReal_univ`. -/
theorem lipschitzWith_potential (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    LipschitzWith 1 fun τ => potential x k τ := by
  have := isProbabilityMeasure_powerMeasure hx hk
  refine LipschitzWith.of_dist_le_mul fun τ₁ τ₂ => ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, potential, potential,
    ← integral_sub (integrable_abs_sub_powerMeasure hx hk τ₁)
      (integrable_abs_sub_powerMeasure hx hk τ₂)]
  calc |∫ v, (|v - τ₁| - |v - τ₂|) ∂powerMeasure x k|
      ≤ ∫ v, |(|v - τ₁| - |v - τ₂|)| ∂powerMeasure x k := abs_integral_le_integral_abs
    _ ≤ ∫ _, |τ₁ - τ₂| ∂powerMeasure x k := by
      refine integral_mono ((integrable_abs_sub_powerMeasure hx hk τ₁).sub
        (integrable_abs_sub_powerMeasure hx hk τ₂)).abs (integrable_const _) fun v => ?_
      calc |(|v - τ₁| - |v - τ₂|)| ≤ |(v - τ₁) - (v - τ₂)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |τ₁ - τ₂| := by rw [show (v - τ₁) - (v - τ₂) = -(τ₁ - τ₂) by ring, abs_neg]
    _ = |τ₁ - τ₂| := by rw [integral_const, probReal_univ, one_smul]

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
  have := isProbabilityMeasure_powerMeasure hx hk.1
  rw [abs_of_nonneg (potential_nonneg x k τ)]
  calc potential x k τ ≤ ∫ _, (1 + |τ|) ∂powerMeasure x k := by
        refine integral_mono_ae (integrable_abs_sub_powerMeasure hx hk.1 τ) (integrable_const _)
          ((ae_mem_unitInterval_powerMeasure hx hk.1).mono fun v hv => ?_)
        have : |v| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
        linarith [abs_sub v τ]
    _ = 1 + |τ| := by rw [integral_const, probReal_univ, one_smul]

/-- `x ↦ buyerMean x k` is continuous for `0 ≤ k`. -/
theorem continuous_buyerMean (hk : 0 ≤ k) : Continuous fun x : ℝ => buyerMean x k := by
  unfold buyerMean
  exact ((Real.continuous_rpow_const hk).sub (continuous_const.mul continuous_id)).div_const _

/-- For `x ∈ [0, 1]` and `τ ≤ 1` the two closed forms of the potential as one expression in
`x`. -/
theorem potential_eq_ite (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) (hτ1 : τ ≤ 1) :
    potential x k τ =
      if τ ≤ x then buyerMean x k - τ
      else buyerMean x k + τ - 2 * x - 2 * (x ^ k * τ ^ (1 - k) - x) / (1 - k) := by
  split_ifs with h
  · exact potential_of_le hx hk h
  · exact potential_of_mem_Icc hx hk (not_le.1 h).le hτ1

/-- The expression of `potential_eq_ite` is continuous in `x` on the whole line, for `0 < τ`:
the two branches agree at `x = τ` because `τ ^ k * τ ^ (1 - k) = τ`. -/
theorem continuous_potential_ite (hk : 0 ≤ k) (hτ : 0 < τ) :
    Continuous fun x : ℝ =>
      if τ ≤ x then buyerMean x k - τ
      else buyerMean x k + τ - 2 * x - 2 * (x ^ k * τ ^ (1 - k) - x) / (1 - k) := by
  have hm := continuous_buyerMean hk
  have hp : Continuous fun x : ℝ => x ^ k := Real.continuous_rpow_const hk
  refine Continuous.if_le (hm.sub continuous_const) ?_ continuous_const continuous_id ?_
  · exact ((hm.add continuous_const).sub (continuous_const.mul continuous_id)).sub
      ((continuous_const.mul ((hp.mul continuous_const).sub continuous_id)).div_const _)
  · rintro x rfl
    have e : τ ^ k * τ ^ (1 - k) = τ := by
      rw [← Real.rpow_add hτ, show k + (1 - k) = 1 by ring, Real.rpow_one]
    rw [e]
    ring

/-- The potential is continuous in the parameter `x` on `[0, 1]`: the law of `V_x` tends to the
point mass at `0` as `x → 0` and to the point mass at `1` as `x → 1`.

Three cases.  `τ ≤ 0`: on `[0, 1]` the potential is `buyerMean x k - τ` (`potential_of_le`).
`1 ≤ τ`: it is `τ - buyerMean x k` (`potential_of_one_le`).  `0 < τ < 1`: it is the expression
of `potential_eq_ite`, continuous by `continuous_potential_ite`. -/
theorem continuousOn_potential (hk : k ∈ Ioo (0 : ℝ) 1) (τ : ℝ) :
    ContinuousOn (fun x => potential x k τ) (Icc (0 : ℝ) 1) := by
  have hm : Continuous fun x : ℝ => buyerMean x k := continuous_buyerMean hk.1.le
  rcases le_or_gt τ 0 with h0 | h0
  · exact (hm.sub continuous_const).continuousOn.congr fun x hx =>
      potential_of_le hx hk (h0.trans hx.1)
  rcases le_or_gt 1 τ with h1 | h1
  · exact (continuous_const.sub hm).continuousOn.congr fun x hx => potential_of_one_le hx hk h1
  · exact (continuous_potential_ite hk.1.le h0).continuousOn.congr fun x hx =>
      potential_eq_ite hx hk h1.le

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
