/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.PairInterior
import Auctions.Partnership.Scalar.Potential

/-!
# The scalar denominator as an expectation

For `x, y ∈ [0, 1]` and `0 < k < 1` let `V_x`, `V_y` be independent with the laws
`Extremal.powerMeasure x k`, `Extremal.powerMeasure y k`.

## Main statements

* `Extremal.integral_abs_powerMeasure`: `(1 - k) * E|V_x + V_y - 1| = Dxy x y k`, in the overlap
  case `x + y < 1`, in the ordered case `1 ≤ x + y`, and when `x` or `y` is `0` or `1`.
* `Extremal.integral_posPart_same_le`: `(1 - k) * E[(V_x - V_y)⁺] ≤ x ^ k * (1 - y ^ k)`, and
  `Extremal.integral_posPart_same_le_swap`, the same bound for `E[(V_y - V_x)⁺]` with the same
  order of integration.
* `Extremal.Dxy_self_eq_FB`: for `0 < x < 1 / 2`, `Dxy x x k = 2 * (1 - k) * FB (1 / 2) x k`,
  the closed form of the first best of the family of `Auctions.Partnership.Extremal.FirstBest`
  at equal shares, and `Extremal.Dxy_self_eq_firstBest`, the same identity with the first best
  `LawTwoPartner.firstBest (1 / 2)` of the two laws of the family.

The interior case of the first statement is `Extremal.integral_abs_buyerMeasure`.  When one of
the two laws is a point mass, the expectation is a potential at `0` or `1`
(`Extremal.potential_zero`, `Extremal.potential_one`).
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

open LawTwoPartner

variable {x y k : ℝ}

/-- For fixed `v`, `E|v + V_y - 1|` is the potential of `V_y` at `1 - v`. -/
theorem integral_abs_add_sub_one (y k v : ℝ) :
    ∫ s, |v + s - 1| ∂powerMeasure y k = potential y k (1 - v) := by
  unfold potential
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  show |v + s - 1| = |s - (1 - v)|
  congr 1
  ring

/-- The case `x = 0` of `integral_abs_powerMeasure`: `(1 - k) * E|V_y - 1| = Dxy 0 y k`.

Proof sketch.  `powerMeasure_zero`, `integral_dirac`, `integral_abs_add_sub_one` and
`potential_one hy hk` (after `sub_zero`) give `(1 - k) * (1 - buyerMean y k)` on the left, that
is `1 - k - y ^ k + k * y` (`buyerMean`, `field_simp`).  On the right unfold `Dxy` with
`Real.zero_rpow hk.1.ne'`, `sub_zero`, `Real.one_rpow`: if `0 + y < 1` the overlap formula is
`1 - k + k * y + y ^ k - 2 * y ^ k`; otherwise `y = 1` (`le_antisymm`) and both sides are `0`
(`Real.one_rpow`). -/
theorem integral_abs_powerMeasure_zero_left (hy : y ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂powerMeasure y k ∂powerMeasure 0 k = Dxy 0 y k := by
  have hk1 : 1 - k ≠ 0 := by linarith [hk.2]
  rw [powerMeasure_zero, integral_dirac, integral_abs_add_sub_one, sub_zero, potential_one hy hk,
    Dxy, buyerMean]
  simp only [Real.zero_rpow hk.1.ne', zero_add, sub_zero, Real.one_rpow, zero_mul, mul_zero,
    add_zero]
  split_ifs with h
  · field_simp
    ring
  · obtain rfl : y = 1 := le_antisymm hy.2 (not_lt.1 h)
    rw [Real.one_rpow]
    field_simp
    ring

/-- The case `x = 1` of `integral_abs_powerMeasure`: `(1 - k) * E[V_y] = Dxy 1 y k`.

Proof sketch.  `powerMeasure_one`, `integral_dirac`, `integral_abs_add_sub_one` and
`potential_zero hy hk` (after `sub_self`) give `(1 - k) * buyerMean y k = y ^ k - k * y`.  On the
right `1 + y < 1` fails (`0 ≤ y`), so `Dxy 1 y k = 1 ^ k + y ^ k - k * (1 + y) - 1 + k`;
`Real.one_rpow`, `field_simp`, `ring`. -/
theorem integral_abs_powerMeasure_one_left (hy : y ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂powerMeasure y k ∂powerMeasure 1 k = Dxy 1 y k := by
  have hk1 : 1 - k ≠ 0 := by linarith [hk.2]
  rw [powerMeasure_one, integral_dirac, integral_abs_add_sub_one, sub_self, potential_zero hy hk,
    Dxy, ite_eq_right (by linarith [hy.1]), buyerMean, Real.one_rpow]
  field_simp
  ring

/-- The case `y = 0` of `integral_abs_powerMeasure`: `(1 - k) * E|V_x - 1| = Dxy x 0 k`.

Proof sketch.  The inner integral is `|v + 0 - 1| = |v - 1|` (`powerMeasure_zero`,
`integral_dirac`, `add_zero`), so the outer integral is `potential x k 1 = 1 - buyerMean x k`
(`potential_one hx hk`).  On the right, as in `integral_abs_powerMeasure_zero_left`:
`Real.zero_rpow hk.1.ne'`, `sub_zero`, `Real.one_rpow`; if `x + 0 < 1` the overlap formula is
`1 - k + k * x + x ^ k - 2 * x ^ k`, otherwise `x = 1` and both sides are `0`. -/
theorem integral_abs_powerMeasure_zero_right (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂powerMeasure 0 k ∂powerMeasure x k = Dxy x 0 k := by
  have hk1 : 1 - k ≠ 0 := by linarith [hk.2]
  have h : (fun v : ℝ => ∫ s, |v + s - 1| ∂powerMeasure 0 k) = fun v => |v - 1| := by
    funext v
    rw [powerMeasure_zero, integral_dirac, add_zero]
  rw [h, ← potential, potential_one hx hk, Dxy, buyerMean]
  simp only [Real.zero_rpow hk.1.ne', add_zero, sub_zero, Real.one_rpow, zero_mul, mul_zero]
  split_ifs with h'
  · field_simp
    ring
  · obtain rfl : x = 1 := le_antisymm hx.2 (not_lt.1 h')
    rw [Real.one_rpow]
    field_simp
    ring

/-- The case `y = 1` of `integral_abs_powerMeasure`: `(1 - k) * E[V_x] = Dxy x 1 k`.

Proof sketch.  The inner integral is `|v + 1 - 1| = |v - 0|` (`powerMeasure_one`,
`integral_dirac`), so the outer integral is `potential x k 0 = buyerMean x k`
(`potential_zero hx hk`).  On the right `x + 1 < 1` fails, so
`Dxy x 1 k = x ^ k + 1 ^ k - k * (x + 1) - 1 + k`; `Real.one_rpow`, `field_simp`, `ring`. -/
theorem integral_abs_powerMeasure_one_right (hx : x ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂powerMeasure 1 k ∂powerMeasure x k = Dxy x 1 k := by
  have hk1 : 1 - k ≠ 0 := by linarith [hk.2]
  have h : (fun v : ℝ => ∫ s, |v + s - 1| ∂powerMeasure 1 k) = fun v => |v - 0| := by
    funext v
    rw [powerMeasure_one, integral_dirac, add_sub_cancel_right, sub_zero]
  rw [h, ← potential, potential_zero hx hk, Dxy, ite_eq_right (by linarith [hx.1]), buyerMean,
    Real.one_rpow]
  field_simp
  ring

/-- **Headline.**  For `x, y ∈ [0, 1]` and `0 < k < 1`, and independent `V_x`, `V_y` with the
power laws `powerMeasure x k`, `powerMeasure y k`:
`(1 - k) * E|V_x + V_y - 1| = Dxy x y k`.  This covers the overlap case `x + y < 1`, the ordered
case `1 ≤ x + y`, and the point masses `x, y ∈ {0, 1}`. -/
theorem integral_abs_powerMeasure (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂powerMeasure y k ∂powerMeasure x k = Dxy x y k := by
  rcases eq_zero_or_eq_one_or_mem_Ioo hx with rfl | rfl | hx'
  · exact integral_abs_powerMeasure_zero_left hy hk
  · exact integral_abs_powerMeasure_one_left hy hk
  · rcases eq_zero_or_eq_one_or_mem_Ioo hy with rfl | rfl | hy'
    · exact integral_abs_powerMeasure_zero_right hx hk
    · exact integral_abs_powerMeasure_one_right hx hk
    · rw [powerMeasure_of_mem_Ioo hx', powerMeasure_of_mem_Ioo hy']
      exact integral_abs_buyerMeasure hx' hy' hk

/-- For `v ∈ [0, 1]`: `E[(v - V_y)⁺] ≤ v * (1 - y ^ k)`, because `V_y = 1` with probability
`y ^ k` and `V_y ≥ 0`.

Proof sketch.  Let `g s = v * (1 - ({1} : Set ℝ).indicator 1 s)`.  For `s ∈ [0, 1]`,
`max (v - s) 0 ≤ g s`: at `s = 1` both sides are `0` (`v ≤ 1`), otherwise the right side is `v`
and `v - s ≤ v`, `0 ≤ v`.  `integral_mono_ae` along `ae_mem_unitInterval_powerMeasure hy hk`
(both sides integrable by `integrable_powerMeasure`).  The integral of `g` is
`v * (1 - (powerMeasure y k).real {1})` (`integral_const_mul`, `integral_sub`,
`integral_indicator_one (measurableSet_singleton 1)`, `probReal_univ`), and
`powerMeasure_real_singleton_one hy hk`. -/
theorem integral_posPart_sub_powerMeasure_le (hy : y ∈ Icc (0 : ℝ) 1) (hk : 0 < k) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) :
    ∫ s, max (v - s) 0 ∂powerMeasure y k ≤ v * (1 - y ^ k) := by
  have := isProbabilityMeasure_powerMeasure hy hk
  have hind : Integrable (({1} : Set ℝ).indicator (1 : ℝ → ℝ)) (powerMeasure y k) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton 1)
  have hg : Integrable (fun s => v - v * ({1} : Set ℝ).indicator (1 : ℝ → ℝ) s)
      (powerMeasure y k) := (integrable_const v).sub (hind.const_mul v)
  have hf : Integrable (fun s => max (v - s) 0) (powerMeasure y k) :=
    integrable_powerMeasure hy hk (C := 1) (by fun_prop) fun s hs => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hs.1, hv.2]) zero_le_one
  calc ∫ s, max (v - s) 0 ∂powerMeasure y k
      ≤ ∫ s, (v - v * ({1} : Set ℝ).indicator (1 : ℝ → ℝ) s) ∂powerMeasure y k := by
        refine integral_mono_ae hf hg ((ae_mem_unitInterval_powerMeasure hy hk).mono fun s hs => ?_)
        by_cases h1 : s = 1
        · subst h1
          simp only [indicator_of_mem (mem_singleton (1 : ℝ)), Pi.one_apply, mul_one, sub_self]
          exact max_le (by linarith [hv.2]) le_rfl
        · simp only [indicator_of_notMem (by simpa using h1 : s ∉ ({1} : Set ℝ)), mul_zero,
            sub_zero]
          exact max_le (by linarith [hs.1]) hv.1
    _ = v * (1 - y ^ k) := by
        rw [integral_sub (integrable_const v) (hind.const_mul v), integral_const_mul,
          integral_indicator_one (measurableSet_singleton 1), powerMeasure_real_singleton_one hy hk,
          integral_const]
        simp only [probReal_univ, one_smul]
        ring

/-- **Headline.**  For `x, y ∈ [0, 1]` and `0 < k < 1`, and independent `V_x`, `V_y` with the
power laws `powerMeasure x k`, `powerMeasure y k` (two laws with the same orientation, formula
(30) of the written proof):
`(1 - k) * E[(V_x - V_y)⁺] ≤ x ^ k * (1 - y ^ k)`.

Proof sketch.  `integral_mono_of_nonneg` for the outer integral: the inner integral is
nonnegative (`integral_nonneg`, `le_max_right`), it is at most `v * (1 - y ^ k)` for almost
every `v` (`ae_mem_unitInterval_powerMeasure hx hk.1`, `integral_posPart_sub_powerMeasure_le`),
and `v ↦ v * (1 - y ^ k)` is integrable (`integrable_powerMeasure`).  Then
`integral_mul_const`, `integral_id_powerMeasure hx hk`:
`(1 - k) * (buyerMean x k * (1 - y ^ k)) = (x ^ k - k * x) * (1 - y ^ k)` (`buyerMean`,
`field_simp`), at most `x ^ k * (1 - y ^ k)` because `0 ≤ k * x` and `y ^ k ≤ 1`
(`Real.rpow_le_one hy.1 hy.2 hk.1.le`); `nlinarith`. -/
theorem integral_posPart_same_le (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, max (v - s) 0 ∂powerMeasure y k ∂powerMeasure x k ≤
      x ^ k * (1 - y ^ k) := by
  have hk1 : 0 < 1 - k := by linarith [hk.2]
  have := isProbabilityMeasure_powerMeasure hx hk.1
  have hid : Integrable (fun v : ℝ => v) (powerMeasure x k) :=
    integrable_powerMeasure hx hk.1 (C := 1) (by fun_prop) fun v hv => by
      rw [abs_le]
      constructor <;> linarith [hv.1, hv.2]
  have hle : ∫ v, ∫ s, max (v - s) 0 ∂powerMeasure y k ∂powerMeasure x k ≤
      ∫ v, v * (1 - y ^ k) ∂powerMeasure x k :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun v => integral_nonneg fun s => le_max_right _ _)
      (hid.mul_const _)
      ((ae_mem_unitInterval_powerMeasure hx hk.1).mono fun v hv =>
        integral_posPart_sub_powerMeasure_le hy hk.1 hv)
  rw [integral_mul_const, integral_id_powerMeasure hx hk] at hle
  have hmean : (1 - k) * buyerMean x k = x ^ k - k * x := by
    rw [buyerMean]
    field_simp
  have hyk : y ^ k ≤ 1 := Real.rpow_le_one hy.1 hy.2 hk.1.le
  have hkx : 0 ≤ k * x := mul_nonneg hk.1.le hx.1
  calc (1 - k) * ∫ v, ∫ s, max (v - s) 0 ∂powerMeasure y k ∂powerMeasure x k
      ≤ (1 - k) * (buyerMean x k * (1 - y ^ k)) := mul_le_mul_of_nonneg_left hle hk1.le
    _ = (x ^ k - k * x) * (1 - y ^ k) := by rw [← mul_assoc, hmean]
    _ ≤ x ^ k * (1 - y ^ k) := by nlinarith

/-- `(v, s) ↦ (s - v)⁺` is integrable for the product of two power laws: it is at most
`|v| + |s|`, and each coordinate is bounded on the support. -/
theorem integrable_posPart_sub_prod (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : 0 < k) :
    Integrable (Function.uncurry fun v s : ℝ => max (s - v) 0)
      ((powerMeasure x k).prod (powerMeasure y k)) := by
  have := isProbabilityMeasure_powerMeasure hx hk
  have := isProbabilityMeasure_powerMeasure hy hk
  have habs : ∀ {z : ℝ}, z ∈ Icc (0 : ℝ) 1 → Integrable (fun v : ℝ => |v|) (powerMeasure z k) :=
    fun hz => integrable_powerMeasure hz hk (C := 1) (by fun_prop) fun v hv => by
      rw [abs_abs, abs_le]
      constructor <;> linarith [hv.1, hv.2]
  have hsum : Integrable (fun p : ℝ × ℝ => |p.1| + |p.2|)
      ((powerMeasure x k).prod (powerMeasure y k)) :=
    ((habs hx).comp_fst (powerMeasure y k)).add ((habs hy).comp_snd (powerMeasure x k))
  refine hsum.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
  show ‖max (p.2 - p.1) 0‖ ≤ |p.1| + |p.2|
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  refine max_le ?_ (by positivity)
  linarith [le_abs_self p.2, neg_abs_le p.1]

/-- The bound of `integral_posPart_same_le` for the reverse positive part, with the same order
of integration (`V_x` outside): `(1 - k) * E[(V_y - V_x)⁺] ≤ y ^ k * (1 - x ^ k)`.  This is
`integral_posPart_same_le` with `x` and `y` exchanged, after the order of integration is
exchanged (`integral_integral_swap`). -/
theorem integral_posPart_same_le_swap (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ v, ∫ s, max (s - v) 0 ∂powerMeasure y k ∂powerMeasure x k ≤
      y ^ k * (1 - x ^ k) := by
  have := isProbabilityMeasure_powerMeasure hx hk.1
  have := isProbabilityMeasure_powerMeasure hy hk.1
  rw [integral_integral_swap (integrable_posPart_sub_prod hx hy hk.1)]
  exact integral_posPart_same_le hy hx hk

/-- Consistency with the family of `Auctions.Partnership.Extremal.FirstBest`: for
`0 < x < 1 / 2` the diagonal value `Dxy x x k` is `2 * (1 - k)` times the closed form
`FB (1 / 2) x k` of the first best at equal shares.  This is an identity between closed forms;
`Dxy_self_eq_firstBest` states it for the first best itself. -/
theorem Dxy_self_eq_FB (hx : 0 < x) (hx2 : x < 1 / 2) (hk : k ∈ Ioo (0 : ℝ) 1) :
    Dxy x x k = 2 * (1 - k) * FB (1 / 2) x k := by
  rw [Dxy_eq_means_of_lt hx hx hk.2 (by linarith), revPair_self, FB, meanGap]
  ring

/-- For `0 < x < 1 / 2` the diagonal value `Dxy x x k` is `2 * (1 - k)` times the first-best
gains at equal shares of the two laws of the family, `buyerLaw x` and `sellerLaw x`
(`firstBest_family`). -/
theorem Dxy_self_eq_firstBest (hx : 0 < x) (hx2 : x < 1 / 2) (hk : k ∈ Ioo (0 : ℝ) 1) :
    Dxy x x k = 2 * (1 - k) *
      firstBest (1 / 2) (buyerLaw hx (hx2.trans one_half_lt_one) hk.1)
        (sellerLaw hx (hx2.trans one_half_lt_one) hk.1) := by
  rw [firstBest_family hx (hx2.trans one_half_lt_one) hk.1 hx2 hk.2 (1 / 2)]
  exact Dxy_self_eq_FB hx hx2 hk

/-- Sanity check: with two point masses at `0` the expectation is `E|0 + 0 - 1| = 1`, and
`Dxy 0 0 k = 1 - k`. -/
example (hk : k ∈ Ioo (0 : ℝ) 1) : Dxy 0 0 k = 1 - k := by
  rw [← integral_abs_powerMeasure (left_mem_Icc.2 zero_le_one) (left_mem_Icc.2 zero_le_one) hk]
  simp

/-- Sanity check: the first best of the family at equal shares is half of `E|V_x + V_x' - 1|`
for two independent copies. -/
example (hx : 0 < x) (hx2 : x < 1 / 2) (hk : k ∈ Ioo (0 : ℝ) 1) :
    ∫ v, ∫ s, |v + s - 1| ∂powerMeasure x k ∂powerMeasure x k = 2 * FB (1 / 2) x k := by
  have h := integral_abs_powerMeasure (x := x) (y := x) ⟨hx.le, by linarith⟩
    ⟨hx.le, by linarith⟩ hk
  rw [Dxy_self_eq_FB hx hx2 hk] at h
  have h1 : (1 - k) ≠ 0 := by linarith [hk.2]
  have h2 : (1 - k) * ∫ v, ∫ s, |v + s - 1| ∂powerMeasure x k ∂powerMeasure x k =
      (1 - k) * (2 * FB (1 / 2) x k) := by rw [h]; ring
  exact mul_left_cancel₀ h1 h2

end Extremal

end Auctions
