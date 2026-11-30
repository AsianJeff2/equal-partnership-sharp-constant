/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Rent
import Auctions.Partnership.Extremal.Cdf
import Auctions.Partnership.Extremal.Moments

/-!
# An explicit family of pairs of value laws: the upper bound on the second best

For the family of `Auctions.Partnership.Extremal.Law` and every share `q ∈ [0, 1]` of partner
`0`, the second best is at most `UB q x k = (A ^ 2 - q * (2 * A - 1)) / (1 - k)`, `A = x ^ k`
(`Extremal.secondBest_le_UB`).  The bound holds for every Bayesian incentive compatible, interim
individually rational, ex post budget balanced mechanism (`Extremal.gains_le_UB`), by weak
duality:

1. the rent inequality (`LawTwoPartner.rent_inequality`), with the tails
   `P(v₀ ≥ s) = (x / s) ^ k = (s / k) * density x k s` and
   `P(v₁ < s) = (x / (1 - s)) ^ k`, becomes
   `E[(w₀(v₀) + w₁(v₁)) * (y - q)] ≤ k * gains`, where `y` is partner `0`'s final share,
   `w₀ = buyerWeight` and `w₁ = sellerWeight` (`integral_weight_le`);
2. hence `(1 - k) * gains ≤ E[(y - q) * β]` with `β = (v₀ - v₁) - w₀(v₀) - w₁(v₁)`
   (`one_sub_mul_gains_le`), which on the type box equals `1{v₀ = 1} + 1{v₁ = 0} - 1`;
3. pointwise, `(y - q) * β ≤ 1{v₀ = 1} * 1{v₁ = 0} - q * (1{v₀ = 1} + 1{v₁ = 0} - 1)` for
   `0 ≤ y ≤ 1` (`pointwise_le`), and the expectation of the right side is
   `A ^ 2 - q * (2 * A - 1)` (`integral_atoms`).
-/

open MeasureTheory Function Set

namespace Auctions

namespace Extremal

open LawTwoPartner

/-- The four cases of the multiplier argument: for `a ≤ 1`, `0 ≤ b` and `0 ≤ y ≤ 1`,
`(y - q) * ((a - b) - w₀(a) - w₁(b)) ≤ 1{a = 1} * 1{b = 0} - q * (1{a = 1} + 1{b = 0} - 1)`.
The bracket on the left is `1` when `a = 1` and `b = 0`, `0` when exactly one of the two holds,
and `-1` otherwise. -/
theorem pointwise_le {a b y : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (q : ℝ) :
    (y - q) * ((a - b) - (buyerWeight a + sellerWeight b)) ≤
      buyerAtom a * sellerAtom b - q * (buyerAtom a + sellerAtom b - 1) := by
  have bw : ∀ t : ℝ, t < 1 → buyerWeight t = t := fun t ht => by simp [buyerWeight, ht]
  have ba : ∀ t : ℝ, t < 1 → buyerAtom t = 0 := fun t ht => by simp [buyerAtom, ht.ne]
  have sw : ∀ t : ℝ, 0 < t → sellerWeight t = 1 - t := fun t ht => by simp [sellerWeight, ht]
  have sa : ∀ t : ℝ, 0 < t → sellerAtom t = 0 := fun t ht => by simp [sellerAtom, ht.ne']
  have bw1 : buyerWeight 1 = 0 := by simp [buyerWeight]
  have ba1 : buyerAtom 1 = 1 := by simp [buyerAtom]
  have sw0 : sellerWeight 0 = 0 := by simp [sellerWeight]
  have sa0 : sellerAtom 0 = 1 := by simp [sellerAtom]
  rcases ha.lt_or_eq with h | rfl <;> rcases hb.lt_or_eq with h' | rfl
  · rw [bw a h, sw b h', ba a h, sa b h']
    nlinarith
  · rw [bw a h, sw0, ba a h, sa0]
    nlinarith
  · rw [bw1, sw b h', ba1, sa b h']
    nlinarith
  · rw [bw1, sw0, ba1, sa0]
    nlinarith

/-- For every pair of laws and every mechanism: a measurable function of the profile that is
bounded on the type box, multiplied by partner `0`'s net share `y - r`, is integrable for the
prior. -/
theorem integrable_mul_alloc_sub {r : ℝ} {L₀ L₁ : ValueLaw} (M : Mechanism (env r L₀ L₁))
    {g : (Fin 2 → ℝ) → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ θ ∈ (env r L₀ L₁).typeBox, |g θ| ≤ C) :
    Integrable (fun θ => g θ * ((M.alloc θ : ℝ) - r)) (prior L₀ L₁) := by
  refine (env r L₀ L₁).integrable_of_abs_le_on_typeBox (B := C * (1 + |r|))
    (hg.mul ((continuous_subtype_val.measurable.comp M.measurable_alloc).sub_const r)) ?_
  intro θ hθ
  have h0 := (M.alloc θ).2.1
  have h1 := (M.alloc θ).2.2
  have hy : |(M.alloc θ : ℝ) - r| ≤ 1 + |r| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg h0]
    linarith
  rw [abs_mul]
  exact mul_le_mul (hC θ hθ) hy (abs_nonneg _) ((abs_nonneg _).trans (hC θ hθ))

variable {q x k : ℝ} (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k)

/-- Partner `0`'s side of the rent inequality as an expectation: since
`(x / s) ^ k = (s / k) * density x k s` on `(x, 1)`,
`∫ s in x..1, Q₀ s * (x / s) ^ k = (1 / k) * E[w₀(v₀) * (y - q)]`.

Proof sketch.  `integral_prior_mul_slope_zero M` with `g = buyerWeight` (`measurable_buyerWeight`;
`|buyerWeight s| ≤ 1` on `Icc x 1` by `abs_buyerWeight_le_one`) turns the right side into
`(1 / k) * ∫ s, buyerWeight s * Q₀ s ∂buyerMeasure x k`.  Apply `integral_buyerMeasure` (the
integrand is bounded on `Icc x 1` by `Environment.exists_abs_interimSlope_le`, measurable by
`Environment.measurable_interimSlope _ M.measurable_alloc 0`; integrable by `Integrable.of_bound`
with `ValueLaw.ae_mem_Icc`).  The atom term vanishes (`buyerWeight 1 = 0`).  On `Ioo x 1`,
`buyerWeight s * Q₀ s * density x k s = k * (Q₀ s * (x / s) ^ k)`
(`Real.div_rpow hx.le`, `Real.rpow_sub_one`/`Real.rpow_add` for `s > 0`, `field_simp`).  Pull
out `k` (`integral_const_mul`), and identify the set integral over `Ioo x 1` with the interval
integral (`intervalIntegral.integral_of_le hx1.le`, `integral_Ioc_eq_integral_Ioo`). -/
theorem integral_slope_tail_zero
    (M : Mechanism (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk))) :
    ∫ s in x..1, (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).interimSlope M.alloc 0 s *
        (x / s) ^ k =
      (1 / k) * ∫ θ, buyerWeight (θ 0) * ((M.alloc θ : ℝ) - q)
        ∂prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) := by
  obtain ⟨B, hB⟩ := (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).exists_abs_interimSlope_le
    M.alloc 0
  set Q := (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).interimSlope M.alloc 0 with hQ
  have hQm : Measurable Q :=
    (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).measurable_interimSlope M.measurable_alloc 0
  rw [integral_prior_mul_slope_zero M measurable_buyerWeight (C := 1)
    (fun s hs => abs_buyerWeight_le_one (hx.le.trans hs.1))]
  have hint : Integrable (fun s => buyerWeight s * Q s) (buyerLaw hx hx1 hk).law := by
    refine Integrable.of_bound ((measurable_buyerWeight.mul hQm).aestronglyMeasurable) B ?_
    filter_upwards [(buyerLaw hx hx1 hk).ae_mem_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_buyerWeight_le_one (hx.le.trans hs.1)
    have h2 := hB s
    nlinarith [abs_nonneg (buyerWeight s), abs_nonneg (Q s)]
  change _ = (1 / k) * ∫ s, buyerWeight s * Q s ∂buyerMeasure x k
  rw [integral_buyerMeasure hx hk hint]
  have hw1 : buyerWeight 1 = 0 := by simp [buyerWeight]
  rw [hw1, zero_mul, mul_zero, add_zero]
  rw [intervalIntegral.integral_of_le hx1.le, integral_Ioc_eq_integral_Ioo]
  have hc : ∫ s in Ioo x 1, buyerWeight s * Q s * density x k s =
      ∫ s in Ioo x 1, k * (Q s * (x / s) ^ k) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs0 : 0 < s := hx.trans hs.1
    simp only [buyerWeight, hs.2, ite_true, density]
    rw [Real.rpow_sub_one hs0.ne', Real.rpow_neg hs0.le, Real.div_rpow hx.le hs0.le]
    field_simp
  rw [hc, integral_const_mul]
  field_simp

/-- Partner `1`'s side of the rent inequality as an expectation:
`-∫ s in 0..(1 - x), Q₁ s * (x / (1 - s)) ^ k = (1 / k) * E[w₁(v₁) * (y - q)]`.

Proof sketch.  `integral_prior_mul_slope_one M` with `g = sellerWeight` (`measurable_sellerWeight`,
`abs_sellerWeight_le_one` on `Icc 0 (1 - x)`) gives
`-(1 / k) * ∫ s, sellerWeight s * Q₁ s ∂sellerMeasure x k` on the right.  Apply
`integral_sellerMeasure_eq` (integrability as in `integral_slope_tail_zero`): the atom term
vanishes (`sellerWeight 0 = 0`), and on `Ioo 0 (1 - x)`,
`sellerWeight s * Q₁ s * density x k (1 - s) = k * (Q₁ s * (x / (1 - s)) ^ k)`.  Finish as in
`integral_slope_tail_zero` (`intervalIntegral.integral_of_le`, `integral_Ioc_eq_integral_Ioo`,
`integral_const_mul`, `ring`). -/
theorem integral_slope_tail_one
    (M : Mechanism (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk))) :
    -∫ s in (0 : ℝ)..(1 - x),
        (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).interimSlope M.alloc 1 s *
          (x / (1 - s)) ^ k =
      (1 / k) * ∫ θ, sellerWeight (θ 1) * ((M.alloc θ : ℝ) - q)
        ∂prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) := by
  obtain ⟨B, hB⟩ := (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).exists_abs_interimSlope_le
    M.alloc 1
  set Q := (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).interimSlope M.alloc 1 with hQ
  have hQm : Measurable Q :=
    (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).measurable_interimSlope M.measurable_alloc 1
  have hle : ∀ s ∈ Icc (sellerLaw hx hx1 hk).lo (sellerLaw hx hx1 hk).hi, s ≤ 1 := fun s hs => by
    have h := hs.2
    change s ≤ 1 - x at h
    linarith
  rw [integral_prior_mul_slope_one M measurable_sellerWeight (C := 1)
    (fun s hs => abs_sellerWeight_le_one (hle s hs))]
  have hint : Integrable (fun s => sellerWeight s * Q s) (sellerLaw hx hx1 hk).law := by
    refine Integrable.of_bound ((measurable_sellerWeight.mul hQm).aestronglyMeasurable) B ?_
    filter_upwards [(sellerLaw hx hx1 hk).ae_mem_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := abs_sellerWeight_le_one (hle s hs)
    have h2 := hB s
    nlinarith [abs_nonneg (sellerWeight s), abs_nonneg (Q s)]
  change _ = (1 / k) * -∫ s, sellerWeight s * Q s ∂sellerMeasure x k
  rw [integral_sellerMeasure_eq hx hx1 hk hint]
  have hw0 : sellerWeight 0 = 0 := by simp [sellerWeight]
  rw [hw0, zero_mul, mul_zero, add_zero]
  have h01 : (0 : ℝ) ≤ 1 - x := by linarith
  rw [intervalIntegral.integral_of_le h01, integral_Ioc_eq_integral_Ioo]
  have hc : ∫ s in Ioo 0 (1 - x), sellerWeight s * Q s * density x k (1 - s) =
      ∫ s in Ioo 0 (1 - x), k * (Q s * (x / (1 - s)) ^ k) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hs0 : 0 < 1 - s := by linarith [hs.2]
    simp only [sellerWeight, hs.1, ite_true, density]
    rw [Real.rpow_sub_one hs0.ne', Real.rpow_neg hs0.le, Real.div_rpow hx.le hs0.le]
    field_simp
  rw [hc, integral_const_mul]
  field_simp

/-- The rent inequality for the family: `E[(w₀(v₀) + w₁(v₁)) * (y - q)] ≤ k * gains`.

Proof sketch.  `rent_inequality M hBIC hIR hBB`, whose bounds are `x..1` and `0..(1 - x)` by
`rfl`.  Replace the tails: `intervalIntegral.integral_congr` with `buyerMeasure_real_Ici` on
`uIcc x 1 = Icc x 1`, and for partner `1` `intervalIntegral.integral_of_le` with
`setIntegral_congr_fun measurableSet_Ioc` and `sellerMeasure_real_Iio`.  Then
`integral_slope_tail_zero`, `integral_slope_tail_one`; expand `(w₀ + w₁) * (y - q)` with
`add_mul` and `integral_add` (both terms integrable by `integrable_mul_alloc_sub`, with
`measurable_buyerWeight`, `measurable_sellerWeight` composed with `measurable_pi_apply` and the
bounds `abs_buyerWeight_le_one`, `abs_sellerWeight_le_one` on the type box, see
`mem_typeBox_iff`); multiply by `k > 0`. -/
theorem integral_weight_le
    (M : Mechanism (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)))
    (hBIC : M.IsBIC) (hIR : M.IsIR) (hBB : M.IsBudgetBalanced) :
    ∫ θ, (buyerWeight (θ 0) + sellerWeight (θ 1)) * ((M.alloc θ : ℝ) - q)
        ∂prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) ≤
      k * gains q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) M.alloc := by
  have hr := rent_inequality M hBIC hIR hBB
  have e0 : (∫ s in (buyerLaw hx hx1 hk).lo..(buyerLaw hx hx1 hk).hi,
      (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).interimSlope M.alloc 0 s *
        (buyerLaw hx hx1 hk).law.real (Ici s)) =
      ∫ s in x..1, (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).interimSlope M.alloc 0 s *
        (x / s) ^ k := by
    change (∫ s in x..1, _ * (buyerMeasure x k).real (Ici s)) = _
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hx1.le] at hs
    rw [buyerMeasure_real_Ici hx hx1 hk hs]
  have e1 : (∫ s in (sellerLaw hx hx1 hk).lo..(sellerLaw hx hx1 hk).hi,
      (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).interimSlope M.alloc 1 s *
        (sellerLaw hx hx1 hk).law.real (Iio s)) =
      ∫ s in (0 : ℝ)..(1 - x),
        (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).interimSlope M.alloc 1 s *
          (x / (1 - s)) ^ k := by
    change (∫ s in (0 : ℝ)..(1 - x), _ * (sellerMeasure x k).real (Iio s)) = _
    have h01 : (0 : ℝ) ≤ 1 - x := by linarith
    rw [intervalIntegral.integral_of_le h01, intervalIntegral.integral_of_le h01]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [sellerMeasure_real_Iio hx hx1 hk hs]
  rw [e0, e1, integral_slope_tail_zero hx hx1 hk M] at hr
  have h1 := integral_slope_tail_one hx hx1 hk M
  have hbox : ∀ θ ∈ (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).typeBox,
      θ 0 ∈ Icc x 1 ∧ θ 1 ∈ Icc 0 (1 - x) := fun θ hθ => mem_typeBox_iff.1 hθ
  have i0 : Integrable (fun θ : Fin 2 → ℝ => buyerWeight (θ 0) * ((M.alloc θ : ℝ) - q))
      (prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)) :=
    integrable_mul_alloc_sub M (measurable_buyerWeight.comp (measurable_pi_apply 0)) (C := 1)
      fun θ hθ => abs_buyerWeight_le_one (by linarith [(hbox θ hθ).1.1])
  have i1 : Integrable (fun θ : Fin 2 → ℝ => sellerWeight (θ 1) * ((M.alloc θ : ℝ) - q))
      (prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)) :=
    integrable_mul_alloc_sub M (measurable_sellerWeight.comp (measurable_pi_apply 1)) (C := 1)
      fun θ hθ => abs_sellerWeight_le_one (by linarith [(hbox θ hθ).2.2])
  have hsum : (∫ θ, (buyerWeight (θ 0) + sellerWeight (θ 1)) * ((M.alloc θ : ℝ) - q)
      ∂prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)) =
      (∫ θ, buyerWeight (θ 0) * ((M.alloc θ : ℝ) - q)
        ∂prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)) +
      ∫ θ, sellerWeight (θ 1) * ((M.alloc θ : ℝ) - q)
        ∂prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) := by
    rw [← integral_add i0 i1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ => add_mul _ _ _)
  rw [hsum]
  set A := ∫ θ, buyerWeight (θ 0) * ((M.alloc θ : ℝ) - q)
    ∂prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)
  set B := ∫ θ, sellerWeight (θ 1) * ((M.alloc θ : ℝ) - q)
    ∂prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)
  have h2 : (1 / k) * (A + B) ≤ gains q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) M.alloc := by
    linarith
  calc A + B = k * ((1 / k) * (A + B)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 hk.le

/-- The pointwise bound of `pointwise_le`, as a function of the profile, is integrable for the
prior of the family. -/
theorem integrable_atoms (q : ℝ) :
    Integrable (fun θ : Fin 2 → ℝ => buyerAtom (θ 0) * sellerAtom (θ 1) -
        q * (buyerAtom (θ 0) + sellerAtom (θ 1) - 1))
      (prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)) := by
  have m0 : Measurable fun θ : Fin 2 → ℝ => buyerAtom (θ 0) :=
    measurable_buyerAtom.comp (measurable_pi_apply 0)
  have m1 : Measurable fun θ : Fin 2 → ℝ => sellerAtom (θ 1) :=
    measurable_sellerAtom.comp (measurable_pi_apply 1)
  refine (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).integrable_of_abs_le_on_typeBox
    (B := 1 + |q| * 3) ((m0.mul m1).sub (((m0.add m1).sub_const 1).const_mul q)) ?_
  intro θ _
  have ha := abs_buyerAtom_le_one (θ 0)
  have hb := abs_sellerAtom_le_one (θ 1)
  have h1 : |buyerAtom (θ 0) * sellerAtom (θ 1)| ≤ 1 := by
    rw [abs_mul]
    have h := mul_le_mul ha hb (abs_nonneg _) zero_le_one
    rwa [one_mul] at h
  have h2 : |buyerAtom (θ 0) + sellerAtom (θ 1) - 1| ≤ 3 := by
    refine (abs_sub _ _).trans ?_
    have := abs_add_le (buyerAtom (θ 0)) (sellerAtom (θ 1))
    rw [abs_one]
    linarith
  refine (abs_sub _ _).trans (add_le_add h1 ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg q)

/-- The expectation of the pointwise bound:
`E[1{v₀ = 1} * 1{v₁ = 0} - q * (1{v₀ = 1} + 1{v₁ = 0} - 1)] = A ^ 2 - q * (2 * A - 1)`.

Proof sketch.  `integral_sub`, `integral_const_mul`; the product by `integral_prior_mul` with
`integral_buyerAtom`, `integral_sellerAtom` (`sq`); the sum by `integral_prior_add_eval` applied
to `buyerAtom` and `fun t => sellerAtom t - 1` (`integral_sub`, `integral_const`,
`probReal_univ`).  Integrability: `integrable_atoms` for the whole integrand; the atoms are
bounded measurable functions for each law (`Integrable.of_bound` with `measurable_buyerAtom`,
`measurable_sellerAtom`, `abs_buyerAtom_le_one`, `abs_sellerAtom_le_one`), products by
`integrable_prior_mul`. -/
theorem integral_atoms (q : ℝ) :
    ∫ θ, (buyerAtom (θ 0) * sellerAtom (θ 1) -
        q * (buyerAtom (θ 0) + sellerAtom (θ 1) - 1))
        ∂prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) =
      (x ^ k) ^ 2 - q * (2 * x ^ k - 1) := by
  have h₀ : IsProbabilityMeasure (buyerMeasure x k) := isProbabilityMeasure_buyerMeasure hx hx1 hk
  have h₁ : IsProbabilityMeasure (sellerMeasure x k) :=
    (sellerLaw hx hx1 hk).isProbabilityMeasure_law
  have ia : Integrable buyerAtom (buyerLaw hx hx1 hk).law :=
    integrable_buyerMeasure hx hx1 hk measurable_buyerAtom abs_buyerAtom_le_one
  have ib : Integrable sellerAtom (sellerLaw hx hx1 hk).law :=
    Integrable.of_bound measurable_sellerAtom.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs]; exact abs_sellerAtom_le_one t)
  have ib' : Integrable (fun t => sellerAtom t - 1) (sellerLaw hx hx1 hk).law :=
    ib.sub (integrable_const 1)
  have hsplit : (fun θ : Fin 2 → ℝ => buyerAtom (θ 0) * sellerAtom (θ 1) -
      q * (buyerAtom (θ 0) + sellerAtom (θ 1) - 1)) = fun θ => buyerAtom (θ 0) * sellerAtom (θ 1) -
      q * (buyerAtom (θ 0) + (fun t => sellerAtom t - 1) (θ 1)) := by
    funext θ; ring
  rw [hsplit, integral_sub (integrable_prior_mul _ _ ia ib)
      ((integrable_prior_add_eval _ _ ia ib').const_mul q),
    integral_const_mul, integral_prior_mul, integral_prior_add_eval _ _ ia ib',
    integral_sub ib (integrable_const 1)]
  change (∫ s, buyerAtom s ∂buyerMeasure x k) * (∫ v, sellerAtom v ∂sellerMeasure x k) -
    q * ((∫ s, buyerAtom s ∂buyerMeasure x k) + ((∫ v, sellerAtom v ∂sellerMeasure x k) -
      ∫ _v, (1 : ℝ) ∂sellerMeasure x k)) = _
  rw [integral_buyerAtom hx hx1 hk, integral_sellerAtom hx hx1 hk, integral_const, probReal_univ]
  simp only [smul_eq_mul, one_mul]
  ring

/-- The multiplier step: for every Bayesian incentive compatible, interim individually rational,
ex post budget balanced mechanism for the family,
`(1 - k) * gains ≤ E[(y - q) * ((v₀ - v₁) - w₀(v₀) - w₁(v₁))]`.

Proof sketch.  `gains q L₀ L₁ M.alloc = ∫ θ, (y θ - q) * (θ 0 - θ 1)` (`gains_eq_integral_mul`).
The two functions `θ ↦ (θ 0 - θ 1) * (y θ - q)` and
`θ ↦ (buyerWeight (θ 0) + sellerWeight (θ 1)) * (y θ - q)` are integrable by
`integrable_mul_alloc_sub` (measurable by `measurable_pi_apply`, `measurable_buyerWeight`,
`measurable_sellerWeight`; on the type box, `mem_typeBox_iff`, `θ 0 ∈ Icc x 1` and
`θ 1 ∈ Icc 0 (1 - x)`, so the first factors are bounded by `2`, using `abs_buyerWeight_le_one`
and `abs_sellerWeight_le_one`).  Hence the right side is the difference of their integrals
(`integral_sub`, after `integral_congr_ae` with `ring`); the first is the gains and the second
is at most `k * gains` by `integral_weight_le`; `linarith`. -/
theorem one_sub_mul_gains_le
    (M : Mechanism (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)))
    (hBIC : M.IsBIC) (hIR : M.IsIR) (hBB : M.IsBudgetBalanced) :
    (1 - k) * gains q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) M.alloc ≤
      ∫ θ, ((M.alloc θ : ℝ) - q) *
          ((θ 0 - θ 1) - (buyerWeight (θ 0) + sellerWeight (θ 1)))
        ∂prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) := by
  have hw := integral_weight_le hx hx1 hk M hBIC hIR hBB
  have hbox : ∀ θ ∈ (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).typeBox,
      θ 0 ∈ Icc x 1 ∧ θ 1 ∈ Icc 0 (1 - x) := fun θ hθ => mem_typeBox_iff.1 hθ
  have i1 : Integrable (fun θ : Fin 2 → ℝ => (θ 0 - θ 1) * ((M.alloc θ : ℝ) - q))
      (prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)) := by
    refine integrable_mul_alloc_sub M ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
      (C := 1) fun θ hθ => ?_
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hbox θ hθ
    rw [abs_le]; constructor <;> linarith
  have i2 : Integrable (fun θ : Fin 2 → ℝ =>
      (buyerWeight (θ 0) + sellerWeight (θ 1)) * ((M.alloc θ : ℝ) - q))
      (prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)) := by
    refine integrable_mul_alloc_sub M
      ((measurable_buyerWeight.comp (measurable_pi_apply 0)).add
        (measurable_sellerWeight.comp (measurable_pi_apply 1))) (C := 2) fun θ hθ => ?_
    obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hbox θ hθ
    have h0 := abs_buyerWeight_le_one (t := θ 0) (by linarith)
    have h1 := abs_sellerWeight_le_one (t := θ 1) (by linarith)
    exact (abs_add_le _ _).trans (by linarith)
  have heq : (fun θ : Fin 2 → ℝ => ((M.alloc θ : ℝ) - q) *
      ((θ 0 - θ 1) - (buyerWeight (θ 0) + sellerWeight (θ 1)))) =
      fun θ => (θ 0 - θ 1) * ((M.alloc θ : ℝ) - q) -
        (buyerWeight (θ 0) + sellerWeight (θ 1)) * ((M.alloc θ : ℝ) - q) := by
    funext θ; ring
  have hg : gains q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) M.alloc =
      ∫ θ, (θ 0 - θ 1) * ((M.alloc θ : ℝ) - q)
        ∂prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) := by
    rw [gains_eq_integral_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun θ => mul_comm _ _)
  rw [heq, integral_sub i1 i2, ← hg]
  linarith

/-- Every Bayesian incentive compatible, interim individually rational, ex post budget balanced
mechanism for the family has gains at most `UB q x k`.

Proof sketch.  By `one_sub_mul_gains_le`, `(1 - k) * G` is at most the integral of
`(y θ - q) * ((θ 0 - θ 1) - (buyerWeight (θ 0) + sellerWeight (θ 1)))`, where
`G = gains q L₀ L₁ M.alloc`.  `integral_mono_ae` with `Environment.ae_mem_typeBox` and
`pointwise_le` (on the type box `θ 0 ≤ 1` and `0 ≤ θ 1` by `mem_typeBox_iff`; `0 ≤ y ≤ 1` from
`(M.alloc θ).2`) bounds this by the integral of `integral_atoms`, so
`(1 - k) * G ≤ (x ^ k) ^ 2 - q * (2 * x ^ k - 1)`.  Unfold `UB` and use
`le_div_iff₀ (sub_pos.2 hk1)`.  Integrability for `integral_mono_ae`: the left integrand by
`integrable_mul_alloc_sub` (after `mul_comm`; bound `3` on the type box as in
`one_sub_mul_gains_le`), the right one by `integrable_atoms`. -/
theorem gains_le_UB
    (M : Mechanism (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)))
    (hk1 : k < 1) (hBIC : M.IsBIC) (hIR : M.IsIR) (hBB : M.IsBudgetBalanced) :
    gains q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) M.alloc ≤ UB q x k := by
  have h1 := one_sub_mul_gains_le hx hx1 hk M hBIC hIR hBB
  have hbox : ∀ θ ∈ (env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).typeBox,
      θ 0 ∈ Icc x 1 ∧ θ 1 ∈ Icc 0 (1 - x) := fun θ hθ => mem_typeBox_iff.1 hθ
  have i1 : Integrable (fun θ : Fin 2 → ℝ => ((M.alloc θ : ℝ) - q) *
      ((θ 0 - θ 1) - (buyerWeight (θ 0) + sellerWeight (θ 1))))
      (prior (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)) := by
    have h := integrable_mul_alloc_sub M
      (g := fun θ => (θ 0 - θ 1) - (buyerWeight (θ 0) + sellerWeight (θ 1)))
      (((measurable_pi_apply 0).sub (measurable_pi_apply 1)).sub
        ((measurable_buyerWeight.comp (measurable_pi_apply 0)).add
          (measurable_sellerWeight.comp (measurable_pi_apply 1)))) (C := 3) fun θ hθ => by
      obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hbox θ hθ
      have h0 := abs_buyerWeight_le_one (t := θ 0) (by linarith)
      have h1 := abs_sellerWeight_le_one (t := θ 1) (by linarith)
      have h2 : |θ 0 - θ 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      exact (abs_sub _ _).trans ((add_le_add h2 (abs_add_le _ _)).trans (by linarith))
    simpa only [mul_comm] using h
  have h2 := integral_mono_ae i1 (integrable_atoms hx hx1 hk q)
    ((env q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk)).ae_mem_typeBox.mono fun θ hθ => by
      obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩⟩ := hbox θ hθ
      exact pointwise_le a1 b0 (M.alloc θ).2.1 (M.alloc θ).2.2 q)
  rw [integral_atoms hx hx1 hk q] at h2
  unfold UB
  rw [le_div_iff₀ (sub_pos.2 hk1)]
  linarith

/-- **Headline.**  For the family with parameters `0 < x < 1`, `0 < k < 1` and every share
`q ∈ [0, 1]` of partner `0`, the second-best gains are at most
`UB q x k = ((x ^ k) ^ 2 - q * (2 * x ^ k - 1)) / (1 - k)`. -/
theorem secondBest_le_UB (hk1 : k < 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    secondBest q (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) ≤ UB q x k :=
  csSup_le (feasibleGains_nonempty _ _ hq) (by
    rintro g ⟨M, hBIC, hIR, hBB, rfl⟩
    exact gains_le_UB hx hx1 hk M hk1 hBIC hIR hBB)

/-- Sanity check: the multiplier bracket is `1` at the two atoms, `0` when exactly one partner
is at his atom, and `-1` otherwise. -/
example :
    ((1 : ℝ) - 0) - (buyerWeight 1 + sellerWeight 0) = 1 ∧
      ((1 : ℝ) - 1 / 2) - (buyerWeight 1 + sellerWeight (1 / 2)) = 0 ∧
      ((1 / 2 : ℝ) - 1 / 4) - (buyerWeight (1 / 2) + sellerWeight (1 / 4)) = -1 := by
  unfold buyerWeight sellerWeight
  norm_num

end Extremal

end Auctions
