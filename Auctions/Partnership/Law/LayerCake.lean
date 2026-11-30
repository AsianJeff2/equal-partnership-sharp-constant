/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.Prior
import Auctions.Partnership.Law.Relabel
import Auctions.Probability.CdfLeft

/-!
# A weighted layer-cake formula for two independent value laws

For bounded measurable weights `φ`, `ψ` and an interval `[c, d]` that carries both laws,
`E[φ(v₀) ψ(v₁) (v₁ - v₀)⁺] = ∫ z in c..d, E[φ(v₀) 1{v₀ ≤ z}] * E[ψ(v₁) 1{z < v₁}]`.
With `φ = ψ = 1` this expresses the first best at the shares `1` and `1/2` through the two
distribution functions.  No density is assumed.

## Main statements

* `LawTwoPartner.max_sub_eq_intervalIntegral`, `LawTwoPartner.integral_mul_mul_max`.
* `LawTwoPartner.firstBest_one_eq_intervalIntegral`,
  `LawTwoPartner.firstBest_half_eq_intervalIntegral`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (L₀ L₁ : ValueLaw)

/-- The positive part of `t - s` as the length of `{z | s ≤ z < t}` inside `[c, d]`.

Proof sketch.  `intervalIntegral.integral_of_le` (`c ≤ d` from `hs`).  If `s ≤ t` the integrand
is the indicator of `Ico s t` and `Ioc c d ∩ Ico s t` differs from `Ioc s t` by at most the two
points `s`, `t`, so the integral is `t - s` (for instance split the interval integral at `s` and
`t` with `intervalIntegral.integral_add_adjacent_intervals` and use
`intervalIntegral.integral_congr_ae` on each piece; single points are null).  If `t < s` the
integrand vanishes identically (`s ≤ z` and `z < t` are incompatible) and
`max (t - s) 0 = 0`. -/
theorem max_sub_eq_intervalIntegral {c d s t : ℝ} (hs : s ∈ Icc c d) (ht : t ∈ Icc c d) :
    max (t - s) 0 =
      ∫ z in c..d, (if s ≤ z then (1 : ℝ) else 0) * (if z < t then (1 : ℝ) else 0) := by
  have hcd : c ≤ d := hs.1.trans hs.2
  have hf : (fun z : ℝ => (if s ≤ z then (1 : ℝ) else 0) * (if z < t then (1 : ℝ) else 0)) =
      (Ico s t).indicator 1 := by
    funext z
    by_cases h1 : s ≤ z <;> by_cases h2 : z < t <;> simp [h1, h2]
  rw [hf, intervalIntegral.integral_of_le hcd, integral_indicator_one measurableSet_Ico,
    measureReal_restrict_apply measurableSet_Ico]
  rcases eq_or_lt_of_le hs.1 with hcs | hcs
  · subst hcs
    have : Ico c t ∩ Ioc c d = Ioo c t := by
      ext z
      simp only [mem_inter_iff, mem_Ico, mem_Ioc, mem_Ioo]
      constructor
      · rintro ⟨⟨-, h2⟩, h3, -⟩; exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1.le, h2⟩, h1, h2.le.trans ht.2⟩
    rw [this, Real.volume_real_Ioo]
  · have : Ico s t ∩ Ioc c d = Ico s t := by
      refine inter_eq_left.2 fun z hz => ⟨hcs.trans_le hz.1, hz.2.le.trans ht.2⟩
    rw [this, Real.volume_real_Ico]

/-- The joint integrand of the weighted layer-cake formula is integrable for the product of the
prior and Lebesgue measure on `(c, d]`.

Proof sketch.  The function is measurable (`measurable_pi_apply`, `measurable_fst`,
`measurable_snd`, `Measurable.ite` with `measurableSet_le`, `measurableSet_lt`) and bounded in
absolute value by `Cφ * Cψ`; the product measure is finite (`Measure.prod` of a probability
measure and `volume.restrict (Ioc c d)`), so `Integrable.of_bound` applies. -/
theorem integrable_layer {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) {Cφ Cψ : ℝ}
    (hφb : ∀ s, |φ s| ≤ Cφ) (hψb : ∀ t, |ψ t| ≤ Cψ) (c d : ℝ) :
    Integrable
      (fun p : (Fin 2 → ℝ) × ℝ =>
        φ (p.1 0) * (if p.1 0 ≤ p.2 then (1 : ℝ) else 0) *
          (ψ (p.1 1) * (if p.2 < p.1 1 then (1 : ℝ) else 0)))
      ((prior L₀ L₁).prod (volume.restrict (Ioc c d))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc c d)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have m0 : Measurable fun p : (Fin 2 → ℝ) × ℝ => p.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have m1 : Measurable fun p : (Fin 2 → ℝ) × ℝ => p.1 1 :=
    (measurable_pi_apply 1).comp measurable_fst
  have hm : Measurable (fun p : (Fin 2 → ℝ) × ℝ =>
      φ (p.1 0) * (if p.1 0 ≤ p.2 then (1 : ℝ) else 0) *
        (ψ (p.1 1) * (if p.2 < p.1 1 then (1 : ℝ) else 0))) :=
    ((hφ.comp m0).mul (Measurable.ite (measurableSet_le m0 measurable_snd) measurable_const
      measurable_const)).mul ((hψ.comp m1).mul (Measurable.ite
        (measurableSet_lt measurable_snd m1) measurable_const measurable_const))
  refine Integrable.of_bound hm.aestronglyMeasurable (Cφ * Cψ) (ae_of_all _ fun p => ?_)
  have hCφ : 0 ≤ Cφ := (abs_nonneg _).trans (hφb 0)
  have a := hφb (p.1 0)
  have b := hψb (p.1 1)
  have e1 : |(if p.1 0 ≤ p.2 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have e2 : |(if p.2 < p.1 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  refine mul_le_mul ?_ ?_ (by positivity) hCφ
  · simpa using mul_le_mul a e1 (abs_nonneg _) hCφ
  · simpa using mul_le_mul b e2 (abs_nonneg _) ((abs_nonneg _).trans (hψb 0))

/-- **Weighted layer cake.**  For bounded measurable weights and an interval `[c, d]` carrying
both laws, `E[φ(v₀) ψ(v₁) (v₁ - v₀)⁺]` is the integral over `z ∈ [c, d]` of
`E[φ(v₀) 1{v₀ ≤ z}] * E[ψ(v₁) 1{z < v₁}]`.

Proof sketch.  Almost every profile has both coordinates in `[c, d]` (`h₀`, `h₁`,
`measurePreserving_eval`), where `max_sub_eq_intervalIntegral` rewrites the positive part; move
`φ (θ 0) * ψ (θ 1)` inside the integral in `z` (`intervalIntegral.integral_const_mul`) and write
the interval integral as a set integral over `Ioc c d`.  Swap the two integrals with
`MeasureTheory.integral_integral_swap` and `integrable_layer`.  For fixed `z` the inner integral
is a product of a function of `θ 0` and a function of `θ 1`: `integral_prior_mul`. -/
theorem integral_mul_mul_max {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) {Cφ Cψ : ℝ}
    (hφb : ∀ s, |φ s| ≤ Cφ) (hψb : ∀ t, |ψ t| ≤ Cψ) {c d : ℝ}
    (h₀ : L₀.law (Icc c d) = 1) (h₁ : L₁.law (Icc c d) = 1) :
    ∫ θ, φ (θ 0) * ψ (θ 1) * max (θ 1 - θ 0) 0 ∂prior L₀ L₁ =
      ∫ z in c..d, (∫ s, φ s * (if s ≤ z then (1 : ℝ) else 0) ∂L₀.law) *
        ∫ t, ψ t * (if z < t then (1 : ℝ) else 0) ∂L₁.law := by
  have hcd : c ≤ d := by
    by_contra h
    have hE : Icc c d = ∅ := Icc_eq_empty h
    rw [hE, measure_empty] at h₀
    exact zero_ne_one h₀
  have a0 : ∀ᵐ θ ∂prior L₀ L₁, θ 0 ∈ Icc c d :=
    (measurePreserving_eval (env 0 L₀ L₁).μ 0).quasiMeasurePreserving.ae
      ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 h₀)
  have a1 : ∀ᵐ θ ∂prior L₀ L₁, θ 1 ∈ Icc c d :=
    (measurePreserving_eval (env 0 L₀ L₁).μ 1).quasiMeasurePreserving.ae
      ((mem_ae_iff_prob_eq_one measurableSet_Icc).2 h₁)
  have step1 : ∫ θ, φ (θ 0) * ψ (θ 1) * max (θ 1 - θ 0) 0 ∂prior L₀ L₁ =
      ∫ θ, (∫ z in Ioc c d, φ (θ 0) * (if θ 0 ≤ z then (1 : ℝ) else 0) *
        (ψ (θ 1) * (if z < θ 1 then (1 : ℝ) else 0))) ∂prior L₀ L₁ := by
    refine integral_congr_ae ((a0.and a1).mono fun θ hθ => ?_)
    simp only
    rw [max_sub_eq_intervalIntegral hθ.1 hθ.2, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hcd]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    ring
  rw [step1, integral_integral_swap (integrable_layer L₀ L₁ hφ hψ hφb hψb c d),
    intervalIntegral.integral_of_le hcd]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  exact integral_prior_mul L₀ L₁ (fun s => φ s * (if s ≤ z then (1 : ℝ) else 0))
    (fun t => ψ t * (if z < t then (1 : ℝ) else 0))

/-- The first best at the share `1`, `E[(v₁ - v₀)⁺]`, is `∫ z in c..d, F₀ z * (1 - F₁ z)` for
every interval `[c, d]` carrying both laws.

Proof sketch.  `firstBest_one`; `integral_mul_mul_max` with `φ = ψ = fun _ => 1` (bounds `1`;
`one_mul`).  The inner integrals are `L₀.cdf z` (`ValueLaw.integral_ite_le`) and
`1 - L₁.cdf z` (pointwise `(if z < t then 1 else 0) = 1 - (if t ≤ z then 1 else 0)`,
`integral_sub`, `ValueLaw.integrable_ite_le`, `ValueLaw.integral_ite_le`). -/
theorem firstBest_one_eq_intervalIntegral {c d : ℝ} (h₀ : L₀.law (Icc c d) = 1)
    (h₁ : L₁.law (Icc c d) = 1) :
    firstBest 1 L₀ L₁ = ∫ z in c..d, L₀.cdf z * (1 - L₁.cdf z) := by
  have hb : ∀ s : ℝ, |(fun _ : ℝ => (1 : ℝ)) s| ≤ 1 := fun _ => by simp
  have h := integral_mul_mul_max L₀ L₁ (φ := fun _ => (1 : ℝ)) (ψ := fun _ => (1 : ℝ))
    measurable_const measurable_const hb hb h₀ h₁
  simp only [one_mul] at h
  rw [firstBest_one, h]
  refine intervalIntegral.integral_congr fun z _ => ?_
  have e : (fun t : ℝ => if z < t then (1 : ℝ) else 0) =
      fun t => 1 - (if t ≤ z then (1 : ℝ) else 0) := by
    funext t
    by_cases ht : t ≤ z
    · simp [ht, not_lt.2 ht]
    · simp [ht, not_le.1 ht]
  rw [L₀.integral_ite_le, e, integral_sub (integrable_const 1) (L₁.integrable_ite_le z),
    L₁.integral_ite_le, integral_const]
  simp

/-- The first best at equal shares is half the integral of `F₀ (1 - F₁) + F₁ (1 - F₀)` over
every interval `[c, d]` carrying both laws.

Proof sketch.  `firstBest_eq (1/2)` gives `1/2 * firstBest 1 + 1/2 * firstBest 0`
(`norm_num`); `firstBest 0 L₀ L₁ = firstBest 1 L₁ L₀` by `firstBest_relabel` at `r = 0`.  Apply
`firstBest_one_eq_intervalIntegral` twice and merge with `intervalIntegral.integral_add`; the
integrands are interval integrable as products of monotone or antitone bounded functions
(`Monotone.intervalIntegrable`, `IntervalIntegrable.mul_bdd` or measurability and a bound). -/
theorem firstBest_half_eq_intervalIntegral {c d : ℝ} (h₀ : L₀.law (Icc c d) = 1)
    (h₁ : L₁.law (Icc c d) = 1) :
    firstBest (1 / 2) L₀ L₁ =
      1 / 2 * ∫ z in c..d, (L₀.cdf z * (1 - L₁.cdf z) + L₁.cdf z * (1 - L₀.cdf z)) := by
  have hcd : c ≤ d := by
    by_contra h
    have hE : Icc c d = ∅ := Icc_eq_empty h
    rw [hE, measure_empty] at h₀
    exact zero_ne_one h₀
  have hii : ∀ A B : ValueLaw,
      IntervalIntegrable (fun z => A.cdf z * (1 - B.cdf z)) volume c d := by
    intro A B
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hcd]
    have : IsFiniteMeasure (volume.restrict (Ioc c d)) :=
      isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
    refine Integrable.of_bound ((A.monotone_cdf.measurable).mul
      (measurable_const.sub B.monotone_cdf.measurable)).aestronglyMeasurable 1
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    constructor <;>
      nlinarith [A.cdf_nonneg z, A.cdf_le_one z, B.cdf_nonneg z, B.cdf_le_one z]
  have hr := firstBest_relabel 0 L₀ L₁
  norm_num at hr
  rw [firstBest_eq (1 / 2) L₀ L₁, ← hr, firstBest_one_eq_intervalIntegral L₀ L₁ h₀ h₁,
    firstBest_one_eq_intervalIntegral L₁ L₀ h₁ h₀,
    intervalIntegral.integral_add (hii L₀ L₁) (hii L₁ L₀)]
  ring

/-- The interval between the smaller of the two lowest values and the larger of the two highest
values carries the first law. -/
theorem law_Icc_min_max_left : L₀.law (Icc (min L₀.lo L₁.lo) (max L₀.hi L₁.hi)) = 1 :=
  le_antisymm prob_le_one
    (L₀.law_Icc ▸ measure_mono (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)))

/-- The same interval carries the second law. -/
theorem law_Icc_min_max_right : L₁.law (Icc (min L₀.lo L₁.lo) (max L₀.hi L₁.hi)) = 1 :=
  le_antisymm prob_le_one
    (L₁.law_Icc ▸ measure_mono (Icc_subset_Icc (min_le_right _ _) (le_max_right _ _)))

/-- Sanity check: for values in `[0, 1]` with `s ≤ t` the layer formula returns `t - s`. -/
example {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) :
    ∫ z in (0 : ℝ)..1, (if s ≤ z then (1 : ℝ) else 0) * (if z < t then (1 : ℝ) else 0) = t - s := by
  rw [← max_sub_eq_intervalIntegral hs ht, max_eq_left (sub_nonneg.2 hst)]

end LawTwoPartner

end Auctions
