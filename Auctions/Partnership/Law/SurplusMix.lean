/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.SurplusDefs
import Auctions.Partnership.Mixing

/-!
# The surplus is concave under pointwise mixtures of rules

Let `z` be the pointwise mixture `θ * y + (1 - θ) * y'` of two measurable reallocation rules,
for a fixed share `r` and fixed laws.  The interim slopes, the envelopes and the gains of `z` are
the same mixtures of those of `y` and `y'`.  The infimum of a mixture of two functions is at
least the mixture of the infima, so the least rent is convex and the budget surplus with the
cheapest transfers is concave: for `θ ∈ [0, 1]`,

`θ * surplus y + (1 - θ) * surplus y' ≤ surplus z`.

A mixture of two rules with monotone interim slopes has monotone interim slopes.

## Main definitions

* `LawTwoPartner.mixRule y y' hθ`: the pointwise mixture as a rule.

## Main statements

* `LawTwoPartner.interimSlope_of_mix`, `LawTwoPartner.envelope_of_mix`,
  `LawTwoPartner.gains_of_mix`.
* `LawTwoPartner.minRent_mix_le`, `LawTwoPartner.surplus_mix_ge`.
* `LawTwoPartner.isInterimMonotone_of_mix`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable (r : ℝ) (L₀ L₁ : ValueLaw) (y y' z : (Fin 2 → ℝ) → unitInterval)

/-- The pointwise mixture `θ * y + (1 - θ) * y'` of two rules, for `θ ∈ [0, 1]`. -/
def mixRule {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) : (Fin 2 → ℝ) → unitInterval :=
  fun ω => ⟨θ * (y ω : ℝ) + (1 - θ) * (y' ω : ℝ), TwoPartner.mix_mem_Icc hθ _ _⟩

@[simp] theorem coe_mixRule {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (ω : Fin 2 → ℝ) :
    (mixRule y y' hθ ω : ℝ) = θ * (y ω : ℝ) + (1 - θ) * (y' ω : ℝ) :=
  rfl

variable {y y' z}

/-- A pointwise mixture of two measurable rules is measurable.

Proof sketch.  The coercion `unitInterval → ℝ` is a measurable embedding
(`MeasurableEmbedding.subtype_coe measurableSet_Icc`), so by
`MeasurableEmbedding.measurable_comp_iff` it is enough that `fun ω => (z ω : ℝ)` is measurable;
by `hmix` (`funext`) it is `fun ω => θ * y ω + (1 - θ) * y' ω`, measurable by
`measurable_subtype_coe.comp hy`, `Measurable.const_mul`, `Measurable.add`. -/
theorem measurable_of_mix (hy : Measurable y) (hy' : Measurable y') {θ : ℝ}
    (hmix : ∀ ω, (z ω : ℝ) = θ * y ω + (1 - θ) * y' ω) : Measurable z := by
  rw [← (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurable_comp_iff]
  have h : (fun ω => (z ω : ℝ)) = fun ω => θ * (y ω : ℝ) + (1 - θ) * (y' ω : ℝ) := funext hmix
  change Measurable (fun ω => (z ω : ℝ))
  rw [h]
  exact ((measurable_subtype_coe.comp hy).const_mul θ).add
    ((measurable_subtype_coe.comp hy').const_mul (1 - θ))

theorem measurable_mixRule (hy : Measurable y) (hy' : Measurable y') {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : Measurable (mixRule y y' hθ) :=
  measurable_of_mix hy hy' (coe_mixRule y y' hθ)

/-- The slope of each partner at a pointwise mixture of two rules is the mixture of the slopes.

Proof sketch.  `fin_cases i`; `env_q_zero`, `env_q_one` and `hmix`; `ring`. -/
theorem q_of_mix {θ : ℝ} (hmix : ∀ ω, (z ω : ℝ) = θ * y ω + (1 - θ) * y' ω) (i : Fin 2)
    (ω : Fin 2 → ℝ) :
    (env r L₀ L₁).q i (z ω) =
      θ * (env r L₀ L₁).q i (y ω) + (1 - θ) * (env r L₀ L₁).q i (y' ω) := by
  fin_cases i
  · simp only [Fin.zero_eta, env_q_zero, hmix ω]
    ring
  · simp only [Fin.mk_one, env_q_one, hmix ω]
    ring

/-- The interim slopes of a pointwise mixture of two measurable rules are the mixtures of the
interim slopes, at every report.

Proof sketch.  `Environment.interimSlope` is `interim (env r L₀ L₁).μ (fun ω => q i (k ω)) i s`;
unfold it (`interim_def`) and rewrite the integrand with `q_of_mix`.  Split with
`integral_add` and `integral_const_mul`; the two summands are integrable by
`Environment.integrable_q_comp_update` and `Integrable.const_mul`, at every report `s`. -/
theorem interimSlope_of_mix (hy : Measurable y) (hy' : Measurable y') {θ : ℝ}
    (hmix : ∀ ω, (z ω : ℝ) = θ * y ω + (1 - θ) * y' ω) (i : Fin 2) (s : ℝ) :
    (env r L₀ L₁).interimSlope z i s =
      θ * (env r L₀ L₁).interimSlope y i s + (1 - θ) * (env r L₀ L₁).interimSlope y' i s := by
  have h1 : Integrable (fun ω => θ * (env r L₀ L₁).q i (y (update ω i s)))
      (Measure.pi (env r L₀ L₁).μ) :=
    ((env r L₀ L₁).integrable_q_comp_update hy i i s).const_mul θ
  have h2 : Integrable (fun ω => (1 - θ) * (env r L₀ L₁).q i (y' (update ω i s)))
      (Measure.pi (env r L₀ L₁).μ) :=
    ((env r L₀ L₁).integrable_q_comp_update hy' i i s).const_mul (1 - θ)
  have key : (env r L₀ L₁).interimSlope z i s =
      ∫ ω, (θ * (env r L₀ L₁).q i (y (update ω i s)) +
        (1 - θ) * (env r L₀ L₁).q i (y' (update ω i s))) ∂Measure.pi (env r L₀ L₁).μ := by
    simp only [Environment.interimSlope, interim_def, q_of_mix r L₀ L₁ hmix]
  rw [key, integral_add h1 h2, integral_const_mul, integral_const_mul]
  rfl

/-- The envelopes of a pointwise mixture of two measurable rules are the mixtures of the
envelopes.

Proof sketch.  Unfold `envelope`; rewrite the integrand with `interimSlope_of_mix` (`simp_rw` or
`intervalIntegral.integral_congr`), then `intervalIntegral.integral_add` and
`intervalIntegral.integral_const_mul`, with
`((env r L₀ L₁).intervalIntegrable_interimSlope hy i _ _).const_mul θ` and the same for `y'`. -/
theorem envelope_of_mix (hy : Measurable y) (hy' : Measurable y') {θ : ℝ}
    (hmix : ∀ ω, (z ω : ℝ) = θ * y ω + (1 - θ) * y' ω) (i : Fin 2) (t : ℝ) :
    envelope r L₀ L₁ z i t =
      θ * envelope r L₀ L₁ y i t + (1 - θ) * envelope r L₀ L₁ y' i t := by
  unfold envelope
  simp_rw [interimSlope_of_mix r L₀ L₁ hy hy' hmix i]
  rw [intervalIntegral.integral_add
    (((env r L₀ L₁).intervalIntegrable_interimSlope hy i _ _).const_mul θ)
    (((env r L₀ L₁).intervalIntegrable_interimSlope hy' i _ _).const_mul (1 - θ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- The gains of a pointwise mixture of two measurable rules are the mixture of the gains.

Proof sketch.  Unfold `gains`.  By `hmix`, pointwise the integrand of `z` is `θ` times the
integrand of `y` plus `1 - θ` times the integrand of `y'` (`ring`; the coefficients `x - r` and
`(1 - x) - (1 - r)` are affine in `x` and the weights add up to one).  Then `integral_add` and
`integral_const_mul` with `(integrable_gains_integrand r L₀ L₁ hy).const_mul θ` and the same
for `y'` (the prior of `env r L₀ L₁` is `prior L₀ L₁` by `rfl`). -/
theorem gains_of_mix (hy : Measurable y) (hy' : Measurable y') {θ : ℝ}
    (hmix : ∀ ω, (z ω : ℝ) = θ * y ω + (1 - θ) * y' ω) :
    gains r L₀ L₁ z = θ * gains r L₀ L₁ y + (1 - θ) * gains r L₀ L₁ y' := by
  have h1 := (integrable_gains_integrand r L₀ L₁ hy).const_mul θ
  have h2 := (integrable_gains_integrand r L₀ L₁ hy').const_mul (1 - θ)
  have key : gains r L₀ L₁ z =
      ∫ ω, (θ * (((y ω : ℝ) - r) * ω 0 + ((1 - (y ω : ℝ)) - (1 - r)) * ω 1) +
        (1 - θ) * (((y' ω : ℝ) - r) * ω 0 + ((1 - (y' ω : ℝ)) - (1 - r)) * ω 1))
        ∂prior L₀ L₁ := by
    unfold gains
    rw [prior_eq]
    congr 1
    funext ω
    rw [hmix ω]
    ring
  rw [key, integral_add h1 h2, integral_const_mul, integral_const_mul]
  rfl

/-- A pointwise mixture, with weights in `[0, 1]`, of two measurable rules with monotone interim
slopes has monotone interim slopes.

Proof sketch.  `intro i s hs t ht hst`; rewrite both sides with `interimSlope_of_mix`; add
`mul_le_mul_of_nonneg_left (hm i hs ht hst) hθ.1` and
`mul_le_mul_of_nonneg_left (hm' i hs ht hst) (sub_nonneg.2 hθ.2)`. -/
theorem isInterimMonotone_of_mix (hy : Measurable y) (hy' : Measurable y') {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hmix : ∀ ω, (z ω : ℝ) = θ * y ω + (1 - θ) * y' ω)
    (hm : IsInterimMonotone r L₀ L₁ y) (hm' : IsInterimMonotone r L₀ L₁ y') :
    IsInterimMonotone r L₀ L₁ z := by
  intro i s hs t ht hst
  rw [interimSlope_of_mix r L₀ L₁ hy hy' hmix, interimSlope_of_mix r L₀ L₁ hy hy' hmix]
  have a := mul_le_mul_of_nonneg_left (hm i hs ht hst) hθ.1
  have b := mul_le_mul_of_nonneg_left (hm' i hs ht hst) (sub_nonneg.2 hθ.2)
  linarith

/-- The least rent is convex under pointwise mixtures of measurable rules.

Proof sketch.  Unfold `minRent` for `z`.  Expected envelope: by `envelope_of_mix` (`funext`),
`integral_add`, `integral_const_mul` with `(integrable_envelope r L₀ L₁ hy i).const_mul θ` and
the same for `y'`, it is the mixture of the expected envelopes.  Infimum: by `le_csInf` (the
image of the nonempty type interval, `Environment.typeSet_nonempty`), for `t` in the type
interval `envelope z i t = θ * envelope y i t + (1 - θ) * envelope y' i t` is at least
`θ * sInf (envelope y i '' _) + (1 - θ) * sInf (envelope y' i '' _)` by `sInf_envelope_le ht`
twice, `hθ.1` and `sub_nonneg.2 hθ.2`.  Conclude with `linarith`. -/
theorem minRent_mix_le (hy : Measurable y) (hy' : Measurable y') {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hmix : ∀ ω, (z ω : ℝ) = θ * y ω + (1 - θ) * y' ω) (i : Fin 2) :
    minRent r L₀ L₁ z i ≤ θ * minRent r L₀ L₁ y i + (1 - θ) * minRent r L₀ L₁ y' i := by
  have hE : ∫ t, envelope r L₀ L₁ z i t ∂(laws L₀ L₁ i).law =
      θ * ∫ t, envelope r L₀ L₁ y i t ∂(laws L₀ L₁ i).law +
        (1 - θ) * ∫ t, envelope r L₀ L₁ y' i t ∂(laws L₀ L₁ i).law := by
    simp_rw [envelope_of_mix r L₀ L₁ hy hy' hmix i]
    rw [integral_add ((integrable_envelope r L₀ L₁ hy i).const_mul θ)
      ((integrable_envelope r L₀ L₁ hy' i).const_mul (1 - θ)),
      integral_const_mul, integral_const_mul]
  have hI : θ * sInf (envelope r L₀ L₁ y i '' (env r L₀ L₁).typeSet i) +
      (1 - θ) * sInf (envelope r L₀ L₁ y' i '' (env r L₀ L₁).typeSet i) ≤
        sInf (envelope r L₀ L₁ z i '' (env r L₀ L₁).typeSet i) := by
    apply le_csInf (((env r L₀ L₁).typeSet_nonempty i).image _)
    rintro _ ⟨t, ht, rfl⟩
    rw [envelope_of_mix r L₀ L₁ hy hy' hmix i]
    have a := mul_le_mul_of_nonneg_left (sInf_envelope_le (y := y) ht) hθ.1
    have b := mul_le_mul_of_nonneg_left (sInf_envelope_le (y := y') ht) (sub_nonneg.2 hθ.2)
    linarith
  unfold minRent
  rw [hE]
  linarith

variable (y y' z) in
/-- The budget surplus with the cheapest transfers is concave under pointwise mixtures of
measurable rules: the surplus of the mixture is at least the mixture of the surpluses. -/
theorem surplus_mix_ge (hy : Measurable y) (hy' : Measurable y') {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hmix : ∀ ω, (z ω : ℝ) = θ * y ω + (1 - θ) * y' ω) :
    θ * surplus r L₀ L₁ y + (1 - θ) * surplus r L₀ L₁ y' ≤ surplus r L₀ L₁ z := by
  have h0 := minRent_mix_le r L₀ L₁ hy hy' hθ hmix 0
  have h1 := minRent_mix_le r L₀ L₁ hy hy' hθ hmix 1
  rw [surplus, surplus, surplus, gains_of_mix r L₀ L₁ hy hy' hmix]
  linarith

/-- Sanity check: with weight one the mixture is the first rule. -/
example (ω : Fin 2 → ℝ) :
    mixRule y y' (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc (0 : ℝ) 1) ω = y ω := by
  ext
  simp

end LawTwoPartner

end Auctions
