/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Basic
import Auctions.Mechanism.InterimWelfare

/-!
# The VCG mechanism with a basis

Given an allocation rule `k` and a *basis* `θ₀ : ι → ℝ` (one reference type per agent), the VCG
mechanism `Environment.vcgMechanism E k hk θ₀` chooses `k θ` and charges agent `i`

`E.maxWelfare (update θ i (θ₀ i)) - E.othersWelfare i (k θ) θ`,

the maximal welfare if agent `i` had the basis type, minus the welfare the others actually get.
When `k` is efficient the mechanism is dominant-strategy incentive compatible, every agent's
truthful interim utility is `E.interimWelfare i t - E.interimWelfare i (θ₀ i)`, and so the
mechanism is interim individually rational as soon as each `θ₀ i` minimizes interim welfare.
The choice `θ₀ = E.worstOffType` is the generalized VCG mechanism of Krishna and Perry, defined
in `Auctions.Mechanism.KrishnaPerry`.

## Main definitions

* `Environment.vcgPayment`, `Environment.vcgMechanism`.

## Main statements

* `Environment.vcgMechanism_isDSIC`, `Environment.vcgMechanism_isBIC`.
* `Environment.truthfulUtility_vcgMechanism`, `Environment.vcgMechanism_isIR`.
* `Environment.expectedPayment_vcgMechanism`, `Environment.sum_expectedPayment_vcgMechanism`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Environment

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace A] (E : Environment ι A)

/-- The VCG payment of agent `i` at the reported profile `θ`, for the allocation rule `k` and
the basis `θ₀`. -/
noncomputable def vcgPayment (k : (ι → ℝ) → A) (θ₀ : ι → ℝ) (i : ι) (θ : ι → ℝ) : ℝ :=
  E.maxWelfare (update θ i (θ₀ i)) - E.othersWelfare i (k θ) θ

/-- VCG payments are measurable.

Proof sketch. `(E.measurable_maxWelfare.comp measurable_update_left).sub
(E.measurable_othersWelfare_comp hk i)`. -/
theorem measurable_vcgPayment {k : (ι → ℝ) → A} (hk : Measurable k) (θ₀ : ι → ℝ) (i : ι) :
    Measurable (E.vcgPayment k θ₀ i) :=
  (E.measurable_maxWelfare.comp measurable_update_left).sub (E.measurable_othersWelfare_comp hk i)

/-- VCG payments are bounded on the type box.

Proof sketch. On the type box `|E.maxWelfare θ| ≤ B` (`exists_abs_maxWelfare_le`) and
`|E.maxWelfare (update θ i (θ₀ i)) - E.maxWelfare (update θ i (θ i))| ≤ K * |θ₀ i - θ i|`
(`exists_abs_maxWelfare_update_sub_le`, `Function.update_eq_self`), where `|θ i|` is bounded
on `E.typeSet i`; the others' welfare is bounded by `exists_abs_othersWelfare_le`. -/
theorem exists_abs_vcgPayment_le (k : (ι → ℝ) → A) (θ₀ : ι → ℝ) (i : ι) :
    ∃ B, ∀ θ ∈ E.typeBox, |E.vcgPayment k θ₀ i θ| ≤ B := by
  obtain ⟨B₁, hB₁⟩ := E.exists_abs_maxWelfare_le
  obtain ⟨K, hK⟩ := E.exists_abs_maxWelfare_update_sub_le i
  obtain ⟨B₂, hB₂⟩ := E.exists_abs_othersWelfare_le i
  refine ⟨K * (|θ₀ i - E.lo i| + (E.hi i - E.lo i)) + B₁ + B₂, fun θ hθ => ?_⟩
  have hθi := E.mem_typeSet.mp (E.mem_typeBox.mp hθ i)
  have h₁ := hK θ (θ i) (θ₀ i)
  rw [update_eq_self] at h₁
  have h₂ : |θ₀ i - θ i| ≤ |θ₀ i - E.lo i| + (E.hi i - E.lo i) := by
    calc |θ₀ i - θ i| ≤ |θ₀ i - E.lo i| + |E.lo i - θ i| := abs_sub_le _ _ _
      _ ≤ |θ₀ i - E.lo i| + (E.hi i - E.lo i) := by
        gcongr
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
  have h₃ := hB₁ θ hθ
  have h₄ := hB₂ (k θ) θ hθ
  calc |E.vcgPayment k θ₀ i θ|
      ≤ |E.maxWelfare (update θ i (θ₀ i)) - E.maxWelfare θ| + |E.maxWelfare θ|
        + |E.othersWelfare i (k θ) θ| := by
        unfold vcgPayment
        have := abs_sub (E.maxWelfare (update θ i (θ₀ i))) (E.othersWelfare i (k θ) θ)
        have := abs_sub_le (E.maxWelfare (update θ i (θ₀ i))) (E.maxWelfare θ) 0
        simp only [sub_zero] at this
        linarith
    _ ≤ K * (|θ₀ i - E.lo i| + (E.hi i - E.lo i)) + B₁ + B₂ := by
        have : (K : ℝ) * |θ₀ i - θ i| ≤ K * (|θ₀ i - E.lo i| + (E.hi i - E.lo i)) :=
          mul_le_mul_of_nonneg_left h₂ K.2
        linarith

/-- The VCG mechanism with allocation rule `k` and basis `θ₀`. -/
noncomputable def vcgMechanism (k : (ι → ℝ) → A) (hk : Measurable k) (θ₀ : ι → ℝ) :
    Mechanism E :=
  Mechanism.ofBounded k (E.vcgPayment k θ₀) hk (E.measurable_vcgPayment hk θ₀)
    (E.exists_abs_vcgPayment_le k θ₀)

variable {k : (ι → ℝ) → A} (hk : Measurable k) (θ₀ : ι → ℝ)

@[simp]
theorem alloc_vcgMechanism : (E.vcgMechanism k hk θ₀).alloc = k :=
  rfl

@[simp]
theorem payment_vcgMechanism : (E.vcgMechanism k hk θ₀).payment = E.vcgPayment k θ₀ :=
  rfl

/-- In the VCG mechanism an agent's ex post utility is the welfare of the chosen alternative at
the agent's true type, minus a term that does not depend on the agent's report. -/
theorem utility_vcgMechanism (i : ι) (t : ℝ) (θ : ι → ℝ) :
    (E.vcgMechanism k hk θ₀).utility i t θ =
      E.welfare (k θ) (update θ i t) - E.maxWelfare (update θ i (θ₀ i)) := by
  rw [← E.value_add_othersWelfare_eq_welfare_update]
  simp only [Mechanism.utility, alloc_vcgMechanism, payment_vcgMechanism, vcgPayment]
  ring

variable {E}

theorem vcgMechanism_isEfficient (hkeff : E.IsEfficient k) :
    (E.vcgMechanism k hk θ₀).IsEfficient :=
  hkeff

/-- The VCG mechanism of an efficient allocation rule is dominant-strategy incentive
compatible, for every basis.

Proof sketch. Fix `θ` in the type box and a report `s`.  By `utility_vcgMechanism`,
`Function.update_idem` and `Function.update_eq_self`, the claim is
`E.welfare (k (update θ i s)) θ - c ≤ E.welfare (k θ) θ - c` with the same
`c = E.maxWelfare (update θ i (θ₀ i))`; this is `hkeff θ hθ _`. -/
theorem vcgMechanism_isDSIC (hkeff : E.IsEfficient k) : (E.vcgMechanism k hk θ₀).IsDSIC := by
  intro i θ hθ s _
  rw [utility_vcgMechanism, utility_vcgMechanism, update_idem, update_idem, update_eq_self]
  exact sub_le_sub_right (hkeff θ hθ _) _

theorem vcgMechanism_isBIC (hkeff : E.IsEfficient k) : (E.vcgMechanism k hk θ₀).IsBIC :=
  (vcgMechanism_isDSIC hk θ₀ hkeff).isBIC

/-- In the VCG mechanism of an efficient rule, truthful interim utility is interim welfare
minus interim welfare at the basis type.

Proof sketch. By `Mechanism.truthfulUtility_eq_interim`, `utility_vcgMechanism`,
`Function.update_idem` and `Function.update_eq_self` the integrand at `update θ i t` is
`E.welfare (k (update θ i t)) (update θ i t) - E.maxWelfare (update θ i (θ₀ i))`.  Split with
`MeasureTheory.integral_sub`; the first integral is `E.interimWelfare i t` by
`IsEfficient.interimWelfare_eq`, the second is `E.interimWelfare i (θ₀ i)` by definition.
Integrability: `integrable_maxWelfare_update`, and
`integrable_comp_update_of_abs_le_on_typeBox` with `measurable_welfare_comp`,
`exists_abs_welfare_le`. -/
theorem truthfulUtility_vcgMechanism (hkeff : E.IsEfficient k) (i : ι) {t : ℝ}
    (ht : t ∈ E.typeSet i) :
    (E.vcgMechanism k hk θ₀).truthfulUtility i t =
      E.interimWelfare i t - E.interimWelfare i (θ₀ i) := by
  have hu : (fun θ => (E.vcgMechanism k hk θ₀).utility i (θ i) θ) =
      fun θ => E.welfare (k θ) θ - E.maxWelfare (update θ i (θ₀ i)) := by
    funext θ
    rw [utility_vcgMechanism, update_eq_self]
  obtain ⟨B, hB⟩ := E.exists_abs_welfare_le
  have hf : Integrable (fun θ => E.welfare (k (update θ i t)) (update θ i t)) E.prior :=
    E.integrable_comp_update_of_abs_le_on_typeBox (E.measurable_welfare_comp hk)
      (fun θ hθ => hB (k θ) θ hθ) ht
  have hg : Integrable (fun θ => E.maxWelfare (update (update θ i t) i (θ₀ i))) E.prior := by
    simpa only [update_idem] using E.integrable_maxWelfare_update i (θ₀ i)
  have h₀ : interim E.μ (fun θ => E.maxWelfare (update θ i (θ₀ i))) i t =
      E.interimWelfare i (θ₀ i) := by
    rw [interim_def, interimWelfare, interim_def]
    simp only [update_idem]
  rw [Mechanism.truthfulUtility_eq_interim, hu]
  rw [interim_sub (f := fun θ => E.welfare (k θ) θ)
    (g := fun θ => E.maxWelfare (update θ i (θ₀ i))) E.μ hf hg, h₀,
    ← hkeff.interimWelfare_eq ht]

/-- The VCG mechanism of an efficient rule is interim individually rational when every basis
type minimizes interim welfare on the type interval.

Proof sketch. `truthfulUtility_vcgMechanism` and `sub_nonneg.mpr (hθ₀ i ht)`
(`isMinOn_iff`). -/
theorem vcgMechanism_isIR (hkeff : E.IsEfficient k)
    (hθ₀ : ∀ i, IsMinOn (E.interimWelfare i) (E.typeSet i) (θ₀ i)) :
    (E.vcgMechanism k hk θ₀).IsIR := fun i t ht => by
  rw [truthfulUtility_vcgMechanism hk θ₀ hkeff i ht]
  exact sub_nonneg.mpr (isMinOn_iff.mp (hθ₀ i) t ht)

/-- Expected VCG payment of agent `i` under an efficient rule: interim welfare at the basis
type, minus expected maximal welfare, plus the agent's expected value.

Proof sketch. Unfold `Mechanism.expectedPayment` and `vcgPayment`; `MeasureTheory.integral_sub`
(integrability: `integrable_maxWelfare_update`, and `integrable_of_abs_le_on_typeBox` with
`measurable_othersWelfare_comp`, `exists_abs_othersWelfare_le`).  The first integral is
`E.interimWelfare i (θ₀ i)` by definition and the second is given by
`integral_othersWelfare_of_isEfficient`. -/
theorem expectedPayment_vcgMechanism (hkeff : E.IsEfficient k) (i : ι) :
    (E.vcgMechanism k hk θ₀).expectedPayment i =
      E.interimWelfare i (θ₀ i) - E.expectedMaxWelfare
        + ∫ θ, E.value i (k θ) (θ i) ∂E.prior := by
  obtain ⟨B, hB⟩ := E.exists_abs_othersWelfare_le i
  have ho : Integrable (fun θ => E.othersWelfare i (k θ) θ) E.prior :=
    E.integrable_of_abs_le_on_typeBox (E.measurable_othersWelfare_comp hk i)
      (fun θ hθ => hB (k θ) θ hθ)
  simp only [Mechanism.expectedPayment, payment_vcgMechanism, vcgPayment]
  rw [integral_sub (E.integrable_maxWelfare_update i (θ₀ i)) ho,
    E.integral_othersWelfare_of_isEfficient hk hkeff i]
  have : ∫ θ, E.maxWelfare (update θ i (θ₀ i)) ∂E.prior = E.interimWelfare i (θ₀ i) := rfl
  rw [this]
  ring

/-- Total expected VCG payments under an efficient rule.

Proof sketch. Sum `expectedPayment_vcgMechanism` over `i`; the expected values add up to
`E.expectedMaxWelfare` by `sum_integral_value_of_isEfficient`; then `Finset.sum_add_distrib`,
`Finset.sum_sub_distrib`, `Finset.sum_const`, `Finset.card_univ`, `nsmul_eq_mul`, `ring`. -/
theorem sum_expectedPayment_vcgMechanism (hkeff : E.IsEfficient k) :
    ∑ i, (E.vcgMechanism k hk θ₀).expectedPayment i =
      ∑ i, E.interimWelfare i (θ₀ i) - ((Fintype.card ι : ℝ) - 1) * E.expectedMaxWelfare := by
  simp only [expectedPayment_vcgMechanism hk θ₀ hkeff]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, E.sum_integral_value_of_isEfficient hk hkeff,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Environment

end Auctions
