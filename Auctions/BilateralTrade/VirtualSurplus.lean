/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.BilateralTrade.Basic

/-!
# Virtual gains from trade and the virtual surplus

For `α : ℝ` the *virtual gain* at the profile `θ` is the buyer's virtual value minus the
seller's virtual cost,

`virtualGain S B α θ = B.virtualValue α (θ 1) - S.virtualCost α (θ 0)
                     = (θ 1 - θ 0) - α * informationRent S B θ`,

where `informationRent S B θ = S.lowerHazard (θ 0) + B.upperHazard (θ 1) ≥ 0`.  The *virtual
surplus* of a trade rule `p` is `virtualSurplus S B p = E[virtualGain S B 1 θ * p θ]`, the
quantity `∫∫ (c₂(v₂) - c₁(v₁)) p f₁ f₂` of Myerson and Satterthwaite's Theorem 1.

## Main statements

* `virtualGain_eq`, `virtualGain_eq_combination`: the virtual gain is affine in `α`.
* `virtualGain_anti`: it is nonincreasing in `α`.
* `continuous_virtualGain`, `exists_abs_virtualGain_le`: joint continuity and a bound on the
  type box that is uniform in `α ∈ [0, 1]`.
* `integral_virtualGain_mul`: `E[virtualGain α * p] = (1 - α) * gains p + α * virtualSurplus p`.
* `virtualSurplus_eq_gains_sub`: the virtual surplus is the gains minus the expected
  information rents.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- The sum of the seller's lower hazard term and the buyer's upper hazard term: the amount by
which the gains from trade exceed the virtual gains at `α = 1`. -/
noncomputable def informationRent (θ : Fin 2 → ℝ) : ℝ :=
  S.lowerHazard (θ 0) + B.upperHazard (θ 1)

/-- The virtual gain from trade: the buyer's virtual value minus the seller's virtual cost. -/
noncomputable def virtualGain (α : ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  B.virtualValue α (θ 1) - S.virtualCost α (θ 0)

/-- The expected virtual surplus of a trade rule, at `α = 1`. -/
noncomputable def virtualSurplus (p : (Fin 2 → ℝ) → unitInterval) : ℝ :=
  ∫ θ, virtualGain S B 1 θ * (p θ : ℝ) ∂(env S B).prior

theorem informationRent_nonneg (θ : Fin 2 → ℝ) : 0 ≤ informationRent S B θ :=
  add_nonneg (S.lowerHazard_nonneg _) (B.upperHazard_nonneg _)

theorem virtualGain_eq (α : ℝ) (θ : Fin 2 → ℝ) :
    virtualGain S B α θ = (θ 1 - θ 0) - α * informationRent S B θ := by
  simp only [virtualGain, informationRent, ValueDistribution.virtualValue,
    ValueDistribution.virtualCost]
  ring

@[simp]
theorem virtualGain_zero (θ : Fin 2 → ℝ) : virtualGain S B 0 θ = θ 1 - θ 0 := by
  simp [virtualGain]

/-- The virtual gain at `α` is the affine combination of the gain and the virtual gain at `1`. -/
theorem virtualGain_eq_combination (α : ℝ) (θ : Fin 2 → ℝ) :
    virtualGain S B α θ = (1 - α) * (θ 1 - θ 0) + α * virtualGain S B 1 θ := by
  simp only [virtualGain_eq]; ring

/-- The virtual gain is nonincreasing in `α`. -/
theorem virtualGain_anti {α β : ℝ} (h : α ≤ β) (θ : Fin 2 → ℝ) :
    virtualGain S B β θ ≤ virtualGain S B α θ := by
  simp only [virtualGain_eq]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right h (informationRent_nonneg S B θ)) _

/-- The virtual gain is jointly continuous in `(α, θ)`.

Proof sketch. Compose `B.continuous_virtualValue` and `S.continuous_virtualCost` with the
continuous maps `z ↦ (z.1, z.2 1)` and `z ↦ (z.1, z.2 0)`
(`continuous_fst.prodMk ((continuous_apply _).comp continuous_snd)`); `Continuous.sub`. -/
theorem continuous_virtualGain :
    Continuous fun z : ℝ × (Fin 2 → ℝ) => virtualGain S B z.1 z.2 := by
  have h₁ : Continuous fun z : ℝ × (Fin 2 → ℝ) => z.2 1 := (continuous_apply 1).comp continuous_snd
  have h₀ : Continuous fun z : ℝ × (Fin 2 → ℝ) => z.2 0 := (continuous_apply 0).comp continuous_snd
  simp only [virtualGain, ValueDistribution.virtualValue, ValueDistribution.virtualCost]
  exact (h₁.sub (continuous_fst.mul (B.continuous_upperHazard.comp h₁))).sub
    (h₀.add (continuous_fst.mul (S.continuous_lowerHazard.comp h₀)))

theorem measurable_virtualGain (α : ℝ) : Measurable (virtualGain S B α) :=
  ((continuous_virtualGain S B).comp (Continuous.prodMk_right α)).measurable

theorem measurable_informationRent : Measurable (informationRent S B) :=
  ((S.continuous_lowerHazard.comp (continuous_apply 0)).add
    (B.continuous_upperHazard.comp (continuous_apply 1))).measurable

/-- The information rent is bounded on the type box.

Proof sketch. The type box is compact: it is `Set.univ.pi (env S B).typeSet` with compact
factors (`isCompact_univ_pi`, `Environment.isCompact_typeSet`).  The information rent is
continuous (as in `measurable_informationRent`), so `IsCompact.exists_bound_of_continuousOn`
gives a bound on its norm (`Real.norm_eq_abs`). -/
theorem exists_abs_informationRent_le :
    ∃ C, ∀ θ ∈ (env S B).typeBox, |informationRent S B θ| ≤ C := by
  have hK : IsCompact (env S B).typeBox := isCompact_univ_pi (env S B).isCompact_typeSet
  have hc : Continuous (informationRent S B) :=
    (S.continuous_lowerHazard.comp (continuous_apply 0)).add
      (B.continuous_upperHazard.comp (continuous_apply 1))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨C, fun θ hθ => by simpa only [Real.norm_eq_abs] using hC θ hθ⟩

/-- The virtual gain is bounded on the type box, uniformly in `α ∈ [0, 1]`.

Proof sketch. With `C₀` from `exists_abs_sub_le` and `C₁` from
`exists_abs_informationRent_le`, `virtualGain_eq` and `abs_sub` give
`|virtualGain S B α θ| ≤ C₀ + |α| * C₁ ≤ C₀ + C₁` (`abs_mul`, `abs_le.mpr` for `α`,
`mul_le_of_le_one_left`; `0 ≤ C₁` from the bound itself at any profile, or use `|C₁|`). -/
theorem exists_abs_virtualGain_le :
    ∃ C, ∀ α ∈ Icc (0 : ℝ) 1, ∀ θ ∈ (env S B).typeBox, |virtualGain S B α θ| ≤ C := by
  obtain ⟨C₀, h₀⟩ := exists_abs_sub_le S B
  obtain ⟨C₁, h₁⟩ := exists_abs_informationRent_le S B
  refine ⟨C₀ + |C₁|, fun α hα θ hθ => ?_⟩
  have hrent : |α * informationRent S B θ| ≤ |C₁| := by
    rw [abs_mul, abs_of_nonneg hα.1]
    calc α * |informationRent S B θ| ≤ 1 * |C₁| :=
          mul_le_mul hα.2 ((h₁ θ hθ).trans (le_abs_self _)) (abs_nonneg _) zero_le_one
      _ = |C₁| := one_mul _
  rw [virtualGain_eq]
  exact (abs_sub _ _).trans (add_le_add (h₀ θ hθ) hrent)

variable {p : (Fin 2 → ℝ) → unitInterval}

/-- The virtual gain at `α ∈ [0, 1]` times a measurable trade rule is integrable. -/
theorem integrable_virtualGain_mul {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hp : Measurable p) :
    Integrable (fun θ => virtualGain S B α θ * (p θ : ℝ)) (env S B).prior := by
  obtain ⟨C, hC⟩ := exists_abs_virtualGain_le S B
  exact integrable_mul_coe S B (measurable_virtualGain S B α) (hC α hα) hp

/-- The gains from trade times a measurable trade rule are integrable. -/
theorem integrable_sub_mul (hp : Measurable p) :
    Integrable (fun θ => (θ 1 - θ 0) * (p θ : ℝ)) (env S B).prior := by
  obtain ⟨C, hC⟩ := exists_abs_sub_le S B
  exact integrable_mul_coe S B ((measurable_pi_apply 1).sub (measurable_pi_apply 0)) hC hp

/-- The seller's hazard term times a measurable trade rule is integrable. -/
theorem integrable_lowerHazard_mul (hp : Measurable p) :
    Integrable (fun θ => S.lowerHazard (θ 0) * (p θ : ℝ)) (env S B).prior := by
  obtain ⟨C, hC⟩ := exists_abs_informationRent_le S B
  refine integrable_mul_coe S B (S.continuous_lowerHazard.comp (continuous_apply 0)).measurable
    (fun θ hθ => le_trans ?_ (hC θ hθ)) hp
  rw [abs_of_nonneg (S.lowerHazard_nonneg _), abs_of_nonneg (informationRent_nonneg S B θ)]
  exact le_add_of_nonneg_right (B.upperHazard_nonneg _)

/-- The buyer's hazard term times a measurable trade rule is integrable. -/
theorem integrable_upperHazard_mul (hp : Measurable p) :
    Integrable (fun θ => B.upperHazard (θ 1) * (p θ : ℝ)) (env S B).prior := by
  obtain ⟨C, hC⟩ := exists_abs_informationRent_le S B
  refine integrable_mul_coe S B (B.continuous_upperHazard.comp (continuous_apply 1)).measurable
    (fun θ hθ => le_trans ?_ (hC θ hθ)) hp
  rw [abs_of_nonneg (B.upperHazard_nonneg _), abs_of_nonneg (informationRent_nonneg S B θ)]
  exact le_add_of_nonneg_left (S.lowerHazard_nonneg _)

/-- **The weighted objective.**  The expectation of the virtual gain at `α` under the trade
rule `p` is `(1 - α)` times the gains plus `α` times the virtual surplus.

Proof sketch. Rewrite the integrand with `virtualGain_eq_combination` and distribute
(`add_mul`, `mul_assoc`); `integral_add`, `integral_const_mul` with `integrable_sub_mul` and
`integrable_virtualGain_mul` at `α = 1` (each multiplied by a constant: `Integrable.const_mul`);
unfold `gains` and `virtualSurplus`. -/
theorem integral_virtualGain_mul (α : ℝ) (hp : Measurable p) :
    ∫ θ, virtualGain S B α θ * (p θ : ℝ) ∂(env S B).prior =
      (1 - α) * gains S B p + α * virtualSurplus S B p := by
  have h : ∀ θ, virtualGain S B α θ * (p θ : ℝ) =
      (1 - α) * ((θ 1 - θ 0) * (p θ : ℝ)) + α * (virtualGain S B 1 θ * (p θ : ℝ)) := fun θ => by
    rw [virtualGain_eq_combination S B α θ]; ring
  simp_rw [h]
  rw [integral_add ((integrable_sub_mul S B hp).const_mul _)
    ((integrable_virtualGain_mul S B ⟨zero_le_one, le_rfl⟩ hp).const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

/-- The virtual surplus is the gains from trade minus the expected information rents of the
seller and the buyer.

Proof sketch. `virtualGain_eq` at `α = 1` gives the integrand
`(θ 1 - θ 0) * p θ - S.lowerHazard (θ 0) * p θ - B.upperHazard (θ 1) * p θ` (`ring_nf` or
`sub_mul`, `add_mul`).  Split with `integral_sub` twice; integrability from
`integrable_sub_mul`, `integrable_lowerHazard_mul` and `integrable_upperHazard_mul`. -/
theorem virtualSurplus_eq_gains_sub (hp : Measurable p) :
    virtualSurplus S B p =
      gains S B p - ∫ θ, S.lowerHazard (θ 0) * (p θ : ℝ) ∂(env S B).prior -
        ∫ θ, B.upperHazard (θ 1) * (p θ : ℝ) ∂(env S B).prior := by
  have h : ∀ θ, virtualGain S B 1 θ * (p θ : ℝ) = (θ 1 - θ 0) * (p θ : ℝ) -
      S.lowerHazard (θ 0) * (p θ : ℝ) - B.upperHazard (θ 1) * (p θ : ℝ) := fun θ => by
    rw [virtualGain_eq, informationRent]; ring
  unfold virtualSurplus
  simp_rw [h]
  have h₁ := integrable_sub_mul S B hp
  have h₂ := integrable_lowerHazard_mul S B hp
  rw [integral_sub (by exact h₁.sub h₂) (integrable_upperHazard_mul S B hp), integral_sub h₁ h₂]
  rfl

/-- Trade rules that agree almost everywhere have the same virtual surplus. -/
theorem virtualSurplus_congr {p p' : (Fin 2 → ℝ) → unitInterval}
    (h : ∀ᵐ θ ∂(env S B).prior, p θ = p' θ) : virtualSurplus S B p = virtualSurplus S B p' :=
  integral_congr_ae (h.mono fun θ hθ => by simp only [hθ])

end BilateralTrade

end Auctions
