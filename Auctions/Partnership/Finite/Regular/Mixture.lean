/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Pair
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.EMetricSpace.Lipschitz

/-!
# The potential of a power law as a function of its parameter

Integrability facts for mixtures of power laws: `ρ` is a finite measure on the line that gives
no mass to the complement of `[0, 1]`, in the parameter `x` of the law of `V_x`.

* `integrable_of_continuousOn_Icc`: a function continuous on `[0, 1]` is integrable for `ρ`;
  in particular `x ↦ potential x k τ` and `x ↦ x ^ k` (`integrable_potential_left`,
  `integrable_rpow_left`).
* `continuousOn_potential_prod`: the potential is jointly continuous on `[0, 1] × ℝ`.
* `integrable_potential_comp_prod`: `(V, y) ↦ potential y k (σ V)` is integrable for the
  product of two probability measures on `[0, 1]`, for a continuous `σ` that maps `[0, 1]` into
  itself.
* `integral_potential_one_sub_powerMeasure`: `(1 - k) * E[potential y k (1 - V_x)] = Dxy x y k`.
* `integral_potential_powerMeasure_le`:
  `(1 - k) * E[potential y k V_x] ≤ x ^ k * (1 - y ^ k) + y ^ k * (1 - x ^ k)`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

variable {k x y τ : ℝ}

/-! ### Measures on the unit interval -/

/-- A measure that gives no mass to the complement of `[0, 1]` is concentrated on `[0, 1]`. -/
theorem ae_mem_Icc_of_compl_eq_zero {ρ : Measure ℝ} (hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ x ∂ρ, x ∈ Icc (0 : ℝ) 1 :=
  mem_ae_iff.2 hρ

/-- The law of `V_x` gives no mass to the complement of `[0, 1]`. -/
theorem powerMeasure_compl_Icc (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    powerMeasure x k (Icc (0 : ℝ) 1)ᶜ = 0 :=
  mem_ae_iff.1 (ae_mem_unitInterval_powerMeasure hx hk)

/-- A function that is continuous on `[0, 1]` is integrable for a finite measure on `[0, 1]`. -/
theorem integrable_of_continuousOn_Icc {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Integrable f ρ := by
  have h := hf.integrableOn_Icc (μ := ρ)
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc_of_compl_eq_zero hρ)] at h

/-- The potential is integrable in the parameter of the power law. -/
theorem integrable_potential_left (hk : k ∈ Ioo (0 : ℝ) 1) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0) (τ : ℝ) : Integrable (fun x => potential x k τ) ρ :=
  integrable_of_continuousOn_Icc hρ (continuousOn_potential hk τ)

/-- The mass `x ^ k` of the atom at `1` is integrable in the parameter of the power law. -/
theorem integrable_rpow_left (hk : 0 ≤ k) {ρ : Measure ℝ} [IsFiniteMeasure ρ]
    (hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0) : Integrable (fun x : ℝ => x ^ k) ρ :=
  integrable_of_continuousOn_Icc hρ (Real.continuous_rpow_const hk).continuousOn

/-- The integral of an affine function of the mass `x ^ k` for a probability measure on
`[0, 1]`.

Proof.  `integral_add (integrable_const _) ((integrable_rpow_left hk hρ).const_mul _)`,
`integral_const`, `probReal_univ`, `one_smul`, `integral_const_mul`. -/
theorem integral_add_mul_rpow (hk : 0 ≤ k) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0) (e₀ e₁ : ℝ) :
    ∫ x, (e₀ + e₁ * x ^ k) ∂ρ = e₀ + e₁ * ∫ x, x ^ k ∂ρ := by
  rw [integral_add (integrable_const _) ((integrable_rpow_left hk hρ).const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul]

/-! ### Bounds and joint continuity of the potential -/

/-- For `x, τ ∈ [0, 1]` the potential `E|V_x - τ|` is at most one.

Proof sketch.  Unfold `potential`; `integral_mono_ae` against the constant `1`
(`integrable_abs_sub_powerMeasure hx hk τ`, `integrable_const`): almost surely
`V_x ∈ [0, 1]` (`ae_mem_unitInterval_powerMeasure hx hk`), so `|v - τ| ≤ 1` (`abs_le`).  The
integral of `1` is `1` (`integral_const`, `probReal_univ` with
`isProbabilityMeasure_powerMeasure hx hk`). -/
theorem potential_le_one (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    potential x k τ ≤ 1 := by
  sorry

/-- The potential is jointly continuous in the parameter `x ∈ [0, 1]` and the point `τ`.

Proof.  `continuousOn_prod_of_continuousOn_lipschitzOnWith'` with the constant `1`: for
`x ∈ [0, 1]` the function `τ ↦ potential x k τ` is `1`-Lipschitz
(`(lipschitzWith_potential hx hk.1).lipschitzOnWith`), and for every `τ` the function
`x ↦ potential x k τ` is continuous on `[0, 1]` (`continuousOn_potential hk τ`). -/
theorem continuousOn_potential_prod (hk : k ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × ℝ => potential p.1 k p.2) (Icc (0 : ℝ) 1 ×ˢ univ) := by
  exact continuousOn_prod_of_continuousOn_lipschitzOnWith'
    (fun p : ℝ × ℝ => potential p.1 k p.2) 1
    (fun _ hx => (lipschitzWith_potential hx hk.1).lipschitzOnWith)
    (fun τ _ => continuousOn_potential hk τ)

/-- For probability measures `ν`, `ρ` on `[0, 1]` and a continuous `σ` that maps `[0, 1]` into
itself, `(V, y) ↦ potential y k (σ V)` is integrable for the product measure.

Proof sketch.  Let `S = Icc 0 1 ×ˢ Icc 0 1`.  The function is continuous on `S`:
`(continuousOn_potential_prod hk).comp` with the continuous map `p ↦ (p.2, σ p.1)`, which maps
`S` into `Icc 0 1 ×ˢ univ`.  Hence it is almost everywhere strongly measurable for
`(ν.prod ρ).restrict S` (`ContinuousOn.aestronglyMeasurable`,
`measurableSet_Icc.prod measurableSet_Icc`), and `(ν.prod ρ).restrict S = ν.prod ρ` by
`Measure.prod_restrict` and `Measure.restrict_eq_self_of_ae_mem` for each factor
(`ae_mem_Icc_of_compl_eq_zero`).  Bound: on `S` the absolute value is at most `1`
(`potential_nonneg`, `potential_le_one`, `hσ01`); `Integrable.of_bound` with
`ae_restrict_of_forall_mem`. -/
theorem integrable_potential_comp_prod (hk : k ∈ Ioo (0 : ℝ) 1) {ν ρ : Measure ℝ}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ] (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0)
    (hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ01 : ∀ V ∈ Icc (0 : ℝ) 1, σ V ∈ Icc (0 : ℝ) 1) :
    Integrable (Function.uncurry fun V y : ℝ => potential y k (σ V)) (ν.prod ρ) := by
  sorry

/-! ### Two power laws -/

/-- A finite combination of potentials of the law of `V_x` is the expectation of the same
combination of distances.

Proof.  Unfold `potential`; from right to left, `integral_finsetSum` with
`(integrable_abs_sub_powerMeasure hx hk (τ j)).const_mul (q j)` and `integral_const_mul`. -/
theorem sum_mul_potential_eq_integral (hx : x ∈ Icc (0 : ℝ) 1) (hk : 0 < k) {m : ℕ}
    (q τ : Fin m → ℝ) :
    ∑ j, q j * potential x k (τ j) = ∫ V, ∑ j, q j * |V - τ j| ∂powerMeasure x k := by
  rw [integral_finsetSum _ fun j _ =>
    (integrable_abs_sub_powerMeasure hx hk (τ j)).const_mul (q j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  rfl

/-- Opposite orientations: `(1 - k) * E[potential y k (1 - V_x)] = Dxy x y k`, the identity
`(1 - k) * E|V_x + V_y - 1| = Dxy x y k` with the inner expectation written as a potential. -/
theorem integral_potential_one_sub_powerMeasure (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ V, potential y k (1 - V) ∂powerMeasure x k = Dxy x y k := by
  simp_rw [← integral_abs_add_sub_one]
  exact integral_abs_powerMeasure hx hy hk

/-- Same orientation (formula (30) of the written proof, both positive parts): for independent
`V_x`, `V_y`, `(1 - k) * E|V_y - V_x| ≤ x ^ k * (1 - y ^ k) + y ^ k * (1 - x ^ k)`, with the
inner expectation written as a potential.

Proof sketch.  Pointwise `|s - v| = max (v - s) 0 + max (s - v) 0`, and both positive parts are
integrable for `powerMeasure y k` (`integrable_powerMeasure hy hk.1` with the bound `1 + |v|`),
so `potential y k v = ∫ s, max (v - s) 0 + ∫ s, max (s - v) 0` (`integral_add`).  The function
`v ↦ ∫ s, max (s - v) 0 ∂powerMeasure y k` is integrable for `powerMeasure x k`
(`(integrable_posPart_sub_prod hx hy hk.1).integral_prod_left`), and so is
`v ↦ potential y k v` (`integrable_powerMeasure hx hk.1` with
`(continuous_potential hy hk.1).measurable` and the bound `potential_nonneg`,
`potential_le_one`); hence so is the first term, as their difference (`Integrable.sub`).  Then
`integral_add` for the outer integral, `mul_add`, and `integral_posPart_same_le hx hy hk`,
`integral_posPart_same_le_swap hx hy hk`. -/
theorem integral_potential_powerMeasure_le (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    (1 - k) * ∫ V, potential y k V ∂powerMeasure x k ≤
      x ^ k * (1 - y ^ k) + y ^ k * (1 - x ^ k) := by
  sorry

/-! ### Sanity checks -/

/-- For the point mass at `0` (`x = 0`) the opposite-orientation identity is the potential of
`V_y` at `1`. -/
example (k y : ℝ) : ∫ V, potential y k (1 - V) ∂powerMeasure 0 k = potential y k 1 := by
  simp

/-- A Dirac measure at a point of `[0, 1]` gives no mass to the complement of `[0, 1]`. -/
example (hx : x ∈ Icc (0 : ℝ) 1) : Measure.dirac x (Icc (0 : ℝ) 1)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  simp [hx]

/-- With one term of weight one, `sum_mul_potential_eq_integral` is the definition of the
potential. -/
example (τ : ℝ) : potential x k τ = ∫ V, |V - τ| ∂powerMeasure x k :=
  rfl

end Extremal

end Auctions
