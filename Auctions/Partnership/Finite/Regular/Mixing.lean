/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Regular.Mixture

/-!
# Two steps with a dominating mixture of power laws

Let `ρ` be a probability measure on `[0, 1]` (in the parameter `x` of the law of `V_x`) such
that the weighted family `(w, v)` is dominated potential by potential:

  `∑ i, w i * |v i - τ| ≤ ∫ x, potential x k τ ∂ρ` for every `τ`.

* `mul_sum_le_of_dominated` (finite test family): if
  `κ * ∑ j, q j * potential x k (τ j) ≤ e₀ + e₁ * x ^ k` for every `x ∈ [0, 1]`, with `q ≥ 0`
  and `κ ≥ 0`, then `κ * ∑ j, q j * ∑ i, w i * |v i - τ j| ≤ e₀ + e₁ * ∫ x, x ^ k ∂ρ`.
* `mul_integral_le_of_dominated` (test points drawn from a probability measure `ν` on `[0, 1]`
  and moved by a continuous `σ` that maps `[0, 1]` into itself): if
  `κ * ∫ V, potential y k (σ V) ∂ν ≤ e₀ + e₁ * y ^ k` for every `y ∈ [0, 1]`, then
  `κ * ∫ V, ∑ i, w i * |v i - σ V| ∂ν ≤ e₀ + e₁ * ∫ y, y ^ k ∂ρ`.

The right sides are affine in the mass `x ^ k` of the atom at `1`, so the integral for `ρ`
replaces `x ^ k` by its mean.  The second statement exchanges the integrals for `ν` and `ρ`
(`integral_sum_le_integral_integral`); this is the only exchange of integrals in the files of
the folder `Regular`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

variable {k : ℝ} {N m : ℕ}

/-- The step with a finite test family.

Proof sketch.  `κ * ∑ j, q j * ∑ i, w i * |v i - τ j| ≤ κ * ∑ j, q j * ∫ x, potential x k (τ j) ∂ρ`
by `hdom (τ j)`, `hq j`, `hκ` (`Finset.sum_le_sum`, `mul_le_mul_of_nonneg_left`).  The right
side is `∫ x, κ * ∑ j, q j * potential x k (τ j) ∂ρ` (`integral_const_mul`,
`integral_finsetSum` with `(integrable_potential_left hk hρ (τ j)).const_mul (q j)`).  By
`integral_mono_ae` with `ae_mem_Icc_of_compl_eq_zero hρ` and `hb` it is at most
`∫ x, (e₀ + e₁ * x ^ k) ∂ρ` (integrable: `integrable_const`, `integrable_rpow_left`), which is
`integral_add_mul_rpow hk.1.le hρ e₀ e₁`. -/
theorem mul_sum_le_of_dominated (hk : k ∈ Ioo (0 : ℝ) 1) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0) {w v : Fin N → ℝ}
    (hdom : ∀ τ : ℝ, ∑ i, w i * |v i - τ| ≤ ∫ x, potential x k τ ∂ρ) {q τ : Fin m → ℝ}
    (hq : ∀ j, 0 ≤ q j) {κ e₀ e₁ : ℝ} (hκ : 0 ≤ κ)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, κ * ∑ j, q j * potential x k (τ j) ≤ e₀ + e₁ * x ^ k) :
    κ * ∑ j, q j * ∑ i, w i * |v i - τ j| ≤ e₀ + e₁ * ∫ x, x ^ k ∂ρ := by
  have hint : Integrable (fun x => κ * ∑ j, q j * potential x k (τ j)) ρ :=
    (integrable_finsetSum _ fun j _ =>
      (integrable_potential_left hk hρ (τ j)).const_mul (q j)).const_mul κ
  have hint2 : Integrable (fun x : ℝ => e₀ + e₁ * x ^ k) ρ :=
    (integrable_const _).add ((integrable_rpow_left hk.1.le hρ).const_mul _)
  calc κ * ∑ j, q j * ∑ i, w i * |v i - τ j|
      ≤ κ * ∑ j, q j * ∫ x, potential x k (τ j) ∂ρ :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hdom (τ j)) (hq j)) hκ
    _ = ∫ x, κ * ∑ j, q j * potential x k (τ j) ∂ρ := by
        rw [integral_const_mul, integral_finsetSum _ fun j _ =>
          (integrable_potential_left hk hρ (τ j)).const_mul (q j)]
        simp only [integral_const_mul]
    _ ≤ ∫ x, (e₀ + e₁ * x ^ k) ∂ρ :=
        integral_mono_ae hint hint2
          ((ae_mem_Icc_of_compl_eq_zero hρ).mono fun x hx => hb x hx)
    _ = e₀ + e₁ * ∫ x, x ^ k ∂ρ := integral_add_mul_rpow hk.1.le hρ e₀ e₁

/-- Domination at test points drawn from `ν`, with the integrals exchanged.

Proof sketch.  Let `F = integrable_potential_comp_prod hk hν hρ hσ hσ01`.  Pointwise in `V`,
`∑ i, w i * |v i - σ V| ≤ ∫ y, potential y k (σ V) ∂ρ` by `hdom (σ V)`.  Both sides are
integrable for `ν`: the left side is continuous in `V`
(`integrable_of_continuousOn_Icc hν`, `continuous_finsetSum`, `Continuous.abs`), the right
side is `F.integral_prod_left`.  `integral_mono`, then `integral_integral_swap F`. -/
theorem integral_sum_le_integral_integral (hk : k ∈ Ioo (0 : ℝ) 1) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0) {w v : Fin N → ℝ}
    (hdom : ∀ τ : ℝ, ∑ i, w i * |v i - τ| ≤ ∫ x, potential x k τ ∂ρ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ01 : ∀ V ∈ Icc (0 : ℝ) 1, σ V ∈ Icc (0 : ℝ) 1) :
    ∫ V, ∑ i, w i * |v i - σ V| ∂ν ≤ ∫ y, ∫ V, potential y k (σ V) ∂ν ∂ρ := by
  have F := integrable_potential_comp_prod hk hν hρ hσ hσ01
  have hL : Integrable (fun V => ∑ i, w i * |v i - σ V|) ν :=
    integrable_of_continuousOn_Icc hν (by fun_prop : Continuous fun V =>
      ∑ i, w i * |v i - σ V|).continuousOn
  rw [← integral_integral_swap F]
  exact integral_mono hL F.integral_prod_left fun V => hdom (σ V)

/-- The step with test points drawn from a probability measure `ν` on `[0, 1]`. -/
theorem mul_integral_le_of_dominated (hk : k ∈ Ioo (0 : ℝ) 1) {ρ : Measure ℝ}
    [IsProbabilityMeasure ρ] (hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0) {w v : Fin N → ℝ}
    (hdom : ∀ τ : ℝ, ∑ i, w i * |v i - τ| ≤ ∫ x, potential x k τ ∂ρ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Icc (0 : ℝ) 1)ᶜ = 0) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hσ01 : ∀ V ∈ Icc (0 : ℝ) 1, σ V ∈ Icc (0 : ℝ) 1) {κ e₀ e₁ : ℝ} (hκ : 0 ≤ κ)
    (hb : ∀ y ∈ Icc (0 : ℝ) 1, κ * ∫ V, potential y k (σ V) ∂ν ≤ e₀ + e₁ * y ^ k) :
    κ * ∫ V, ∑ i, w i * |v i - σ V| ∂ν ≤ e₀ + e₁ * ∫ y, y ^ k ∂ρ := by
  have hint : Integrable (fun y => ∫ V, potential y k (σ V) ∂ν) ρ :=
    (integrable_potential_comp_prod hk hν hρ hσ hσ01).integral_prod_right
  have hint2 : Integrable (fun y : ℝ => e₀ + e₁ * y ^ k) ρ :=
    (integrable_const _).add ((integrable_rpow_left hk.1.le hρ).const_mul _)
  calc κ * ∫ V, ∑ i, w i * |v i - σ V| ∂ν
      ≤ κ * ∫ y, ∫ V, potential y k (σ V) ∂ν ∂ρ :=
        mul_le_mul_of_nonneg_left
          (integral_sum_le_integral_integral hk hρ hdom hν hσ hσ01) hκ
    _ = ∫ y, κ * ∫ V, potential y k (σ V) ∂ν ∂ρ := (integral_const_mul _ _).symm
    _ ≤ ∫ y, (e₀ + e₁ * y ^ k) ∂ρ :=
        integral_mono_ae (hint.const_mul κ) hint2
          ((ae_mem_Icc_of_compl_eq_zero hρ).mono fun y hy => hb y hy)
    _ = e₀ + e₁ * ∫ y, y ^ k ∂ρ := integral_add_mul_rpow hk.1.le hρ e₀ e₁

/-! ### Sanity checks -/

/-- With no test points the first step reads `0 ≤ e₀ + e₁ * ∫ x, x ^ k ∂ρ` under the hypothesis
`0 ≤ e₀ + e₁ * x ^ k` on `[0, 1]`. -/
example (hk : k ∈ Ioo (0 : ℝ) 1) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0) {w v : Fin N → ℝ}
    (hdom : ∀ τ : ℝ, ∑ i, w i * |v i - τ| ≤ ∫ x, potential x k τ ∂ρ) {e₀ e₁ : ℝ}
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ e₀ + e₁ * x ^ k) : 0 ≤ e₀ + e₁ * ∫ x, x ^ k ∂ρ := by
  have h := mul_sum_le_of_dominated hk hρ hdom (q := (fun _ => 0 : Fin 0 → ℝ))
    (τ := fun _ => 0) (fun _ => le_rfl) zero_le_one (e₀ := e₀) (e₁ := e₁)
    (fun x hx => by simpa using hb x hx)
  simpa using h

end Extremal

end Auctions
