/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Regular.Dominated
import Auctions.Partnership.Finite.Regular.Mixing

/-!
# Pairs of dominated laws

Two weighted families `(p, v)` and `(q, s)`, dominated by mixtures of power laws with mean
masses `A` and `B` (`IsDominated`), `k ∈ (0, 1)`, `q ≥ 0`.

* `pair_same` (same orientation, constant one):
  `(1 - k) * ∑ i, ∑ j, p i * q j * |v i - s j| ≤ A * (1 - B) + B * (1 - A)`.
* `pair_opp` (opposite orientations): if `c ≥ 0` and `c * Dxy x y k ≤ psi (x ^ k) (y ^ k)` on
  the unit square, then `c * (1 - k) * ∑ i, ∑ j, p i * q j * |v i + s j - 1| ≤ psi A B`.
* `pair_bound`: if each of `v`, `1 - v` and each of `s`, `1 - s` is dominated in one of the two
  orientations, with mean masses `A` or `1 - A` and `B` or `1 - B`, and `c ∈ [0, 1]`, then
  `c * (1 - k) * ∑ i, ∑ j, p i * q j * |v i - s j| ≤ A * (1 - B) + B * (1 - A)`.

In each case the bound is first proved for one power law on the first side
(`mul_sum_potential_le_same`, `mul_sum_potential_le_opp`), by the scalar statements for two
power laws and `Extremal.mul_integral_le_of_dominated`, and then integrated for the mixing
measure of the first side (`Extremal.mul_sum_le_of_dominated`).
-/

open MeasureTheory Set

namespace Auctions

namespace FinPartnership

variable {n m : ℕ} {k c : ℝ} {p v : Fin n → ℝ} {q s : Fin m → ℝ} {A B : ℝ}

/-- Same orientation, one power law `V_x` on the first side: if `(q, s)` is dominated with mean
mass `B`, then `(1 - k) * ∑ j, q j * E|V_x - s j| ≤ B + (1 - 2 * B) * x ^ k`, which is
`x ^ k * (1 - B) + B * (1 - x ^ k)`.

Proof sketch.  Take `ρ` from `h₁`.  Apply `Extremal.mul_integral_le_of_dominated` with
`ν = Extremal.powerMeasure x k` (`Extremal.isProbabilityMeasure_powerMeasure hx hk.1`,
`Extremal.powerMeasure_compl_Icc hx hk.1`), `σ = id`, `κ = 1 - k`, `e₀ = x ^ k`,
`e₁ = 1 - 2 * x ^ k`; its hypothesis is `Extremal.integral_potential_powerMeasure_le hx hy hk`
after `ring`.  The conclusion is
`(1 - k) * ∫ V, ∑ j, q j * |s j - V| ∂powerMeasure x k ≤ x ^ k + (1 - 2 * x ^ k) * B`; rewrite
the left side with `Extremal.sum_mul_potential_eq_integral hx hk.1 q s` and `abs_sub_comm`. -/
theorem mul_sum_potential_le_same (hk : k ∈ Ioo (0 : ℝ) 1) (h₁ : IsDominated k q s B) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 - k) * ∑ j, q j * Extremal.potential x k (s j) ≤ B + (1 - 2 * B) * x ^ k := by
  obtain ⟨ρ, hρ1, hρ, hmean, hdom⟩ := h₁
  have := Extremal.isProbabilityMeasure_powerMeasure hx hk.1
  have h := Extremal.mul_integral_le_of_dominated hk hρ hdom
    (Extremal.powerMeasure_compl_Icc hx hk.1) (σ := id) continuous_id (fun V hV => hV)
    (κ := 1 - k) (e₀ := x ^ k) (e₁ := 1 - 2 * x ^ k) (sub_nonneg.2 hk.2.le)
    fun y hy => by
      have h := Extremal.integral_potential_powerMeasure_le hx hy hk
      simp only [id]
      linarith
  rw [hmean] at h
  rw [Extremal.sum_mul_potential_eq_integral hx hk.1 q s]
  simp only [id, abs_sub_comm (s _)] at h
  linarith

/-- Opposite orientations, one power law `V_x` on the first side: if `(q, s)` is dominated with
mean mass `B` and `c * Dxy x y k ≤ psi (x ^ k) (y ^ k)` on the unit square, then
`c * (1 - k) * ∑ j, q j * E|V_x + s j - 1| ≤ (1 - B) + (2 * B - 1) * x ^ k`, which is
`psi (x ^ k) B`.

Proof sketch.  As in `mul_sum_potential_le_same`, with `σ V = 1 - V` (continuous, and it maps
`[0, 1]` into itself), `κ = c * (1 - k)`, `e₀ = 1 - x ^ k`, `e₁ = 2 * x ^ k - 1`.  The
hypothesis: `c * (1 - k) * ∫ V, potential y k (1 - V) ∂powerMeasure x k = c * Dxy x y k`
(`Extremal.integral_potential_one_sub_powerMeasure hx hy hk`, `mul_assoc`), at most
`psi (x ^ k) (y ^ k)` by `hs`; unfold `Extremal.psi` and `ring`.  Rewrite the left side of the
conclusion with `Extremal.sum_mul_potential_eq_integral hx hk.1 q fun j => 1 - s j`, where
`|V - (1 - s j)| = |s j - (1 - V)|` (`congr 1; ring`). -/
theorem mul_sum_potential_le_opp (hk : k ∈ Ioo (0 : ℝ) 1) (hc : 0 ≤ c)
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      c * Extremal.Dxy x y k ≤ Extremal.psi (x ^ k) (y ^ k))
    (h₁ : IsDominated k q s B) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    c * (1 - k) * ∑ j, q j * Extremal.potential x k (1 - s j) ≤
      (1 - B) + (2 * B - 1) * x ^ k := by
  obtain ⟨ρ, hρ1, hρ, hmean, hdom⟩ := h₁
  have := Extremal.isProbabilityMeasure_powerMeasure hx hk.1
  have h := Extremal.mul_integral_le_of_dominated hk hρ hdom
    (Extremal.powerMeasure_compl_Icc hx hk.1) (σ := fun V => 1 - V)
    (continuous_const.sub continuous_id)
    (fun V hV => ⟨sub_nonneg.2 hV.2, sub_le_self _ hV.1⟩)
    (κ := c * (1 - k)) (e₀ := 1 - x ^ k) (e₁ := 2 * x ^ k - 1)
    (mul_nonneg hc (sub_nonneg.2 hk.2.le))
    fun y hy => by
      have h := Extremal.integral_potential_one_sub_powerMeasure hx hy hk
      have h2 := hs x hx y hy
      rw [mul_assoc, h]
      unfold Extremal.psi at h2
      linarith
  rw [hmean] at h
  rw [Extremal.sum_mul_potential_eq_integral hx hk.1 q fun j => 1 - s j]
  have e : ∀ V, ∑ j, q j * |s j - (1 - V)| = ∑ j, q j * |V - (1 - s j)| := fun V =>
    Finset.sum_congr rfl fun j _ => by
      congr 2
      ring
  simp only [e] at h
  linarith

/-- Two dominated laws with the same orientation (formula (30) of the written proof for
mixtures): the constant is one. -/
theorem pair_same (hk : k ∈ Ioo (0 : ℝ) 1) (hq : ∀ j, 0 ≤ q j) (h₀ : IsDominated k p v A)
    (h₁ : IsDominated k q s B) :
    (1 - k) * ∑ i, ∑ j, p i * q j * |v i - s j| ≤ A * (1 - B) + B * (1 - A) := by
  obtain ⟨ρ, hρ1, hρ, hmean, hdom⟩ := h₀
  have h := Extremal.mul_sum_le_of_dominated hk hρ hdom hq (κ := 1 - k) (e₀ := B)
    (e₁ := 1 - 2 * B) (sub_nonneg.2 hk.2.le) fun x hx => mul_sum_potential_le_same hk h₁ hx
  rw [hmean] at h
  have e : ∑ i, ∑ j, p i * q j * |v i - s j| = ∑ j, q j * ∑ i, p i * |v i - s j| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [e]
  calc (1 - k) * ∑ j, q j * ∑ i, p i * |v i - s j| ≤ B + (1 - 2 * B) * A := h
    _ = A * (1 - B) + B * (1 - A) := by ring

/-- Two dominated laws with opposite orientations: the scalar inequality with the constant `c`
passes to mixtures, because `psi` is affine in each mass. -/
theorem pair_opp (hk : k ∈ Ioo (0 : ℝ) 1) (hc : 0 ≤ c)
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      c * Extremal.Dxy x y k ≤ Extremal.psi (x ^ k) (y ^ k))
    (hq : ∀ j, 0 ≤ q j) (h₀ : IsDominated k p v A) (h₁ : IsDominated k q s B) :
    c * (1 - k) * ∑ i, ∑ j, p i * q j * |v i + s j - 1| ≤ Extremal.psi A B := by
  obtain ⟨ρ, hρ1, hρ, hmean, hdom⟩ := h₀
  have h := Extremal.mul_sum_le_of_dominated hk hρ hdom hq (τ := fun j => 1 - s j)
    (κ := c * (1 - k)) (e₀ := 1 - B) (e₁ := 2 * B - 1)
    (mul_nonneg hc (sub_nonneg.2 hk.2.le)) fun x hx => mul_sum_potential_le_opp hk hc hs h₁ hx
  rw [hmean] at h
  have e : ∑ i, ∑ j, p i * q j * |v i + s j - 1| =
      ∑ j, q j * ∑ i, p i * |v i - (1 - s j)| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show v i - (1 - s j) = v i + s j - 1 by ring]
    ring
  rw [e]
  calc c * (1 - k) * ∑ j, q j * ∑ i, p i * |v i - (1 - s j)| ≤ (1 - B) + (2 * B - 1) * A := h
    _ = Extremal.psi A B := by
      unfold Extremal.psi
      ring

/-- The pair inequality in all four orientations.  Let `c ∈ [0, 1]` satisfy the scalar
inequality on the unit square, and let `p`, `q` be nonnegative.  If `v` is dominated with mean
mass `A` or `1 - v` with mean mass `1 - A`, and `s` is dominated with mean mass `B` or `1 - s`
with mean mass `1 - B`, then
`c * (1 - k) * ∑ i, ∑ j, p i * q j * |v i - s j| ≤ A * (1 - B) + B * (1 - A)`.

Same orientation: `pair_same` and `c ≤ 1`.  Opposite orientations: `pair_opp` for `v` and
`1 - s` (or `1 - v` and `s`), where `psi A (1 - B) = psi (1 - A) B = A * (1 - B) + B * (1 - A)`. -/
theorem pair_bound (hk : k ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      c * Extremal.Dxy x y k ≤ Extremal.psi (x ^ k) (y ^ k))
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (h₀ : IsDominated k p v A ∨ IsDominated k p (fun i => 1 - v i) (1 - A))
    (h₁ : IsDominated k q s B ∨ IsDominated k q (fun j => 1 - s j) (1 - B)) :
    c * (1 - k) * ∑ i, ∑ j, p i * q j * |v i - s j| ≤ A * (1 - B) + B * (1 - A) := by
  have hS : 0 ≤ ∑ i, ∑ j, p i * q j * |v i - s j| := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp i) (hq j)) (abs_nonneg _)
  have hk1 : 0 ≤ 1 - k := sub_nonneg.2 hk.2.le
  have hle : c * (1 - k) * ∑ i, ∑ j, p i * q j * |v i - s j| ≤
      (1 - k) * ∑ i, ∑ j, p i * q j * |v i - s j| := by
    have h := mul_le_mul_of_nonneg_right hc.2 (mul_nonneg hk1 hS)
    linarith
  rcases h₀ with h₀ | h₀ <;> rcases h₁ with h₁ | h₁
  · exact hle.trans (pair_same hk hq h₀ h₁)
  · have h := pair_opp hk hc.1 hs hq h₀ h₁
    have e : ∀ i j, |v i + (1 - s j) - 1| = |v i - s j| := fun i j => by
      congr 1
      ring
    simp only [e] at h
    calc c * (1 - k) * ∑ i, ∑ j, p i * q j * |v i - s j| ≤ Extremal.psi A (1 - B) := h
      _ = A * (1 - B) + B * (1 - A) := by
        unfold Extremal.psi
        ring
  · have h := pair_opp hk hc.1 hs hq h₀ h₁
    have e : ∀ i j, |1 - v i + s j - 1| = |v i - s j| := fun i j => by
      rw [← abs_neg]
      congr 1
      ring
    simp only [e] at h
    calc c * (1 - k) * ∑ i, ∑ j, p i * q j * |v i - s j| ≤ Extremal.psi (1 - A) B := h
      _ = A * (1 - B) + B * (1 - A) := by
        unfold Extremal.psi
        ring
  · have h := pair_same hk hq h₀ h₁
    have e : ∀ i j, |1 - v i - (1 - s j)| = |v i - s j| := fun i j => by
      rw [← abs_neg]
      congr 1
      ring
    simp only [e] at h
    calc c * (1 - k) * ∑ i, ∑ j, p i * q j * |v i - s j|
        ≤ (1 - k) * ∑ i, ∑ j, p i * q j * |v i - s j| := hle
      _ ≤ (1 - A) * (1 - (1 - B)) + (1 - B) * (1 - (1 - A)) := h
      _ = A * (1 - B) + B * (1 - A) := by ring

/-! ### Sanity checks -/

/-- The right side of `pair_bound` is `psi` with one of the two masses reflected. -/
example (A B : ℝ) :
    Extremal.psi A (1 - B) = A * (1 - B) + B * (1 - A) ∧
      Extremal.psi (1 - A) B = A * (1 - B) + B * (1 - A) := by
  constructor <;> (unfold Extremal.psi; ring)

/-- Two laws dominated with mean masses `0` and `0` in the same orientation (both mixtures are
the point mass at the parameter `0`, the law of `V_0 = 0`) are at expected distance zero. -/
example (hk : k ∈ Ioo (0 : ℝ) 1) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j)
    (h₀ : IsDominated k p v 0) (h₁ : IsDominated k q s 0) :
    ∑ i, ∑ j, p i * q j * |v i - s j| = 0 := by
  have h := pair_same hk hq h₀ h₁
  have hS : 0 ≤ ∑ i, ∑ j, p i * q j * |v i - s j| := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hp i) (hq j)) (abs_nonneg _)
  have hk1 : 0 < 1 - k := sub_pos.2 hk.2
  nlinarith

end FinPartnership

end Auctions
