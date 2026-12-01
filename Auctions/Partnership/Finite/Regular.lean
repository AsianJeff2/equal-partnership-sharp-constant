/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Kernel
import Auctions.Partnership.Finite.Regular.LevelIntegral
import Auctions.Partnership.Finite.Regular.Pair

/-!
# The inequality for a regular dual point of a finite instance

A finite instance at equal shares, a multiplier `k ∈ (0, 1)`, anchor weights `M₀`, `M₁`, and a
constant `c ∈ [0, 1]` with `c * Dxy x y k ≤ psi (x ^ k) (y ^ k)` on the unit square.  If the
virtual values `α = virtualValue k a p M₀` and `β = virtualValue k b q M₁` are nondecreasing,
then (`FinPartnership.Instance.regular_bound`)

  `c * (1 - k) * ∑ i, ∑ j, p i * q j * |a i - b j| ≤ ∑ i, ∑ j, p i * q j * |α i - β j|`.

The proof.  Let `K₀`, `K₁` be the inverse kernels of the two virtual maps (`exists_kernel`), so
that `a = K₀ α` and `b = K₁ β`.  For every level `t` the level indicators `level α t`,
`level β t` are indicators of upper sets of types, and their images `v = K₀ (level α t)`,
`s = K₁ (level β t)` are dominated by mixtures of power laws, in one of two orientations
(`isDominated_or_of_level`, from the statements of the folder `Contraction`).  The pair
inequality `pair_bound` gives the inequality between the two expected distances at the level
`t` (`Instance.level_bound`), and integration over the level gives the statement
(`sum_abs_le_of_forall_level`).

The files of the folder `Regular`: `Levels` (level indicators), `LevelIntegral` (integration
over the level), `Mixture` (the potential of a power law as a function of its parameter),
`Mixing` (two steps with a dominating mixture), `Dominated` (domination of the image of a level
indicator), `Pair` (pairs of dominated laws).
-/

open Set

namespace Auctions

namespace FinPartnership

namespace Instance

variable {n m : ℕ} (I : Instance n m)

/-- The inequality at one level.  Let `f`, `g` be nondecreasing, and let `v`, `s` be the vectors
whose virtual values are the level indicators of `f` and `g` at the level `t`.  Then
`c * (1 - k)` times the expected distance of `v` and `s` is at most the expected distance of the
two level indicators. -/
theorem level_bound {c k : ℝ} {M₀ : Fin n → ℝ} {M₁ : Fin m → ℝ} (hk : k ∈ Ioo (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      c * Extremal.Dxy x y k ≤ Extremal.psi (x ^ k) (y ^ k))
    (hM₀ : M₀ ∈ anchors n) (hM₁ : M₁ ∈ anchors m) {f : Fin n → ℝ} {g : Fin m → ℝ}
    (hf : Monotone f) (hg : Monotone g) (t : ℝ) {v : Fin n → ℝ} {s : Fin m → ℝ}
    (hv : virtualValue k v I.p M₀ = level f t) (hsv : virtualValue k s I.q M₁ = level g t) :
    c * (1 - k) * ∑ i, ∑ j, I.p i * I.q j * |v i - s j| ≤
      ∑ i, ∑ j, I.p i * I.q j * |level f t i - level g t j| := by
  rw [sum_abs_level_sub I.sum_p I.sum_q f g t]
  exact pair_bound hk hc hs (fun i => (I.p_pos i).le) (fun j => (I.q_pos j).le)
    (isDominated_or_of_level hk I.p_pos I.sum_p hM₀ hf t hv)
    (isDominated_or_of_level hk I.q_pos I.sum_q hM₁ hg t hsv)

/-- **Headline** (regular dual points).  Let `k ∈ (0, 1)`, let `c ∈ [0, 1]` satisfy the scalar
inequality `c * Dxy x y k ≤ psi (x ^ k) (y ^ k)` on the unit square, and let `M₀`, `M₁` be
anchor weights for which the virtual values of both partners are nondecreasing.  Then
`c * (1 - k)` times the expected distance `∑ i, ∑ j, p i * q j * |a i - b j|` of the values is
at most the expected distance of the virtual values. -/
theorem regular_bound {c k : ℝ} {M₀ : Fin n → ℝ} {M₁ : Fin m → ℝ}
    (hk : k ∈ Ioo (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hs : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      c * Extremal.Dxy x y k ≤ Extremal.psi (x ^ k) (y ^ k))
    (hM₀ : M₀ ∈ anchors n) (hM₁ : M₁ ∈ anchors m)
    (hα : Monotone (virtualValue k I.a I.p M₀)) (hβ : Monotone (virtualValue k I.b I.q M₁)) :
    c * (1 - k) * ∑ i, ∑ j, I.p i * I.q j * |I.a i - I.b j| ≤
      ∑ i, ∑ j, I.p i * I.q j * |virtualValue k I.a I.p M₀ i - virtualValue k I.b I.q M₁ j| := by
  obtain ⟨K₀, -, hrow₀, hleft₀, hright₀, -⟩ := exists_kernel hk hM₀ I.p_pos I.sum_p
  obtain ⟨K₁, -, hrow₁, hleft₁, hright₁, -⟩ := exists_kernel hk hM₁ I.q_pos I.sum_q
  have h := sum_abs_le_of_forall_level hrow₀ hrow₁ (fun i => (I.p_pos i).le)
    (fun j => (I.q_pos j).le) (mul_nonneg hc.1 (sub_nonneg.2 hk.2.le))
    (virtualValue k I.a I.p M₀) (virtualValue k I.b I.q M₁)
    fun t => I.level_bound hk hc hs hM₀ hM₁ hα hβ t (hright₀ _) (hright₁ _)
  rwa [hleft₀, hleft₁] at h

/-! ### Sanity checks -/

/-- The left side of `regular_bound` is `2 * c * (1 - k)` times the first best `I.fb`. -/
example (c k : ℝ) :
    c * (1 - k) * ∑ i, ∑ j, I.p i * I.q j * |I.a i - I.b j| = 2 * c * (1 - k) * I.fb := by
  have h : I.fb = (∑ i, ∑ j, I.p i * I.q j * |I.a i - I.b j|) / 2 := by
    simp only [fb, Finset.sum_div]
  rw [h]
  ring

/-- At a level below all the virtual values both level indicators are the constant `1`, and the
right side of `level_bound` vanishes. -/
example (f : Fin n → ℝ) (g : Fin m → ℝ) (t : ℝ) (hf : ∀ i, t < f i) (hg : ∀ j, t < g j) :
    ∑ i, ∑ j, I.p i * I.q j * |level f t i - level g t j| = 0 := by
  simp [level, hf, hg]

end Instance

end FinPartnership

end Auctions
