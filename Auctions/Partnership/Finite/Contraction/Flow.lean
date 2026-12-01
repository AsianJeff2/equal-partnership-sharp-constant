/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Contraction.Atoms
import Auctions.Partnership.Finite.Contraction.Block

/-!
# One block of a stretch

Notation of `Atoms.lean`: values `v_h`, masses `ϑ_h`, atoms `x_h`, weights `π_h` of a stretch
`[a, b)`, and `Φ(x, τ) = Extremal.potential x k τ`.  For `h < b` the mass `(Δ_h + p_h) π_h` of
the power law at `x_h` is cut at `x_{h+1}`: the part above `x_{h+1}` is the mass
`Δ_h π_{h+1}` of the power law at `x_{h+1}` (`stretchWeight_flow`), and the block
`[x_h, x_{h+1})` has first moment `p_h v_h` (`stretchWeight_mul_powerBlockMoment`) and mass
`p_h - stretchRest`, where `stretchRest ≥ 0` (`stretchRest_nonneg`).  With the block inequality
of `Block.lean` this gives

    p_h |v_h - τ| ≤ (Δ_h + p_h) π_h Φ(x_h, τ) - Δ_h π_{h+1} Φ(x_{h+1}, τ) + stretchRest_h |τ|

(`block_bound`), and the same with `v_h` scaled by `s ∈ [0, 1]` (`scaled_block_bound`).
-/

open Set

namespace Auctions

namespace FinPartnership

variable {k : ℝ} {p Δ : ℕ → ℝ} {b h : ℕ}

/-- The flow of the masses: `(Δ_h + p_h) ϑ_h = Δ_h ϑ_{h+1}`.

Proof sketch.  `stretchMass_eq_mul`, then `field_simp` and `ring` with `p h + Δ h ≠ 0`. -/
theorem stretchMass_flow (hh : h < b) (hp : 0 < p h) (hΔ : 0 < Δ h) :
    (Δ h + p h) * stretchMass p Δ b h = Δ h * stretchMass p Δ b (h + 1) := by
  sorry

/-- The flow of the values, identity (28):
`k / (1 - k) * (Δ_h v_{h+1} - (Δ_h + p_h) v_h) = p_h v_h`.

Proof sketch.  `stretchValue_eq_mul`, then `field_simp` and `ring` with `p h + k * Δ h ≠ 0` and
`1 - k ≠ 0`. -/
theorem stretchValue_flow (hk : k ∈ Ioo (0 : ℝ) 1) (hh : h < b) (hp : 0 < p h) (hΔ : 0 < Δ h) :
    k / (1 - k) * (Δ h * stretchValue k p Δ b (h + 1) - (Δ h + p h) * stretchValue k p Δ b h) =
      p h * stretchValue k p Δ b h := by
  sorry

/-- The flow of the weights: the part of the mass `(Δ_h + p_h) π_h` of the power law at `x_h`
that lies above `x_{h+1}` is `Δ_h π_{h+1}`.

Proof sketch.  `Real.div_rpow` (positive atoms); by `stretchWeight_mul_atom_rpow` at `h` and at
`h + 1`, `π_h x_h ^ k = ϑ_h` and `π_{h+1} = ϑ_{h+1} / x_{h+1} ^ k`; conclude with
`stretchMass_flow`. -/
theorem stretchWeight_flow (hk : k ∈ Ioo (0 : ℝ) 1) (hh : h < b)
    (hp : ∀ l, h ≤ l → l < b → 0 < p l) (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) :
    (Δ h + p h) * stretchWeight k p Δ b h *
        (stretchAtom k p Δ b h / stretchAtom k p Δ b (h + 1)) ^ k =
      Δ h * stretchWeight k p Δ b (h + 1) := by
  sorry

/-- The first moment of the block `[x_h, x_{h+1})` of the mass `(Δ_h + p_h) π_h` is `p_h v_h`.

Proof sketch.  Unfold `Extremal.powerBlockMoment`.  `(Δ_h + p_h) π_h x_h ^ k = Δ_h ϑ_{h+1}`
(`stretchWeight_mul_atom_rpow`, `stretchMass_flow`) and
`ϑ_{h+1} x_{h+1} ^ (1 - k) = π_{h+1} x_{h+1} ^ k x_{h+1} ^ (1 - k) = π_{h+1} x_{h+1} = v_{h+1}`
(`Real.rpow_add`, `stretchWeight_mul_atom`); also `π_h x_h = v_h`.  The claim is then
`stretchValue_flow`. -/
theorem stretchWeight_mul_powerBlockMoment (hk : k ∈ Ioo (0 : ℝ) 1) (hh : h < b)
    (hp : ∀ l, h ≤ l → l < b → 0 < p l) (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) :
    (Δ h + p h) * stretchWeight k p Δ b h *
        Extremal.powerBlockMoment (stretchAtom k p Δ b h) (stretchAtom k p Δ b (h + 1)) k =
      p h * stretchValue k p Δ b h := by
  sorry

/-- The part of the probability `p_h` that the block `[x_h, x_{h+1})` does not carry; it is
placed at zero. -/
noncomputable def stretchRest (k : ℝ) (p Δ : ℕ → ℝ) (b h : ℕ) : ℝ :=
  p h - (Δ h + p h) * stretchWeight k p Δ b h + Δ h * stretchWeight k p Δ b (h + 1)

/-- The mass of the block `[x_h, x_{h+1})` of the mass `(Δ_h + p_h) π_h` is `p_h - stretchRest`.

Proof sketch.  Unfold `stretchRest` and `Extremal.powerBlockMass`, expand, and use
`stretchWeight_flow`. -/
theorem stretchRest_eq (hk : k ∈ Ioo (0 : ℝ) 1) (hh : h < b)
    (hp : ∀ l, h ≤ l → l < b → 0 < p l) (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) :
    stretchRest k p Δ b h = p h - (Δ h + p h) * stretchWeight k p Δ b h *
      Extremal.powerBlockMass (stretchAtom k p Δ b h) (stretchAtom k p Δ b (h + 1)) k := by
  sorry

/-- The rest of a block is nonnegative.

Proof sketch.  By `stretchRest_eq` it suffices that `c * powerBlockMass ≤ p_h` for
`c = (Δ_h + p_h) π_h ≥ 0`.  By `Extremal.mul_powerBlockMass_le_powerBlockMoment` (with
`stretchAtom_le_succ`) and `stretchWeight_mul_powerBlockMoment`,
`x_h * (c * powerBlockMass) ≤ c * powerBlockMoment = p_h v_h = p_h π_h x_h`
(`stretchWeight_mul_atom`), so `c * powerBlockMass ≤ p_h π_h ≤ p_h` (`stretchWeight_le_one`). -/
theorem stretchRest_nonneg (hk : k ∈ Ioo (0 : ℝ) 1) (hh : h < b)
    (hp : ∀ l, h ≤ l → l < b → 0 < p l) (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) :
    0 ≤ stretchRest k p Δ b h := by
  sorry

/-- The bound of one block.

Proof sketch.  Multiply `Extremal.abs_powerBlockMoment_sub_add_le_potential` (for `x = x_h`,
`y = x_{h+1}`; hypotheses from `stretchAtom_pos`, `stretchAtom_le_succ`, `stretchAtom_le_one`)
by `c = (Δ_h + p_h) π_h ≥ 0` and move `c` inside the absolute value (`abs_mul`,
`abs_of_nonneg`).  Then `c * powerBlockMoment = p_h v_h` (`stretchWeight_mul_powerBlockMoment`),
`c * powerBlockMass = p_h - stretchRest` (`stretchRest_eq`) and
`c * (x_h / x_{h+1}) ^ k = Δ_h π_{h+1}` (`stretchWeight_flow`).  Finally
`p_h |v_h - τ| = |(p_h v_h - τ (p_h - rest)) - τ rest| ≤ |p_h v_h - τ (p_h - rest)| + rest |τ|`
(`abs_sub`, `abs_mul`, `stretchRest_nonneg`). -/
theorem block_bound (hk : k ∈ Ioo (0 : ℝ) 1) (hh : h < b)
    (hp : ∀ l, h ≤ l → l < b → 0 < p l) (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) (τ : ℝ) :
    p h * |stretchValue k p Δ b h - τ| ≤
      (Δ h + p h) * stretchWeight k p Δ b h * Extremal.potential (stretchAtom k p Δ b h) k τ -
        Δ h * stretchWeight k p Δ b (h + 1) *
          Extremal.potential (stretchAtom k p Δ b (h + 1)) k τ +
        stretchRest k p Δ b h * |τ| := by
  sorry

/-- The bound of one block for the value scaled by `s ∈ [0, 1]`: the scaled value is the mean
of `v_h` (weight `s`) and `0` (weight `1 - s`).

Proof sketch.  `s * v - τ = s * (v - τ) + (1 - s) * (-τ)`, so
`|s * v - τ| ≤ s * |v - τ| + (1 - s) * |τ|` (`abs_add_le`, `abs_mul`, `abs_of_nonneg`,
`abs_neg`).  Multiply by `p_h > 0` and use `block_bound` times `s ≥ 0`. -/
theorem scaled_block_bound (hk : k ∈ Ioo (0 : ℝ) 1) (hh : h < b)
    (hp : ∀ l, h ≤ l → l < b → 0 < p l) (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    p h * |s * stretchValue k p Δ b h - τ| ≤
      s * ((Δ h + p h) * stretchWeight k p Δ b h *
            Extremal.potential (stretchAtom k p Δ b h) k τ -
          Δ h * stretchWeight k p Δ b (h + 1) *
            Extremal.potential (stretchAtom k p Δ b (h + 1)) k τ) +
        (s * stretchRest k p Δ b h + (1 - s) * p h) * |τ| := by
  sorry

/-! ### Sanity checks -/

/-- For the last block of a stretch the upper atom is `1` and its weight is `1`: the rest is
`p + Δ - (Δ + p) * π`. -/
example (k : ℝ) (p Δ : ℕ → ℝ) (h : ℕ) :
    stretchRest k p Δ (h + 1) h =
      p h - (Δ h + p h) * stretchWeight k p Δ (h + 1) h + Δ h := by
  simp [stretchRest]

end FinPartnership

end Auctions
