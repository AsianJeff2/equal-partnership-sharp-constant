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
  rw [stretchMass_eq_mul p Δ hh]
  have hne : p h + Δ h ≠ 0 := (add_pos hp hΔ).ne'
  field_simp
  ring

/-- The flow of the values, identity (28):
`k / (1 - k) * (Δ_h v_{h+1} - (Δ_h + p_h) v_h) = p_h v_h`.

Proof sketch.  `stretchValue_eq_mul`, then `field_simp` and `ring` with `p h + k * Δ h ≠ 0` and
`1 - k ≠ 0`. -/
theorem stretchValue_flow (hk : k ∈ Ioo (0 : ℝ) 1) (hh : h < b) (hp : 0 < p h) (hΔ : 0 < Δ h) :
    k / (1 - k) * (Δ h * stretchValue k p Δ b (h + 1) - (Δ h + p h) * stretchValue k p Δ b h) =
      p h * stretchValue k p Δ b h := by
  rw [stretchValue_eq_mul k p Δ hh]
  have hne : p h + k * Δ h ≠ 0 := (add_pos hp (mul_pos hk.1 hΔ)).ne'
  have hk1 : 1 - k ≠ 0 := (sub_pos.2 hk.2).ne'
  field_simp
  ring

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
  have hph : 0 < p h := hp h le_rfl hh
  have hΔh : 0 < Δ h := hΔ h le_rfl hh
  have hp' : ∀ l, h + 1 ≤ l → l < b → 0 < p l := fun l h1 h2 => hp l (by omega) h2
  have hΔ' : ∀ l, h + 1 ≤ l → l < b → 0 < Δ l := fun l h1 h2 => hΔ l (by omega) h2
  have hx := stretchAtom_pos hk.1 hp hΔ
  have hy := stretchAtom_pos hk.1 hp' hΔ'
  have h1 := stretchWeight_mul_atom_rpow hk hp hΔ
  have h2 := stretchWeight_mul_atom_rpow hk hp' hΔ'
  have hyk : 0 < stretchAtom k p Δ b (h + 1) ^ k := Real.rpow_pos_of_pos hy k
  rw [Real.div_rpow hx.le hy.le]
  calc (Δ h + p h) * stretchWeight k p Δ b h *
        (stretchAtom k p Δ b h ^ k / stretchAtom k p Δ b (h + 1) ^ k)
      = (Δ h + p h) * (stretchWeight k p Δ b h * stretchAtom k p Δ b h ^ k) /
          stretchAtom k p Δ b (h + 1) ^ k := by ring
    _ = Δ h * (stretchWeight k p Δ b (h + 1) * stretchAtom k p Δ b (h + 1) ^ k) /
          stretchAtom k p Δ b (h + 1) ^ k := by
        rw [h1, stretchMass_flow hh hph hΔh, ← h2]
    _ = Δ h * stretchWeight k p Δ b (h + 1) := by
        field_simp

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
  have hph : 0 < p h := hp h le_rfl hh
  have hΔh : 0 < Δ h := hΔ h le_rfl hh
  have hp' : ∀ l, h + 1 ≤ l → l < b → 0 < p l := fun l h1 h2 => hp l (by omega) h2
  have hΔ' : ∀ l, h + 1 ≤ l → l < b → 0 < Δ l := fun l h1 h2 => hΔ l (by omega) h2
  have hx := stretchAtom_pos hk.1 hp hΔ
  have hy := stretchAtom_pos hk.1 hp' hΔ'
  have h1 := stretchWeight_mul_atom_rpow hk hp hΔ
  have h2 := stretchWeight_mul_atom_rpow hk hp' hΔ'
  have hv := stretchWeight_mul_atom hk.1 hp hΔ
  have hv' := stretchWeight_mul_atom hk.1 hp' hΔ'
  set x := stretchAtom k p Δ b h
  set y := stretchAtom k p Δ b (h + 1)
  have hyy : y ^ k * y ^ (1 - k) = y := by
    rw [← Real.rpow_add hy]
    simp
  have key : (Δ h + p h) * stretchWeight k p Δ b h * x ^ k * y ^ (1 - k) =
      Δ h * stretchValue k p Δ b (h + 1) := by
    calc (Δ h + p h) * stretchWeight k p Δ b h * x ^ k * y ^ (1 - k)
        = (Δ h + p h) * (stretchWeight k p Δ b h * x ^ k) * y ^ (1 - k) := by ring
      _ = Δ h * (stretchWeight k p Δ b (h + 1) * y ^ k) * y ^ (1 - k) := by
          rw [h1, stretchMass_flow hh hph hΔh, ← h2]
      _ = Δ h * (stretchWeight k p Δ b (h + 1) * (y ^ k * y ^ (1 - k))) := by ring
      _ = Δ h * stretchValue k p Δ b (h + 1) := by rw [hyy, hv']
  unfold Extremal.powerBlockMoment
  calc (Δ h + p h) * stretchWeight k p Δ b h * (k / (1 - k) * (x ^ k * y ^ (1 - k) - x))
      = k / (1 - k) * ((Δ h + p h) * stretchWeight k p Δ b h * x ^ k * y ^ (1 - k) -
          (Δ h + p h) * (stretchWeight k p Δ b h * x)) := by ring
    _ = p h * stretchValue k p Δ b h := by
        rw [key, hv]
        exact stretchValue_flow hk hh hph hΔh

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
  have hf := stretchWeight_flow hk hh hp hΔ
  unfold stretchRest Extremal.powerBlockMass
  linear_combination (-1 : ℝ) * hf

/-- The rest of a block is nonnegative.

Proof sketch.  By `stretchRest_eq` it suffices that `c * powerBlockMass ≤ p_h` for
`c = (Δ_h + p_h) π_h ≥ 0`.  By `Extremal.mul_powerBlockMass_le_powerBlockMoment` (with
`stretchAtom_le_succ`) and `stretchWeight_mul_powerBlockMoment`,
`x_h * (c * powerBlockMass) ≤ c * powerBlockMoment = p_h v_h = p_h π_h x_h`
(`stretchWeight_mul_atom`), so `c * powerBlockMass ≤ p_h π_h ≤ p_h` (`stretchWeight_le_one`). -/
theorem stretchRest_nonneg (hk : k ∈ Ioo (0 : ℝ) 1) (hh : h < b)
    (hp : ∀ l, h ≤ l → l < b → 0 < p l) (hΔ : ∀ l, h ≤ l → l < b → 0 < Δ l) :
    0 ≤ stretchRest k p Δ b h := by
  have hph : 0 < p h := hp h le_rfl hh
  have hΔh : 0 < Δ h := hΔ h le_rfl hh
  have hp' : ∀ l, h + 1 ≤ l → l < b → 0 < p l := fun l h1 h2 => hp l (by omega) h2
  have hΔ' : ∀ l, h + 1 ≤ l → l < b → 0 < Δ l := fun l h1 h2 => hΔ l (by omega) h2
  have hx := stretchAtom_pos hk.1 hp hΔ
  have hy := stretchAtom_pos hk.1 hp' hΔ'
  have hc : 0 ≤ (Δ h + p h) * stretchWeight k p Δ b h :=
    mul_nonneg (add_pos hΔh hph).le (stretchWeight_pos hk.1 hp hΔ).le
  have hm := Extremal.mul_powerBlockMass_le_powerBlockMoment hk hx
    (stretchAtom_le_succ hk hh hp hΔ)
  have hmom := stretchWeight_mul_powerBlockMoment hk hh hp hΔ
  have hv := stretchWeight_mul_atom hk.1 hp hΔ
  have hπ := stretchWeight_le_one hk hp hΔ
  rw [stretchRest_eq hk hh hp hΔ, sub_nonneg]
  set x := stretchAtom k p Δ b h
  set y := stretchAtom k p Δ b (h + 1)
  set π := stretchWeight k p Δ b h
  set M := Extremal.powerBlockMass x y k
  have : x * ((Δ h + p h) * π * M) ≤ x * p h := by
    calc x * ((Δ h + p h) * π * M) = (Δ h + p h) * π * (x * M) := by ring
      _ ≤ (Δ h + p h) * π * Extremal.powerBlockMoment x y k :=
          mul_le_mul_of_nonneg_left hm hc
      _ = p h * stretchValue k p Δ b h := hmom
      _ = p h * π * x := by rw [← hv]; ring
      _ ≤ x * p h := by nlinarith [mul_nonneg (mul_nonneg hph.le hx.le) (sub_nonneg.2 hπ)]
  exact le_of_mul_le_mul_left this hx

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
  have hph : 0 < p h := hp h le_rfl hh
  have hΔh : 0 < Δ h := hΔ h le_rfl hh
  have hp' : ∀ l, h + 1 ≤ l → l < b → 0 < p l := fun l h1 h2 => hp l (by omega) h2
  have hΔ' : ∀ l, h + 1 ≤ l → l < b → 0 < Δ l := fun l h1 h2 => hΔ l (by omega) h2
  have hx := stretchAtom_pos hk.1 hp hΔ
  have hy := stretchAtom_pos hk.1 hp' hΔ'
  have hc : 0 ≤ (Δ h + p h) * stretchWeight k p Δ b h :=
    mul_nonneg (add_pos hΔh hph).le (stretchWeight_pos hk.1 hp hΔ).le
  have hB := Extremal.abs_powerBlockMoment_sub_add_le_potential hk hx
    (stretchAtom_le_succ hk hh hp hΔ) (stretchAtom_le_one hk hp' hΔ') τ
  have hmom := stretchWeight_mul_powerBlockMoment hk hh hp hΔ
  have hmass := stretchRest_eq hk hh hp hΔ
  have hflow := stretchWeight_flow hk hh hp hΔ
  have hrest := stretchRest_nonneg hk hh hp hΔ
  set x := stretchAtom k p Δ b h
  set y := stretchAtom k p Δ b (h + 1)
  set c := (Δ h + p h) * stretchWeight k p Δ b h
  set M := Extremal.powerBlockMass x y k
  set Mo := Extremal.powerBlockMoment x y k
  set r := stretchRest k p Δ b h
  set v := stretchValue k p Δ b h
  have e : p h * v - τ * (p h - r) = c * (Mo - τ * M) := by
    rw [hmass, ← hmom]
    ring
  have habs : |p h * v - τ * (p h - r)| = c * |Mo - τ * M| := by
    rw [e, abs_mul, abs_of_nonneg hc]
  have hB' : c * |Mo - τ * M| + c * (x / y) ^ k * Extremal.potential y k τ ≤
      c * Extremal.potential x k τ := by
    have := mul_le_mul_of_nonneg_left hB hc
    linarith [mul_add c |Mo - τ * M| ((x / y) ^ k * Extremal.potential y k τ),
      mul_assoc c ((x / y) ^ k) (Extremal.potential y k τ)]
  rw [hflow] at hB'
  have tri : p h * |v - τ| ≤ |p h * v - τ * (p h - r)| + r * |τ| := by
    calc p h * |v - τ| = |(p h * v - τ * (p h - r)) + -(τ * r)| := by
          rw [← abs_of_pos hph, ← abs_mul, abs_of_pos hph]
          congr 1
          ring
      _ ≤ |p h * v - τ * (p h - r)| + |-(τ * r)| := abs_add_le _ _
      _ = |p h * v - τ * (p h - r)| + r * |τ| := by
          rw [abs_neg, abs_mul, abs_of_nonneg hrest, mul_comm |τ| r]
  linarith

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
  have hph : 0 < p h := hp h le_rfl hh
  have hB := block_bound hk hh hp hΔ τ
  set v := stretchValue k p Δ b h
  have tri : |s * v - τ| ≤ s * |v - τ| + (1 - s) * |τ| := by
    calc |s * v - τ| = |s * (v - τ) + (1 - s) * -τ| := by
          congr 1
          ring
      _ ≤ |s * (v - τ)| + |(1 - s) * -τ| := abs_add_le _ _
      _ = s * |v - τ| + (1 - s) * |τ| := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.2 hs.2)]
  have h1 := mul_le_mul_of_nonneg_left tri hph.le
  have h2 := mul_le_mul_of_nonneg_left hB hs.1
  nlinarith [h1, h2]

/-! ### Sanity checks -/

/-- For the last block of a stretch the upper atom is `1` and its weight is `1`: the rest is
`p + Δ - (Δ + p) * π`. -/
example (k : ℝ) (p Δ : ℕ → ℝ) (h : ℕ) :
    stretchRest k p Δ (h + 1) h =
      p h - (Δ h + p h) * stretchWeight k p Δ (h + 1) h + Δ h := by
  simp [stretchRest]

end FinPartnership

end Auctions
