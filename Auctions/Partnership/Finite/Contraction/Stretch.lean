/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Contraction.Flow
import Auctions.Partnership.Finite.Contraction.Atomic

/-!
# The mixing measure of a stretch

Let `[a, b)` be a stretch with probabilities `p h > 0` and gaps `Δ h > 0`, a mass `z ≥ 0` below
it and a mass `A ≥ 0` above it, `z + ∑ p + A = 1`, such that `Δ h ≤ Δ (h + 1) + p (h + 1)`
inside the stretch and `Δ (b - 1) ≤ A`.  Let `t ∈ [0, 1]` scale the value of the first type
(`firstScale a t`; this is the effect of the extra weight in formula (24)).

`exists_measure_of_stretch`: there is a probability measure `ρ` on `[0, 1]`, with atoms at `0`,
at the atoms `x_h` of the stretch and at `1`, such that `∫ x ^ k ∂ρ = A` and, for every `τ`,

    z |τ| + ∑ h ∈ [a, b), p h * |firstScale a t h * v_h - τ| + A |1 - τ| ≤ ∫ E|V_x - τ| ∂ρ(x).

The atom `x_h` has mass `atomMass`, the atom `1` has mass `A - inflow Δ a t b`, and the atom `0`
has mass `z + ∑ zeroMass`.  The proof adds the block bounds `scaled_block_bound` and telescopes
(`sum_flow`): the mass that leaves the block `h` upwards, `firstScale a t h * Δ h * π_{h+1}`,
is the `inflow` of the block `h + 1`.
-/

open MeasureTheory Set

namespace Auctions

namespace FinPartnership

variable {k z A t : ℝ} {p Δ : ℕ → ℝ} {a b h : ℕ}

/-- The scale of the value of the type `h`: `t` at the first type `a` of the stretch, `1`
elsewhere. -/
def firstScale (a : ℕ) (t : ℝ) (h : ℕ) : ℝ :=
  if h = a then t else 1

/-- The mass that enters the block `h` from the block `h - 1`: zero at the first block. -/
noncomputable def inflow (Δ : ℕ → ℝ) (a : ℕ) (t : ℝ) (h : ℕ) : ℝ :=
  if h ≤ a then 0 else firstScale a t (h - 1) * Δ (h - 1)

/-- The mass of the atom `x_h` in the mixing measure. -/
noncomputable def atomMass (k : ℝ) (p Δ : ℕ → ℝ) (a b : ℕ) (t : ℝ) (h : ℕ) : ℝ :=
  (firstScale a t h * (Δ h + p h) - inflow Δ a t h) * stretchWeight k p Δ b h

/-- The mass that the block `h` contributes to the atom at zero. -/
noncomputable def zeroMass (k : ℝ) (p Δ : ℕ → ℝ) (a b : ℕ) (t : ℝ) (h : ℕ) : ℝ :=
  firstScale a t h * stretchRest k p Δ b h + (1 - firstScale a t h) * p h

@[simp] theorem inflow_self (Δ : ℕ → ℝ) (a : ℕ) (t : ℝ) : inflow Δ a t a = 0 := by
  simp [inflow]

theorem inflow_succ (Δ : ℕ → ℝ) (t : ℝ) (hah : a ≤ h) :
    inflow Δ a t (h + 1) = firstScale a t h * Δ h := by
  have h1 : ¬ h + 1 ≤ a := by omega
  simp [inflow, h1]

theorem firstScale_mem_Icc (a h : ℕ) (ht : t ∈ Icc (0 : ℝ) 1) :
    firstScale a t h ∈ Icc (0 : ℝ) 1 := by
  unfold firstScale
  split_ifs
  · exact ht
  · exact ⟨zero_le_one, le_rfl⟩

/-- The potential of the point mass at `0`. -/
theorem potential_zero_left (k τ : ℝ) : Extremal.potential 0 k τ = |τ| := by
  simp [Extremal.potential]

/-- The potential of the point mass at `1`. -/
theorem potential_one_left (k τ : ℝ) : Extremal.potential 1 k τ = |1 - τ| := by
  simp [Extremal.potential]

/-- Telescoping along the stretch, for an arbitrary sequence `g`.

Proof sketch.  With `f h = inflow Δ a t h * g h`, `Finset.sum_Ico_sub f hab` gives
`∑ h ∈ Ico a b, (f (h + 1) - f h) = f b - f a`, where `f a = 0` (`inflow_self`) and
`f (h + 1) = firstScale a t h * Δ h * g (h + 1)` for `a ≤ h` (`inflow_succ`, under
`Finset.sum_congr` with `Finset.mem_Ico`).  The rest is `Finset.sum_sub_distrib` and `ring`. -/
theorem sum_flow (p Δ : ℕ → ℝ) (t : ℝ) (g : ℕ → ℝ) (hab : a ≤ b) :
    ∑ h ∈ Finset.Ico a b, firstScale a t h * ((Δ h + p h) * g h - Δ h * g (h + 1)) =
      ∑ h ∈ Finset.Ico a b, (firstScale a t h * (Δ h + p h) - inflow Δ a t h) * g h -
        inflow Δ a t b * g b := by
  sorry

/-- The masses of the atoms of the stretch are nonnegative.

Proof sketch.  `stretchWeight_pos` and `mul_nonneg`; the first factor in three cases.  `h = a`:
it is `t * (Δ a + p a) ≥ 0`.  `h = a + 1`: it is `Δ h + p h - t * Δ a ≥ Δ h + p h - Δ a ≥ 0`
by `hstep a` and `t ≤ 1`, `0 < Δ a`.  `a + 1 < h`: it is `Δ h + p h - Δ (h - 1) ≥ 0` by
`hstep (h - 1)`.  (`firstScale`, `inflow` unfold with `if_pos`/`if_neg` and `omega`.) -/
theorem atomMass_nonneg (hk : k ∈ Ioo (0 : ℝ) 1) (hah : a ≤ h) (hhb : h < b)
    (hp : ∀ l, a ≤ l → l < b → 0 < p l) (hΔ : ∀ l, a ≤ l → l < b → 0 < Δ l)
    (hstep : ∀ l, a ≤ l → l + 1 < b → Δ l ≤ Δ (l + 1) + p (l + 1)) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ atomMass k p Δ a b t h := by
  sorry

/-- The contributions to the atom at zero are nonnegative.

Proof sketch.  `firstScale_mem_Icc`, `stretchRest_nonneg` and `0 < p h`. -/
theorem zeroMass_nonneg (hk : k ∈ Ioo (0 : ℝ) 1) (hah : a ≤ h) (hhb : h < b)
    (hp : ∀ l, a ≤ l → l < b → 0 < p l) (hΔ : ∀ l, a ≤ l → l < b → 0 < Δ l)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ zeroMass k p Δ a b t h := by
  sorry

/-- The mass that leaves the stretch at its top is at most the mass above the stretch.

Proof sketch.  If `b = a` the inflow is `0 ≤ A`.  Otherwise it is
`firstScale a t (b - 1) * Δ (b - 1) ≤ Δ (b - 1) ≤ A` by `firstScale_mem_Icc`, `0 < Δ (b - 1)`
and `htop (b - 1)`. -/
theorem inflow_le (hab : a ≤ b) (hΔ : ∀ l, a ≤ l → l < b → 0 < Δ l) (hA : 0 ≤ A)
    (htop : ∀ l, a ≤ l → l + 1 = b → Δ l ≤ A) (ht : t ∈ Icc (0 : ℝ) 1) :
    inflow Δ a t b ≤ A := by
  sorry

/-- The total mass: the atoms of the stretch and its contributions to the atom at zero carry
the probabilities of the stretch plus the mass that leaves at the top.

Proof sketch.  `zeroMass h = p h - firstScale a t h * ((Δ h + p h) * π_h - Δ h * π_{h+1})`
(unfold `zeroMass`, `stretchRest`; `ring`).  Sum, and apply `sum_flow` with `g = π`
(`stretchWeight_self` for `π_b = 1`); the sums of `atomMass` cancel. -/
theorem sum_zeroMass_add_sum_atomMass (k : ℝ) (p Δ : ℕ → ℝ) (t : ℝ) (hab : a ≤ b) :
    ∑ h ∈ Finset.Ico a b, zeroMass k p Δ a b t h + ∑ h ∈ Finset.Ico a b, atomMass k p Δ a b t h =
      ∑ h ∈ Finset.Ico a b, p h + inflow Δ a t b := by
  sorry

/-- The mean of `x ^ k` over the atoms of the stretch is the mass that leaves at the top.

Proof sketch.  `atomMass h * x_h ^ k = (firstScale a t h * (Δ h + p h) - inflow Δ a t h) * ϑ_h`
by `stretchWeight_mul_atom_rpow`.  `sum_flow` with `g = stretchMass p Δ b`: its left side is
zero term by term (`stretchMass_flow`), and `ϑ_b = 1` (`stretchMass_self`). -/
theorem sum_atomMass_mul_rpow (hk : k ∈ Ioo (0 : ℝ) 1) (hab : a ≤ b)
    (hp : ∀ l, a ≤ l → l < b → 0 < p l) (hΔ : ∀ l, a ≤ l → l < b → 0 < Δ l) (t : ℝ) :
    ∑ h ∈ Finset.Ico a b, atomMass k p Δ a b t h * stretchAtom k p Δ b h ^ k =
      inflow Δ a t b := by
  sorry

/-- The sum of the block bounds, telescoped.

Proof sketch.  `Finset.sum_le_sum` with `scaled_block_bound` (scale `firstScale a t h`,
`firstScale_mem_Icc`); the right side is
`∑ firstScale * ((Δ + p) * g h - Δ * g (h + 1)) + ∑ zeroMass * |τ|` with
`g h = π_h * Φ(x_h, τ)` (`Finset.sum_add_distrib`, `Finset.sum_mul`).  `sum_flow` for this `g`,
with `g b = |1 - τ|` (`stretchWeight_self`, `stretchAtom_self`, `potential_one_left`). -/
theorem sum_scaled_le (hk : k ∈ Ioo (0 : ℝ) 1) (hab : a ≤ b)
    (hp : ∀ l, a ≤ l → l < b → 0 < p l) (hΔ : ∀ l, a ≤ l → l < b → 0 < Δ l)
    (ht : t ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    ∑ h ∈ Finset.Ico a b, p h * |firstScale a t h * stretchValue k p Δ b h - τ| ≤
      ∑ h ∈ Finset.Ico a b,
          atomMass k p Δ a b t h * Extremal.potential (stretchAtom k p Δ b h) k τ -
        inflow Δ a t b * |1 - τ| + (∑ h ∈ Finset.Ico a b, zeroMass k p Δ a b t h) * |τ| := by
  sorry

/-- The mixing measure of a stretch (the lemma "power-law mixtures dominate threshold laws",
with a finitely supported mixing measure).

Proof sketch.  `exists_measure_of_atoms` with `s = Finset.Ico a b`, masses `atomMass`, atoms
`stretchAtom k p Δ b`, `c₀ = z + ∑ zeroMass` and `c₁ = A - inflow Δ a t b`.  Hypotheses:
`zeroMass_nonneg`, `inflow_le`, `atomMass_nonneg`, total mass from
`sum_zeroMass_add_sum_atomMass` and `hsum`, atoms in `[0, 1]` by `stretchAtom_pos` and
`stretchAtom_le_one`.  The mean: the integral formula for `f x = x ^ k`, with
`Real.zero_rpow hk.1.ne'`, `Real.one_rpow` and `sum_atomMass_mul_rpow`.  The inequality: the
integral formula for `f x = Extremal.potential x k τ`, with `potential_zero_left`,
`potential_one_left` and `sum_scaled_le`; `linarith`. -/
theorem exists_measure_of_stretch (hk : k ∈ Ioo (0 : ℝ) 1) (hab : a ≤ b)
    (hp : ∀ l, a ≤ l → l < b → 0 < p l) (hΔ : ∀ l, a ≤ l → l < b → 0 < Δ l) (hz : 0 ≤ z)
    (hA : 0 ≤ A) (hsum : z + ∑ h ∈ Finset.Ico a b, p h + A = 1)
    (hstep : ∀ l, a ≤ l → l + 1 < b → Δ l ≤ Δ (l + 1) + p (l + 1))
    (htop : ∀ l, a ≤ l → l + 1 = b → Δ l ≤ A) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ∫ x, x ^ k ∂ρ = A ∧
      ∀ τ : ℝ, z * |τ| +
          ∑ h ∈ Finset.Ico a b, p h * |firstScale a t h * stretchValue k p Δ b h - τ| +
          A * |1 - τ| ≤ ∫ x, Extremal.potential x k τ ∂ρ := by
  sorry

/-! ### Sanity checks -/

/-- The inflow of the second block is the scaled gap of the first. -/
example (Δ : ℕ → ℝ) (t : ℝ) : inflow Δ 0 t 1 = t * Δ 0 := by
  simp [inflow, firstScale]

/-- For the empty stretch (`a = b`, a threshold whose image is the indicator) the statement
gives a measure with `∫ x ^ k ∂ρ = A` that dominates the two-point law `z δ_0 + A δ_1`. -/
example (hk : k ∈ Ioo (0 : ℝ) 1) (hz : 0 ≤ z) (hA : 0 ≤ A) (hsum : z + A = 1) :
    ∃ ρ : Measure ℝ, IsProbabilityMeasure ρ ∧ ρ (Icc (0 : ℝ) 1)ᶜ = 0 ∧ ∫ x, x ^ k ∂ρ = A ∧
      ∀ τ : ℝ, z * |τ| + A * |1 - τ| ≤ ∫ x, Extremal.potential x k τ ∂ρ := by
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_measure_of_stretch (k := k) (z := z) (A := A) (t := 1)
    (p := fun _ => 1) (Δ := fun _ => 1) (a := 0) (b := 0) hk le_rfl (fun l _ h => by omega)
    (fun l _ h => by omega) hz hA (by simpa using hsum) (fun l _ h => by omega)
    (fun l _ h => by omega) ⟨zero_le_one, le_rfl⟩
  exact ⟨ρ, h1, h2, h3, fun τ => by simpa using h4 τ⟩

end FinPartnership

end Auctions
