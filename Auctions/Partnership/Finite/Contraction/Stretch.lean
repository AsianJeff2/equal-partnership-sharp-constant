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

`exists_measure_of_stretch`: there is a probability measure `ρ` on `[0, 1]` such that
`∫ x ^ k ∂ρ = A` and, for every `τ`,

    z |τ| + ∑ h ∈ [a, b), p h * |firstScale a t h * v_h - τ| + A |1 - τ| ≤ ∫ E|V_x - τ| ∂ρ(x).

The proof uses the measure of `exists_measure_of_atoms` with an atom of mass `atomMass` at each
atom `x_h` of the stretch, an atom of mass `A - inflow Δ a t b` at `1` and an atom of mass
`z + ∑ zeroMass` at `0`: its masses add up to one (`stretch_mass_sum`), its mean of `x ^ k` is
`A` (`stretch_mean`) and its mixture of potentials dominates the left side
(`stretch_potential_le`).  The last step adds the block bounds `scaled_block_bound` and
telescopes (`sum_flow`): the mass that leaves the block `h` upwards,
`firstScale a t h * Δ h * π_{h+1}`, is the `inflow` of the block `h + 1`.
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

/-- Along the stretch only the first type is scaled: the product of the scales over `[h, b)`
is the scale at `h`. -/
theorem prod_Ico_firstScale (t : ℝ) (hah : a ≤ h) (hhb : h < b) :
    ∏ l ∈ Finset.Ico h b, firstScale a t l = firstScale a t h := by
  rw [Finset.prod_eq_single h]
  · intro l hl hne
    have h1 := (Finset.mem_Ico.1 hl).1
    have h2 : l ≠ a := by omega
    simp [firstScale, h2]
  · intro hh
    exact absurd (Finset.mem_Ico.2 ⟨le_rfl, hhb⟩) hh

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
  have key : ∀ h ∈ Finset.Ico a b,
      firstScale a t h * ((Δ h + p h) * g h - Δ h * g (h + 1)) =
        (firstScale a t h * (Δ h + p h) - inflow Δ a t h) * g h -
          (inflow Δ a t (h + 1) * g (h + 1) - inflow Δ a t h * g h) := by
    intro h hh
    rw [inflow_succ Δ t (Finset.mem_Ico.1 hh).1]
    ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib,
    Finset.sum_Ico_sub (fun h => inflow Δ a t h * g h) hab, inflow_self]
  ring

/-- The masses of the atoms of the stretch are nonnegative.

Proof sketch.  `stretchWeight_pos` and `mul_nonneg`; the first factor in three cases.  `h = a`:
it is `t * (Δ a + p a) ≥ 0`.  `h = a + 1`: it is `Δ h + p h - t * Δ a ≥ Δ h + p h - Δ a ≥ 0`
by `hstep a` and `t ≤ 1`, `0 < Δ a`.  `a + 1 < h`: it is `Δ h + p h - Δ (h - 1) ≥ 0` by
`hstep (h - 1)`.  (Unfold `firstScale` and `inflow`; `omega` decides the conditions and
`simp only` with `ite_true`, `ite_false` removes them.) -/
theorem atomMass_nonneg (hk : k ∈ Ioo (0 : ℝ) 1) (hah : a ≤ h) (hhb : h < b)
    (hp : ∀ l, a ≤ l → l < b → 0 < p l) (hΔ : ∀ l, a ≤ l → l < b → 0 < Δ l)
    (hstep : ∀ l, a ≤ l → l + 1 < b → Δ l ≤ Δ (l + 1) + p (l + 1)) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ atomMass k p Δ a b t h := by
  have hp' : ∀ l, h ≤ l → l < b → 0 < p l := fun l hl hlb => hp l (hah.trans hl) hlb
  have hΔ' : ∀ l, h ≤ l → l < b → 0 < Δ l := fun l hl hlb => hΔ l (hah.trans hl) hlb
  refine mul_nonneg ?_ (stretchWeight_pos hk.1 hp' hΔ').le
  obtain ⟨ht0, ht1⟩ := ht
  unfold inflow firstScale
  rcases hah.eq_or_lt with hEq | hlt
  · rw [hEq]
    simp only [le_refl, ↓reduceIte, sub_zero]
    exact mul_nonneg ht0 (add_pos (hΔ h hah hhb) (hp h hah hhb)).le
  · have hna : h ≠ a := by omega
    have hnle : ¬ h ≤ a := by omega
    simp only [hna, hnle, ↓reduceIte, one_mul]
    have hs := hstep (h - 1) (by omega) (by omega)
    have he : h - 1 + 1 = h := by omega
    rw [he] at hs
    have hΔ1 := hΔ (h - 1) (by omega) (by omega)
    split_ifs with h1
    · nlinarith
    · linarith

/-- The contributions to the atom at zero are nonnegative.

Proof sketch.  `firstScale_mem_Icc`, `stretchRest_nonneg` and `0 < p h`. -/
theorem zeroMass_nonneg (hk : k ∈ Ioo (0 : ℝ) 1) (hah : a ≤ h) (hhb : h < b)
    (hp : ∀ l, a ≤ l → l < b → 0 < p l) (hΔ : ∀ l, a ≤ l → l < b → 0 < Δ l)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ zeroMass k p Δ a b t h := by
  have hp' : ∀ l, h ≤ l → l < b → 0 < p l := fun l hl hlb => hp l (hah.trans hl) hlb
  have hΔ' : ∀ l, h ≤ l → l < b → 0 < Δ l := fun l hl hlb => hΔ l (hah.trans hl) hlb
  obtain ⟨h0, h1⟩ := firstScale_mem_Icc a h ht
  have hr := stretchRest_nonneg hk hhb hp' hΔ'
  have hph := hp h hah hhb
  unfold zeroMass
  exact add_nonneg (mul_nonneg h0 hr) (mul_nonneg (by linarith) hph.le)

/-- The mass that leaves the stretch at its top is at most the mass above the stretch.

Proof sketch.  If `b = a` the inflow is `0 ≤ A`.  Otherwise it is
`firstScale a t (b - 1) * Δ (b - 1) ≤ Δ (b - 1) ≤ A` by `firstScale_mem_Icc`, `0 < Δ (b - 1)`
and `htop (b - 1)`. -/
theorem inflow_le (hab : a ≤ b) (hΔ : ∀ l, a ≤ l → l < b → 0 < Δ l) (hA : 0 ≤ A)
    (htop : ∀ l, a ≤ l → l + 1 = b → Δ l ≤ A) (ht : t ∈ Icc (0 : ℝ) 1) :
    inflow Δ a t b ≤ A := by
  unfold inflow
  split_ifs with h1
  · exact hA
  · obtain ⟨h0, h1'⟩ := firstScale_mem_Icc a (b - 1) ht
    have hd := hΔ (b - 1) (by omega) (by omega)
    have hd' := htop (b - 1) (by omega) (by omega)
    nlinarith

/-- The total mass: the atoms of the stretch and its contributions to the atom at zero carry
the probabilities of the stretch plus the mass that leaves at the top.

Proof sketch.  `zeroMass h = p h - firstScale a t h * ((Δ h + p h) * π_h - Δ h * π_{h+1})`
(unfold `zeroMass`, `stretchRest`; `ring`).  Sum, and apply `sum_flow` with `g = π`
(`stretchWeight_self` for `π_b = 1`); the sums of `atomMass` cancel. -/
theorem sum_zeroMass_add_sum_atomMass (k : ℝ) (p Δ : ℕ → ℝ) (t : ℝ) (hab : a ≤ b) :
    ∑ h ∈ Finset.Ico a b, zeroMass k p Δ a b t h + ∑ h ∈ Finset.Ico a b, atomMass k p Δ a b t h =
      ∑ h ∈ Finset.Ico a b, p h + inflow Δ a t b := by
  have hz : ∀ h ∈ Finset.Ico a b, zeroMass k p Δ a b t h =
      p h - firstScale a t h * ((Δ h + p h) * stretchWeight k p Δ b h -
        Δ h * stretchWeight k p Δ b (h + 1)) := by
    intro h _
    unfold zeroMass stretchRest
    ring
  rw [Finset.sum_congr rfl hz, Finset.sum_sub_distrib, sum_flow p Δ t _ hab,
    stretchWeight_self]
  unfold atomMass
  ring

/-- The mean of `x ^ k` over the atoms of the stretch is the mass that leaves at the top.

Proof sketch.  `atomMass h * x_h ^ k = (firstScale a t h * (Δ h + p h) - inflow Δ a t h) * ϑ_h`
by `stretchWeight_mul_atom_rpow`.  `sum_flow` with `g = stretchMass p Δ b`: its left side is
zero term by term (`stretchMass_flow`), and `ϑ_b = 1` (`stretchMass_self`). -/
theorem sum_atomMass_mul_rpow (hk : k ∈ Ioo (0 : ℝ) 1) (hab : a ≤ b)
    (hp : ∀ l, a ≤ l → l < b → 0 < p l) (hΔ : ∀ l, a ≤ l → l < b → 0 < Δ l) (t : ℝ) :
    ∑ h ∈ Finset.Ico a b, atomMass k p Δ a b t h * stretchAtom k p Δ b h ^ k =
      inflow Δ a t b := by
  have h1 : ∀ h ∈ Finset.Ico a b, atomMass k p Δ a b t h * stretchAtom k p Δ b h ^ k =
      (firstScale a t h * (Δ h + p h) - inflow Δ a t h) * stretchMass p Δ b h := by
    intro h hh
    obtain ⟨hah, _⟩ := Finset.mem_Ico.1 hh
    rw [atomMass, mul_assoc, stretchWeight_mul_atom_rpow hk
      (fun l hl hlb => hp l (hah.trans hl) hlb) (fun l hl hlb => hΔ l (hah.trans hl) hlb)]
  have h2 := sum_flow p Δ t (stretchMass p Δ b) hab
  have h3 : ∑ h ∈ Finset.Ico a b, firstScale a t h *
      ((Δ h + p h) * stretchMass p Δ b h - Δ h * stretchMass p Δ b (h + 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro h hh
    obtain ⟨hah, hhb⟩ := Finset.mem_Ico.1 hh
    rw [stretchMass_flow hhb (hp h hah hhb) (hΔ h hah hhb), sub_self, mul_zero]
  rw [Finset.sum_congr rfl h1]
  rw [stretchMass_self] at h2
  linarith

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
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun h =>
      stretchWeight k p Δ b h * Extremal.potential (stretchAtom k p Δ b h) k τ := ⟨_, rfl⟩
  have hb : g b = |1 - τ| := by simp [hg, potential_one_left]
  have h1 : ∀ h ∈ Finset.Ico a b, p h * |firstScale a t h * stretchValue k p Δ b h - τ| ≤
      firstScale a t h * ((Δ h + p h) * g h - Δ h * g (h + 1)) +
        zeroMass k p Δ a b t h * |τ| := by
    intro h hh
    obtain ⟨hah, hhb⟩ := Finset.mem_Ico.1 hh
    have := scaled_block_bound hk hhb (fun l hl hlb => hp l (hah.trans hl) hlb)
      (fun l hl hlb => hΔ l (hah.trans hl) hlb) (firstScale_mem_Icc a h ht) τ
    simp only [hg, zeroMass]
    linarith
  have h2 : ∑ h ∈ Finset.Ico a b, (firstScale a t h * (Δ h + p h) - inflow Δ a t h) * g h =
      ∑ h ∈ Finset.Ico a b,
        atomMass k p Δ a b t h * Extremal.potential (stretchAtom k p Δ b h) k τ := by
    apply Finset.sum_congr rfl
    intro h _
    simp only [hg, atomMass]
    ring
  calc _ ≤ ∑ h ∈ Finset.Ico a b, (firstScale a t h * ((Δ h + p h) * g h - Δ h * g (h + 1)) +
        zeroMass k p Δ a b t h * |τ|) := Finset.sum_le_sum h1
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_flow p Δ t g hab, hb, ← Finset.sum_mul, h2]

/-- The masses of the mixing measure add up to one: `z + ∑ zeroMass` at `0`,
`A - inflow Δ a t b` at `1` and `atomMass` at the atoms of the stretch. -/
theorem stretch_mass_sum (k : ℝ) (p Δ : ℕ → ℝ) (t : ℝ) (hab : a ≤ b)
    (hsum : z + ∑ h ∈ Finset.Ico a b, p h + A = 1) :
    (z + ∑ h ∈ Finset.Ico a b, zeroMass k p Δ a b t h) + (A - inflow Δ a t b) +
      ∑ h ∈ Finset.Ico a b, atomMass k p Δ a b t h = 1 := by
  have h := sum_zeroMass_add_sum_atomMass k p Δ t hab
  linarith

/-- The mean of `x ^ k` for the masses of the mixing measure is `A`. -/
theorem stretch_mean (hk : k ∈ Ioo (0 : ℝ) 1) (hab : a ≤ b)
    (hp : ∀ l, a ≤ l → l < b → 0 < p l) (hΔ : ∀ l, a ≤ l → l < b → 0 < Δ l) (t z A : ℝ) :
    (z + ∑ h ∈ Finset.Ico a b, zeroMass k p Δ a b t h) * (0 : ℝ) ^ k +
        (A - inflow Δ a t b) * (1 : ℝ) ^ k +
        ∑ h ∈ Finset.Ico a b, atomMass k p Δ a b t h * stretchAtom k p Δ b h ^ k = A := by
  rw [Real.zero_rpow hk.1.ne', Real.one_rpow, sum_atomMass_mul_rpow hk hab hp hΔ t]
  ring

/-- The mixture of the potentials for the masses of the mixing measure dominates the potential
of the scaled stretch with the mass `z` at `0` and the mass `A` at `1`. -/
theorem stretch_potential_le (hk : k ∈ Ioo (0 : ℝ) 1) (hab : a ≤ b)
    (hp : ∀ l, a ≤ l → l < b → 0 < p l) (hΔ : ∀ l, a ≤ l → l < b → 0 < Δ l)
    (ht : t ∈ Icc (0 : ℝ) 1) (z A τ : ℝ) :
    z * |τ| + ∑ h ∈ Finset.Ico a b, p h * |firstScale a t h * stretchValue k p Δ b h - τ| +
        A * |1 - τ| ≤
      (z + ∑ h ∈ Finset.Ico a b, zeroMass k p Δ a b t h) * Extremal.potential 0 k τ +
        (A - inflow Δ a t b) * Extremal.potential 1 k τ +
        ∑ h ∈ Finset.Ico a b,
          atomMass k p Δ a b t h * Extremal.potential (stretchAtom k p Δ b h) k τ := by
  rw [potential_zero_left, potential_one_left]
  have h := sum_scaled_le hk hab hp hΔ ht τ
  linarith

/-- The mixing measure of a stretch (the lemma "power-law mixtures dominate threshold laws"):
a probability measure `ρ` on `[0, 1]` with `∫ x ^ k ∂ρ = A` whose mixture of potentials
dominates, at every `τ`, the potential of the scaled stretch with the mass `z` at `0` and the
mass `A` at `1`. -/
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
  have hc₀ : 0 ≤ z + ∑ h ∈ Finset.Ico a b, zeroMass k p Δ a b t h :=
    add_nonneg hz (Finset.sum_nonneg fun h hh =>
      zeroMass_nonneg hk (Finset.mem_Ico.1 hh).1 (Finset.mem_Ico.1 hh).2 hp hΔ ht)
  have hc₁ : 0 ≤ A - inflow Δ a t b := sub_nonneg.2 (inflow_le hab hΔ hA htop ht)
  have hc : ∀ h ∈ Finset.Ico a b, 0 ≤ atomMass k p Δ a b t h := fun h hh =>
    atomMass_nonneg hk (Finset.mem_Ico.1 hh).1 (Finset.mem_Ico.1 hh).2 hp hΔ hstep ht
  have hx : ∀ h ∈ Finset.Ico a b, stretchAtom k p Δ b h ∈ Icc (0 : ℝ) 1 := fun h hh => by
    have hah := (Finset.mem_Ico.1 hh).1
    have hp' : ∀ l, h ≤ l → l < b → 0 < p l := fun l hl => hp l (hah.trans hl)
    have hΔ' : ∀ l, h ≤ l → l < b → 0 < Δ l := fun l hl => hΔ l (hah.trans hl)
    exact ⟨(stretchAtom_pos hk.1 hp' hΔ').le, stretchAtom_le_one hk hp' hΔ'⟩
  obtain ⟨ρ, h1, h2, h3⟩ := exists_measure_of_atoms (Finset.Ico a b) (atomMass k p Δ a b t)
    (stretchAtom k p Δ b) hc₀ hc₁ hc (stretch_mass_sum k p Δ t hab hsum) hx
  refine ⟨ρ, h1, h2, ?_, fun τ => ?_⟩
  · rw [h3 fun x => x ^ k]
    exact stretch_mean hk hab hp hΔ t z A
  · rw [h3 fun x => Extremal.potential x k τ]
    exact stretch_potential_le hk hab hp hΔ ht z A τ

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
