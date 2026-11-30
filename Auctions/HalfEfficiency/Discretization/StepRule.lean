/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discretization.Cells
import Auctions.HalfEfficiency.Duality.InterimMonotone

/-!
# The step rule of a discrete trade rule

`stepRule S n x` trades with probability `x i j` when the seller's cost lies in cell `i` and
the buyer's value in cell `j` of the grid (values of `x` outside `[0, 1]` are clipped, so that
the definition needs no hypothesis).  It is measurable, and if `x` is nondecreasing in the
buyer's index and nonincreasing in the seller's index then the step rule is pointwise
monotone in the same way, hence interim monotone for every buyer distribution.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

variable (S : ValueDistribution) (n : ℕ)

/-- The trade rule that is constant on the cells of the grid, with value `x i j` on the product
of the seller's cell `i` and the buyer's cell `j`. -/
noncomputable def stepRule (x : ℕ → ℕ → ℝ) (θ : Fin 2 → ℝ) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (x (sellerIdx S n (θ 0)) (buyerIdx S n (θ 1)))

variable {x : ℕ → ℕ → ℝ}

theorem coe_stepRule (hx : ∀ s b, x s b ∈ Icc (0 : ℝ) 1) (θ : Fin 2 → ℝ) :
    (stepRule S n x θ : ℝ) = x (sellerIdx S n (θ 0)) (buyerIdx S n (θ 1)) := by
  rw [stepRule, Set.projIcc_of_mem _ (hx _ _)]

/-- The step rule of the zero rule never trades. -/
example (θ : Fin 2 → ℝ) : stepRule S n (fun _ _ => 0) θ = 0 :=
  Subtype.ext (coe_stepRule S n (fun _ _ => ⟨le_rfl, zero_le_one⟩) θ)

/-- The step rule is measurable.

Proof sketch. `stepRule S n x = G ∘ fun θ => (sellerIdx S n (θ 0), buyerIdx S n (θ 1))` with
`G : ℕ × ℕ → unitInterval`, `G k = Set.projIcc 0 1 zero_le_one (x k.1 k.2)`.  `G` is measurable
because `ℕ × ℕ` is countable with measurable singletons (`measurable_of_countable` /
`Measurable.of_discrete`), and the inner map is measurable by `Measurable.prodMk`,
`measurable_sellerIdx`, `measurable_buyerIdx` and `measurable_pi_apply`. -/
theorem measurable_stepRule (x : ℕ → ℕ → ℝ) : Measurable (stepRule S n x) := by
  have hG : Measurable fun k : ℕ × ℕ => Set.projIcc (0 : ℝ) 1 zero_le_one (x k.1 k.2) :=
    measurable_of_countable _
  exact hG.comp (((measurable_sellerIdx S n).comp (measurable_pi_apply 0)).prodMk
    ((measurable_buyerIdx S n).comp (measurable_pi_apply 1)))

/-- The step rule is nonincreasing in the seller's cost.

Proof sketch. Unfold `stepRule` (`Matrix.cons_val_zero`, `Matrix.cons_val_one`);
`Set.monotone_projIcc` applied to `hs _ (monotone_sellerIdx S n hss')`. -/
theorem stepRule_anti_left (hs : ∀ b, Antitone fun s => x s b) {s s' : ℝ} (hss' : s ≤ s')
    (v : ℝ) : stepRule S n x ![s', v] ≤ stepRule S n x ![s, v] := by
  simp only [stepRule, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Set.monotone_projIcc zero_le_one (hs _ (monotone_sellerIdx S n hss'))

/-- The step rule is nondecreasing in the buyer's value.

Proof sketch. As `stepRule_anti_left`, with `hb _ (monotone_buyerIdx S n hvv')`. -/
theorem stepRule_mono_right (hb : ∀ s, Monotone (x s)) (s : ℝ) {v v' : ℝ} (hvv' : v ≤ v') :
    stepRule S n x ![s, v] ≤ stepRule S n x ![s, v'] := by
  simp only [stepRule, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Set.monotone_projIcc zero_le_one (hb _ (monotone_buyerIdx S n hvv'))

/-- The step rule of a discrete rule that is nondecreasing in the buyer's index and
nonincreasing in the seller's index is interim monotone, for every buyer distribution. -/
theorem isInterimMonotone_stepRule (B : ValueDistribution) (hb : ∀ s, Monotone (x s))
    (hs : ∀ b, Antitone fun s => x s b) : IsInterimMonotone S B (stepRule S n x) :=
  isInterimMonotone_of_pointwise S B (measurable_stepRule S n x)
    (fun _ _ v h => stepRule_anti_left S n hs h v) fun s _ _ h => stepRule_mono_right S n hb s h

end BilateralTrade

end Auctions
