/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Finite.Rent
import Auctions.Partnership.Finite.Rules
import Auctions.Partnership.Finite.RulesTopology

/-!
# One rule against all anchor weights: the minimax step

Fix a finite instance `I` and a budget multiplier `κ ≥ 0`.  The Lagrangian
`I.lagrangian κ M₀ M₁ y` is affine and continuous in the rule `y`, and, for a rule with
nondecreasing interim net shares, convex and continuous in the pair of anchor weights
`(M₀, M₁)`.  Both variables range over nonempty compact convex sets, so Sion's minimax theorem
(`Sion.exists_isSaddlePointOn`) gives a saddle point
(`Instance.exists_isSaddlePointOn_lagrangian`).  Consequently, if for every pair of anchor
weights some rule has Lagrangian value at least `c`, then a single rule has Lagrangian value at
least `c` at all anchor weights (`Instance.exists_forall_le_lagrangian`).
-/

open Set

namespace Auctions

namespace FinPartnership

namespace Instance

variable {n m : ℕ} (I : Instance n m)

/-- The Lagrangian is concave (in fact affine) in the rule on `I.monotoneRules`. -/
theorem concaveOn_lagrangian_rule (κ : ℝ) (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ) :
    ConcaveOn ℝ I.monotoneRules fun y => I.lagrangian κ M₀ M₁ y :=
  ⟨I.convex_monotoneRules, fun y _ y' _ _ _ _ _ hst =>
    le_of_eq (I.lagrangian_combo κ M₀ M₁ y y' hst).symm⟩

/-- For a nonnegative multiplier and a rule with nondecreasing interim net shares, the
Lagrangian is convex in the pair of anchor weights.

Proof sketch. `refine ⟨(convex_anchors n).prod (convex_anchors m),
fun x hx x' hx' s t hs ht hst => ?_⟩`.  Let `h₀` be the concavity inequality of
`concaveOn_sideRent I.strictMono_a hy.2.1` (with `w = I.p`) at `x.1`, `x'.1`, and `h₁` that of
`concaveOn_sideRent I.strictMono_b hy.2.2` (with `w = I.q`) at `x.2`, `x'.2`
(`(…).2 hx.1 hx'.1 hs ht hst`).  Unfold `lagrangian`, `rent₀`, `rent₁`, simplify with
`Prod.fst_add`, `Prod.snd_add`, `Prod.smul_fst`, `Prod.smul_snd`, `smul_eq_mul` (also in `h₀`,
`h₁`), and conclude with `nlinarith [mul_le_mul_of_nonneg_left h₀ hκ,
mul_le_mul_of_nonneg_left h₁ hκ]`, using `s + t = 1` for the terms without rents. -/
theorem convexOn_lagrangian_anchors {κ : ℝ} (hκ : 0 ≤ κ) {y : Fin n → Fin m → ℝ}
    (hy : y ∈ I.monotoneRules) :
    ConvexOn ℝ (anchors n ×ˢ anchors m)
      fun x : (Fin n → ℝ) × (Fin m → ℝ) => I.lagrangian κ x.1 x.2 y := by
  refine ⟨(convex_anchors n).prod (convex_anchors m), fun x hx x' hx' s t hs ht hst => ?_⟩
  have h₀ := (concaveOn_sideRent (w := I.p) I.strictMono_a hy.2.1).2 hx.1 hx'.1 hs ht hst
  have h₁ := (concaveOn_sideRent (w := I.q) I.strictMono_b hy.2.2).2 hx.2 hx'.2 hs ht hst
  simp only [smul_eq_mul] at h₀ h₁ ⊢
  simp only [lagrangian, rent₀, rent₁, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd]
  have e : t = 1 - s := by linarith
  subst e
  nlinarith [mul_le_mul_of_nonneg_left h₀ hκ, mul_le_mul_of_nonneg_left h₁ hκ]

/-- The Lagrangian is continuous in the pair of anchor weights. -/
theorem continuous_lagrangian_anchors (κ : ℝ) (y : Fin n → Fin m → ℝ) :
    Continuous fun x : (Fin n → ℝ) × (Fin m → ℝ) => I.lagrangian κ x.1 x.2 y := by
  have h₀ : Continuous fun x : (Fin n → ℝ) × (Fin m → ℝ) => I.rent₀ y x.1 :=
    (continuous_sideRent_anchor I.a I.p (I.slope₀ y)).comp continuous_fst
  have h₁ : Continuous fun x : (Fin n → ℝ) × (Fin m → ℝ) => I.rent₁ y x.2 :=
    (continuous_sideRent_anchor I.b I.q (I.slope₁ y)).comp continuous_snd
  unfold lagrangian
  exact continuous_const.add (continuous_const.mul ((continuous_const.sub h₀).sub h₁))

/-- **The minimax step.**  For a nonnegative multiplier the Lagrangian has a saddle point on
the product of the anchor weights and the rules with nondecreasing interim net shares: anchor
weights `x` and a rule `y` with `I.lagrangian κ x.1 x.2 y' ≤ I.lagrangian κ x'.1 x'.2 y` for all
anchor weights `x'` and all such rules `y'`. -/
theorem exists_isSaddlePointOn_lagrangian {κ : ℝ} (hκ : 0 ≤ κ) :
    ∃ x ∈ anchors n ×ˢ anchors m, ∃ y ∈ I.monotoneRules,
      IsSaddlePointOn (anchors n ×ˢ anchors m) I.monotoneRules
        (fun (x : (Fin n → ℝ) × (Fin m → ℝ)) (y : Fin n → Fin m → ℝ) =>
          I.lagrangian κ x.1 x.2 y) x y :=
  Sion.exists_isSaddlePointOn
    ((anchors_nonempty I.pos_left).prod (anchors_nonempty I.pos_right))
    ((convex_anchors n).prod (convex_anchors m))
    ((isCompact_anchors n).prod (isCompact_anchors m))
    (fun y _ => (I.continuous_lagrangian_anchors κ y).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun _ hy => (I.convexOn_lagrangian_anchors hκ hy).quasiconvexOn)
    I.convex_monotoneRules ⟨_, I.half_mem_monotoneRules⟩ I.isCompact_monotoneRules
    (fun x _ =>
      (I.continuous_lagrangian_rule κ x.1 x.2).upperSemicontinuous.upperSemicontinuousOn _)
    (fun x _ => (I.concaveOn_lagrangian_rule κ x.1 x.2).quasiconcaveOn)

/-- **One rule against all anchor weights.**  Fix a multiplier `κ ≥ 0`.  If for every pair of
anchor weights some rule with nondecreasing interim net shares has Lagrangian value at least
`c`, then one such rule has Lagrangian value at least `c` at every pair of anchor weights. -/
theorem exists_forall_le_lagrangian {κ c : ℝ} (hκ : 0 ≤ κ)
    (h : ∀ M₀ ∈ anchors n, ∀ M₁ ∈ anchors m, ∃ y ∈ I.monotoneRules, c ≤ I.lagrangian κ M₀ M₁ y) :
    ∃ y ∈ I.monotoneRules, ∀ M₀ ∈ anchors n, ∀ M₁ ∈ anchors m, c ≤ I.lagrangian κ M₀ M₁ y := by
  obtain ⟨x, hx, y, hy, hs⟩ := I.exists_isSaddlePointOn_lagrangian hκ
  obtain ⟨y', hy', hc⟩ := h x.1 hx.1 x.2 hx.2
  exact ⟨y, hy, fun M₀ h₀ M₁ h₁ => hc.trans (hs (M₀, M₁) ⟨h₀, h₁⟩ y' hy')⟩

end Instance

end FinPartnership

end Auctions
