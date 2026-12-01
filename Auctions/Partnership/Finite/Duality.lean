/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Analysis.PlanarSeparation
import Auctions.Partnership.Finite.Saddle

/-!
# From Lagrangian values to the second best in a finite instance

For a finite instance `I`, the set `I.attainable` consists of the pairs `(g, s)` such that some
rule `y` with nondecreasing interim net shares has gains at least `g` and budget surplus
`I.gains y - I.rent₀ y M₀ - I.rent₁ y M₁` at least `s` at every pair of anchor weights.  It is
convex (gains and rents at fixed anchor weights are affine in the rule), closed (the rules form
a compact set), a lower set, and contains `(0, 0)`.  A point `(c, 0)` of it has
`c ≤ I.secondBest`, by `Instance.exists_isFeasible_iff`.

If `I.secondBest < c`, strict separation of `(c, 0)` from this set gives a budget multiplier
`κ ≥ 0` with `g + κ * s < c` on the whole set (`Instance.exists_multiplier_lt`).  With the
minimax step `Instance.exists_forall_le_lagrangian`, which for a fixed multiplier turns rules
that are good against each pair of anchor weights into one rule that is good against all of
them, this proves `Instance.le_secondBest_of_forall_lagrangian`: if for every multiplier
`κ ≥ 0` and all anchor weights some rule with nondecreasing interim net shares has Lagrangian
value at least `c`, then `c ≤ I.secondBest`.  Strong duality of linear programming is not used.
-/

open Set

namespace Auctions

namespace FinPartnership

/-- On at least one type, the rent has a maximizer among the anchor weights.

Proof sketch. `(isCompact_anchors N).exists_isMaxOn (anchors_nonempty hN)
(continuous_sideRent_anchor v w X).continuousOn` gives `M ∈ anchors N` with
`IsMaxOn (fun M => sideRent v w M X) (anchors N) M`; unfold with `isMaxOn_iff`. -/
theorem exists_isMaxOn_sideRent {N : ℕ} (hN : 0 < N) (v w X : Fin N → ℝ) :
    ∃ M ∈ anchors N, ∀ M' ∈ anchors N, sideRent v w M' X ≤ sideRent v w M X := by
  obtain ⟨M, hM, hmax⟩ := (isCompact_anchors N).exists_isMaxOn (anchors_nonempty hN)
    (continuous_sideRent_anchor v w X).continuousOn
  exact ⟨M, hM, fun M' hM' => isMaxOn_iff.1 hmax M' hM'⟩

namespace Instance

variable {n m : ℕ} (I : Instance n m)

/-- The pairs `(g, s)` that lie below the gains and below the budget surplus at all anchor
weights of some rule with nondecreasing interim net shares. -/
def attainable : Set (ℝ × ℝ) :=
  {z | ∃ y ∈ I.monotoneRules, z.1 ≤ I.gains y ∧
    ∀ M₀ ∈ anchors n, ∀ M₁ ∈ anchors m, z.2 ≤ I.gains y - I.rent₀ y M₀ - I.rent₁ y M₁}

/-- The set `I.attainable` is a lower set in both coordinates. -/
theorem mem_attainable_of_le {z z' : ℝ × ℝ} (hz : z ∈ I.attainable) (h1 : z'.1 ≤ z.1)
    (h2 : z'.2 ≤ z.2) : z' ∈ I.attainable := by
  obtain ⟨y, hy, hg, hs⟩ := hz
  exact ⟨y, hy, h1.trans hg, fun M₀ h₀ M₁ h₁ => h2.trans (hs M₀ h₀ M₁ h₁)⟩

/-- The origin is attainable, by the rule that leaves the shares unchanged.

Proof sketch. `refine ⟨_, I.half_mem_monotoneRules, ?_, fun M₀ _ M₁ _ => ?_⟩`.  The gains
vanish (`I.gains_half`).  The net shares vanish (`funext I.slope₀_half`,
`funext I.slope₁_half`), and the rent of the zero vector is zero
(`simp [rent₀, sideRent, ext]` after rewriting, or `sideRent_combo` with `s = t = 0`), so the
second condition reads `0 ≤ 0 - 0 - 0`. -/
theorem zero_mem_attainable : ((0, 0) : ℝ × ℝ) ∈ I.attainable := by
  refine ⟨_, I.half_mem_monotoneRules, ?_, fun M₀ _ M₁ _ => ?_⟩
  · rw [I.gains_half]
  · have h0 : I.slope₀ (fun _ _ => (1 / 2 : ℝ)) = 0 := funext I.slope₀_half
    have h1 : I.slope₁ (fun _ _ => (1 / 2 : ℝ)) = 0 := funext I.slope₁_half
    have hz : ∀ {N : ℕ} (v w M : Fin N → ℝ), sideRent v w M 0 = 0 := by
      intro N v w M
      have := sideRent_combo v w M 0 0 0 0
      simpa using this
    simp only [rent₀, rent₁, h0, h1, hz, I.gains_half]
    norm_num

/-- The set `I.attainable` is convex.

Proof sketch. `rintro z ⟨y, hy, hg, hr⟩ z' ⟨y', hy', hg', hr'⟩ s t hs ht hst` and use the rule
`s • y + t • y'`, which is in `I.monotoneRules` by `I.convex_monotoneRules hy hy' hs ht hst`.
Rewrite its gains and rents with `I.gains_combo`, `I.rent₀_combo`, `I.rent₁_combo` (all with
`hst`) and the coordinates of `s • z + t • z'` with `Prod.fst_add`, `Prod.smul_fst`,
`Prod.snd_add`, `Prod.smul_snd`, `smul_eq_mul`; both inequalities then follow from
`mul_le_mul_of_nonneg_left` applied to `hg`, `hg'`, `hr M₀ h₀ M₁ h₁`, `hr' M₀ h₀ M₁ h₁`
(`nlinarith` or `linarith`). -/
theorem convex_attainable : Convex ℝ I.attainable := by
  rintro z ⟨y, hy, hg, hr⟩ z' ⟨y', hy', hg', hr'⟩ s t hs ht hst
  refine ⟨s • y + t • y', I.convex_monotoneRules hy hy' hs ht hst, ?_, fun M₀ h₀ M₁ h₁ => ?_⟩
  · rw [I.gains_combo y y' hst]
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hg hs, mul_le_mul_of_nonneg_left hg' ht]
  · rw [I.gains_combo y y' hst, I.rent₀_combo y y' M₀ hst, I.rent₁_combo y y' M₁ hst]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hr M₀ h₀ M₁ h₁) hs,
      mul_le_mul_of_nonneg_left (hr' M₀ h₀ M₁ h₁) ht]

/-- The set `I.attainable` is closed.

The rules form a compact set and, at fixed anchor weights, the gains and the rents are
continuous in the rule: `isClosed_setOf_exists_le`, with the pairs of anchor weights as the
index set. -/
theorem isClosed_attainable : IsClosed I.attainable := by
  have h := isClosed_setOf_exists_le I.isCompact_monotoneRules I.continuous_gains
    (g := fun (M : (Fin n → ℝ) × (Fin m → ℝ)) y => I.gains y - I.rent₀ y M.1 - I.rent₁ y M.2)
    (anchors n ×ˢ anchors m)
    (fun M _ => (I.continuous_gains.sub (I.continuous_rent₀ M.1)).sub (I.continuous_rent₁ M.2))
  have heq : I.attainable = {z : ℝ × ℝ | ∃ y ∈ I.monotoneRules, z.1 ≤ I.gains y ∧
      ∀ M ∈ anchors n ×ˢ anchors m, z.2 ≤ I.gains y - I.rent₀ y M.1 - I.rent₁ y M.2} := by
    ext z
    constructor
    · rintro ⟨y, hy, hg, hs⟩
      exact ⟨y, hy, hg, fun M hM => hs M.1 hM.1 M.2 hM.2⟩
    · rintro ⟨y, hy, hg, hs⟩
      exact ⟨y, hy, hg, fun M₀ h₀ M₁ h₁ => hs (M₀, M₁) ⟨h₀, h₁⟩⟩
  rw [heq]
  exact h

/-- An attainable pair with nonnegative second coordinate has first coordinate at most the
second best.

Proof sketch. `obtain ⟨y, hy, hg, hr⟩ := hz`.  For all anchor weights
`I.rent₀ y M₀ + I.rent₁ y M₁ ≤ I.gains y` (`linarith [hr M₀ h₀ M₁ h₁]`), so
`(I.exists_isFeasible_iff hy).2` gives feasible utilities `u₀`, `u₁`; conclude with
`hg.trans (I.gains_le_secondBest hf)`. -/
theorem fst_le_secondBest_of_mem_attainable {z : ℝ × ℝ} (hz : z ∈ I.attainable)
    (h0 : 0 ≤ z.2) : z.1 ≤ I.secondBest := by
  obtain ⟨y, hy, hg, hr⟩ := hz
  obtain ⟨u₀, u₁, hf⟩ := (I.exists_isFeasible_iff hy).2 fun M₀ h₀ M₁ h₁ => by
    linarith [hr M₀ h₀ M₁ h₁]
  exact hg.trans (I.gains_le_secondBest hf)

/-- Every rule with nondecreasing interim net shares gives a point of `I.attainable`: its gains
together with its budget surplus at anchor weights that maximize the two rents.

Proof sketch. Take `M₀` from `exists_isMaxOn_sideRent I.pos_left I.a I.p (I.slope₀ y)` and
`M₁` from `exists_isMaxOn_sideRent I.pos_right I.b I.q (I.slope₁ y)`.  The witness rule is `y`
itself: the first condition is `le_rfl`, and for other anchor weights `M₀'`, `M₁'` the second
is `linarith` from the two maximality statements (after unfolding `rent₀`, `rent₁`). -/
theorem exists_mem_attainable {y : Fin n → Fin m → ℝ} (hy : y ∈ I.monotoneRules) :
    ∃ M₀ ∈ anchors n, ∃ M₁ ∈ anchors m,
      ((I.gains y, I.gains y - I.rent₀ y M₀ - I.rent₁ y M₁) : ℝ × ℝ) ∈ I.attainable := by
  obtain ⟨M₀, h₀, hM₀⟩ := exists_isMaxOn_sideRent I.pos_left I.a I.p (I.slope₀ y)
  obtain ⟨M₁, h₁, hM₁⟩ := exists_isMaxOn_sideRent I.pos_right I.b I.q (I.slope₁ y)
  refine ⟨M₀, h₀, M₁, h₁, y, hy, le_rfl, fun M₀' h₀' M₁' h₁' => ?_⟩
  have e₀ := hM₀ M₀' h₀'
  have e₁ := hM₁ M₁' h₁'
  simp only [rent₀, rent₁] at e₀ e₁ ⊢
  linarith

/-- **A budget multiplier above the second best.**  If `I.secondBest < c`, some multiplier
`κ ≥ 0` has `z.1 + κ * z.2 < c` for every attainable pair `z`. -/
theorem exists_multiplier_lt {c : ℝ} (hc : I.secondBest < c) :
    ∃ κ : ℝ, 0 ≤ κ ∧ ∀ z ∈ I.attainable, z.1 + κ * z.2 < c :=
  exists_multiplier_of_isClosed_convex I.convex_attainable I.isClosed_attainable
    (fun _ hz _ h1 h2 => I.mem_attainable_of_le hz h1 h2) I.zero_mem_attainable
    (fun h => absurd (I.fst_le_secondBest_of_mem_attainable h le_rfl) (not_le.2 hc))

/-- **Headline.**  From Lagrangian values to the second best of a finite instance: if for
every budget multiplier `κ ≥ 0` and every pair of anchor weights `M₀`, `M₁` some rule with
values in `[0, 1]` and nondecreasing interim net shares has Lagrangian value
`I.lagrangian κ M₀ M₁ y` at least `c`, then `c ≤ I.secondBest`.

The proof combines the minimax step `exists_forall_le_lagrangian` (one rule against all anchor
weights, for a fixed multiplier) with the multiplier of `exists_multiplier_lt`. -/
theorem le_secondBest_of_forall_lagrangian {c : ℝ}
    (h : ∀ κ : ℝ, 0 ≤ κ → ∀ M₀ ∈ anchors n, ∀ M₁ ∈ anchors m,
      ∃ y ∈ I.monotoneRules, c ≤ I.lagrangian κ M₀ M₁ y) :
    c ≤ I.secondBest := by
  by_contra hlt
  obtain ⟨κ, hκ, hH⟩ := I.exists_multiplier_lt (not_le.1 hlt)
  obtain ⟨y, hy, hall⟩ := I.exists_forall_le_lagrangian hκ (h κ hκ)
  obtain ⟨M₀, h₀, M₁, h₁, hmem⟩ := I.exists_mem_attainable hy
  have h1 : I.gains y + κ * (I.gains y - I.rent₀ y M₀ - I.rent₁ y M₁) < c := hH _ hmem
  have h2 : c ≤ I.gains y + κ * (I.gains y - I.rent₀ y M₀ - I.rent₁ y M₁) := hall M₀ h₀ M₁ h₁
  exact (lt_of_lt_of_le h1 h2).false

/-- At the multiplier zero the Lagrangian is the gains. -/
example (M₀ : Fin n → ℝ) (M₁ : Fin m → ℝ) (y : Fin n → Fin m → ℝ) :
    I.lagrangian 0 M₀ M₁ y = I.gains y := by
  simp [lagrangian]

/-- A pair `(g, 0)` is attainable as soon as some rule with nondecreasing interim net shares
has gains at least `g` and covers its rents at all anchor weights. -/
example {g : ℝ} {y : Fin n → Fin m → ℝ} (hy : y ∈ I.monotoneRules) (hg : g ≤ I.gains y)
    (hr : ∀ M₀ ∈ anchors n, ∀ M₁ ∈ anchors m, I.rent₀ y M₀ + I.rent₁ y M₁ ≤ I.gains y) :
    ((g, 0) : ℝ × ℝ) ∈ I.attainable :=
  ⟨y, hy, hg, fun M₀ h₀ M₁ h₁ => by
    have := hr M₀ h₀ M₁ h₁
    show (0 : ℝ) ≤ I.gains y - I.rent₀ y M₀ - I.rent₁ y M₁
    linarith⟩

end Instance

end FinPartnership

end Auctions
