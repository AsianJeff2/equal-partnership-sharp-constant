/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Mathlib
import Auctions.Partnership.Finite.RentAnchor

/-!
# The least expected rent in a finite instance

For one side of a finite instance (`Auctions.FinPartnership`), with values `v`, probabilities
`w` and interim net shares `X`:

* `convex_anchors`, `isCompact_anchors`, `anchors_nonempty`: the set of anchor weights is a
  nonempty compact convex set;
* `sideRent_le_sum`: every nonnegative utility vector that satisfies the incentive constraints
  has expectation at least `sideRent v w M X`, for every vector `M` of anchor weights;
* `exists_sum_eq_sideRent`: for nondecreasing `X` the bound is attained by some utility vector
  and some anchor weights;
* `concaveOn_sideRent`: for nondecreasing `X` the rent is concave in the anchor weights.

For an instance `I`:

* `Instance.monotone_slope_of_isFeasible`: the rule of a feasible triple has nondecreasing
  interim net shares;
* `Instance.exists_isFeasible_iff`: a rule with nondecreasing interim net shares admits feasible
  utilities if and only if its gains cover the two rents at all anchor weights.
-/

open Finset

namespace Auctions

namespace FinPartnership

variable {N : ℕ}

/-- The set of anchor weights is convex.

Proof sketch. `intro M hM M' hM' s t hs ht hst`; nonnegativity of each coordinate by
`add_nonneg` and `mul_nonneg` (after `Pi.add_apply`, `Pi.smul_apply`, `smul_eq_mul`); the sum
is `s * 1 + t * 1 = 1` by `Finset.sum_add_distrib`, `← Finset.mul_sum`, `hM.2`, `hM'.2`. -/
theorem convex_anchors (N : ℕ) : Convex ℝ (anchors N) := by
  intro M hM M' hM' s t hs ht hst
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hM.1 i)) (mul_nonneg ht (hM'.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hM.2, hM'.2]
    linarith

/-- The set of anchor weights is compact.

Proof sketch. It is a closed subset of the compact box `Set.pi Set.univ fun _ => Set.Icc 0 1`
(`isCompact_univ_pi`, `isCompact_Icc`): `IsCompact.of_isClosed_subset`.  Closed: the
intersection of `⋂ i, {M | 0 ≤ M i}` (`isClosed_iInter`, `isClosed_le continuous_const
(continuous_apply i)`) and `{M | ∑ i, M i = 1}` (`isClosed_eq` with `continuous_finsetSum`).
In the box: `M i ≤ ∑ j, M j = 1` by `Finset.single_le_sum`. -/
theorem isCompact_anchors (N : ℕ) : IsCompact (anchors N) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin N => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed (⋂ i : Fin N, {M : Fin N → ℝ | 0 ≤ M i}) :=
      isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {M : Fin N → ℝ | ∑ i, M i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    convert h1.inter h2 using 1
    ext M
    simp [anchors]
  · intro M hM i _
    exact ⟨hM.1 i, hM.2 ▸ Finset.single_le_sum (fun j _ => hM.1 j) (Finset.mem_univ i)⟩

/-- The set of anchor weights on at least one type is nonempty.

Proof sketch. The point mass `Pi.single ⟨0, hN⟩ 1`: nonnegative by `Pi.single_apply` and
`split_ifs`, with sum one by `Finset.sum_pi_single'` (or `Fintype.sum_pi_single'`). -/
theorem anchors_nonempty (hN : 0 < N) : (anchors N).Nonempty := by
  refine ⟨Pi.single ⟨0, hN⟩ 1, fun i => ?_, ?_⟩
  · by_cases h : i = ⟨0, hN⟩ <;> simp [h]
  · simp

/-- **Weak duality for the rent.**  A nonnegative utility vector that satisfies the incentive
constraints for the net shares `X` has expectation at least the rent at any anchor weights.

Proof sketch. `∑ i, w i * u i ≥ ∑ i, (w i - M i) * u i` because `∑ i, M i * u i ≥ 0`
(`Finset.sum_nonneg`, `hM.1`, `hu`; `sub_mul`, `Finset.sum_sub_distrib`).  By
`sum_sub_mul_eq_sum_gap (hw1.trans hM.2.symm) u` the right side is
`∑ h ∈ range (N - 1), ext (gap w M) h * (ext u (h + 1) - ext u h)`.  Compare termwise
(`Finset.sum_le_sum`) with `mul_max_sub_le`: for `h + 1 < N`, after `ext_of_lt`, the constraint
`hIC ⟨h + 1, _⟩ ⟨h, _⟩` gives `X h * (v (h + 1) - v h) ≤ u (h + 1) - u h` and
`hIC ⟨h, _⟩ ⟨h + 1, _⟩` gives `u (h + 1) - u h ≤ X (h + 1) * (v (h + 1) - v h)` (`linarith`).
No monotonicity of `v` and no sign of `w` is needed. -/
theorem sideRent_le_sum {v w M X u : Fin N → ℝ} (hw1 : ∑ i, w i = 1)
    (hM : M ∈ anchors N) (hu : ∀ i, 0 ≤ u i)
    (hIC : ∀ i i', u i' + X i' * (v i - v i') ≤ u i) :
    sideRent v w M X ≤ ∑ i, w i * u i := by
  have hMu : 0 ≤ ∑ i, M i * u i := Finset.sum_nonneg fun i _ => mul_nonneg (hM.1 i) (hu i)
  have hsplit : ∑ i, (w i - M i) * u i = ∑ i, w i * u i - ∑ i, M i * u i := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  have key : sideRent v w M X ≤ ∑ i, (w i - M i) * u i := by
    rw [sum_sub_mul_eq_sum_gap (hw1.trans hM.2.symm) u]
    unfold sideRent
    refine Finset.sum_le_sum fun h hh => ?_
    have hh' : h + 1 < N := by have := Finset.mem_range.1 hh; omega
    have hh0 : h < N := Nat.lt_of_succ_lt hh'
    simp only [ext_of_lt _ hh', ext_of_lt _ hh0]
    apply mul_max_sub_le
    · have := hIC ⟨h + 1, hh'⟩ ⟨h, hh0⟩
      linarith
    · have := hIC ⟨h, hh0⟩ ⟨h + 1, hh'⟩
      linarith
  linarith

/-- **Attainment of the rent.**  For nondecreasing net shares some nonnegative utility vector
that satisfies the incentive constraints has expectation equal to the rent at some anchor
weights: the utility `rentUtility v X` and the anchor weights `rentAnchor w X`. -/
theorem exists_sum_eq_sideRent {v w X : Fin N → ℝ} (hv : StrictMono v) (hw : ∀ i, 0 < w i)
    (hw1 : ∑ i, w i = 1) (hX : Monotone X) :
    ∃ u : Fin N → ℝ, ∃ M ∈ anchors N, (∀ i, 0 ≤ u i) ∧
      (∀ i i', u i' + X i' * (v i - v i') ≤ u i) ∧ ∑ i, w i * u i = sideRent v w M X := by
  have hwA : w ∈ anchors N := ⟨fun i => (hw i).le, hw1⟩
  refine ⟨rentUtility v X, rentAnchor w X, rentAnchor_mem_anchors hwA hX,
    rentUtility_nonneg hv.monotone X, fun i i' => rentUtility_ic hv.monotone hX i i', ?_⟩
  rw [sum_mul_rentUtility v w X hw1, sideRent_rentAnchor v hwA hX]

/-- For nondecreasing net shares the rent is concave in the anchor weights: by
`sideRent_eq_sum_min` the rent of every gap is a nonnegative multiple of a minimum of two
functions that are affine in the anchor weights (`gap_combo`, `min_mul_combo_le`). -/
theorem concaveOn_sideRent {v w X : Fin N → ℝ} (hv : StrictMono v) (hX : Monotone X) :
    ConcaveOn ℝ (anchors N) fun M => sideRent v w M X := by
  refine ⟨convex_anchors N, fun M _ M' _ s t hs ht hst => ?_⟩
  simp only [sideRent_eq_sum_min v w _ hX, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun h hh => ?_
  have hh' : h + 1 < N := by have := Finset.mem_range.1 hh; omega
  have hd : 0 ≤ ext v (h + 1) - ext v h := sub_nonneg.2 (ext_le_ext_succ hv.monotone hh')
  simp only [ext_of_lt _ (Nat.lt_of_succ_lt hh'), gap_combo w M M' hst]
  have key := mul_le_mul_of_nonneg_left
    (min_mul_combo_le hs ht (gap w M ⟨h, Nat.lt_of_succ_lt hh'⟩)
      (gap w M' ⟨h, Nat.lt_of_succ_lt hh'⟩) (X ⟨h, Nat.lt_of_succ_lt hh'⟩) (ext X (h + 1))) hd
  simp only [ext_of_lt _ (Nat.lt_of_succ_lt hh')] at key
  linarith [key]

namespace Instance

variable {n m : ℕ} (I : Instance n m)

/-- The rule of a feasible triple has values in `[0, 1]` and nondecreasing interim net shares.

Proof sketch. `obtain ⟨h01, -, -, ic₀, ic₁, -⟩ := h`; `refine ⟨h01, fun i i' hii => ?_,
fun j j' hjj => ?_⟩`.  For partner `0`: if `i = i'` this is `le_rfl`; otherwise
`I.a i < I.a i'` (`I.strictMono_a`), and adding `ic₀ i i'` and `ic₀ i' i` gives
`(I.a i' - I.a i) * (I.slope₀ y i' - I.slope₀ y i) ≥ 0` (`nlinarith`), hence the claim
(`le_of_mul_le_mul_left` or `nlinarith`).  The same for partner `1` with `ic₁` and
`I.strictMono_b`. -/
theorem monotone_slope_of_isFeasible {y : Fin n → Fin m → ℝ} {u₀ : Fin n → ℝ} {u₁ : Fin m → ℝ}
    (h : I.IsFeasible y u₀ u₁) : y ∈ I.monotoneRules := by
  obtain ⟨h01, -, -, ic₀, ic₁, -⟩ := h
  refine ⟨h01, fun i i' hii => ?_, fun j j' hjj => ?_⟩
  · rcases hii.lt_or_eq with hlt | rfl
    · have ha := I.strictMono_a hlt
      have h1 := ic₀ i i'
      have h2 := ic₀ i' i
      nlinarith
    · exact le_rfl
  · rcases hjj.lt_or_eq with hlt | rfl
    · have hb := I.strictMono_b hlt
      have h1 := ic₁ j j'
      have h2 := ic₁ j' j
      nlinarith
    · exact le_rfl

/-- **Headline.**  A rule with values in `[0, 1]` and nondecreasing interim net shares admits
feasible interim utilities if and only if its gains are at least the sum of the two rents at
every pair of anchor weights.

Proof sketch. Forward: with the feasible `u₀`, `u₁`, apply `sideRent_le_sum I.sum_p hM₀` and
`sideRent_le_sum I.sum_q hM₁` to the nonnegativity and incentive constraints, and add the
budget inequality (`linarith`, after unfolding `rent₀`, `rent₁`).  Backward:
`exists_sum_eq_sideRent I.strictMono_a I.p_pos I.sum_p hy.2.1` gives `u₀` and `M₀`, and the same
for partner `1` gives `u₁` and `M₁`; the triple `(y, u₀, u₁)` is feasible, the budget being
the hypothesis at `M₀`, `M₁`. -/
theorem exists_isFeasible_iff {y : Fin n → Fin m → ℝ} (hy : y ∈ I.monotoneRules) :
    (∃ u₀ u₁, I.IsFeasible y u₀ u₁) ↔
      ∀ M₀ ∈ anchors n, ∀ M₁ ∈ anchors m, I.rent₀ y M₀ + I.rent₁ y M₁ ≤ I.gains y := by
  constructor
  · rintro ⟨u₀, u₁, -, hu₀, hu₁, ic₀, ic₁, hb⟩ M₀ hM₀ M₁ hM₁
    have e₀ := sideRent_le_sum I.sum_p hM₀ hu₀ ic₀
    have e₁ := sideRent_le_sum I.sum_q hM₁ hu₁ ic₁
    unfold rent₀ rent₁
    linarith
  · intro h
    obtain ⟨u₀, M₀, hM₀, hu₀, ic₀, e₀⟩ :=
      exists_sum_eq_sideRent I.strictMono_a I.p_pos I.sum_p hy.2.1
    obtain ⟨u₁, M₁, hM₁, hu₁, ic₁, e₁⟩ :=
      exists_sum_eq_sideRent I.strictMono_b I.q_pos I.sum_q hy.2.2
    refine ⟨u₀, u₁, hy.1, hu₀, hu₁, ic₀, ic₁, ?_⟩
    have hle := h M₀ hM₀ M₁ hM₁
    unfold rent₀ rent₁ at hle
    linarith

end Instance

end FinPartnership

end Auctions
