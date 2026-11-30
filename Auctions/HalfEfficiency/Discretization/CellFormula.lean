/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discretization.Masses
import Auctions.BilateralTrade.Basic

/-!
# The cell formula

For functions `u` of the seller's cost and `v` of the buyer's value and a weight `φ` of the
two cell indices,

`∫ (v (θ 1) - u (θ 0)) * φ (sellerIdx (θ 0)) (buyerIdx (θ 1))
  = ∑ i < N, ∑ j < N, φ i j * (S.law.real A_i * ∫ b in C_j, v - B.law.real C_j * ∫ s in A_i, u)`

where `A_i`, `C_j` are the cells and the grid covers the buyer's values
(`integral_sub_mul_comp_idx`).  With `u = v = id` this computes the gains of a step rule, with
the virtual types its virtual surplus, and with `u = 0`, `v = 1` the expectation of a function
of the indices (`integral_comp_idx`).

The proof writes the integrand, almost everywhere, as a finite sum of products of a function
of `θ 0` and a function of `θ 1`, and integrates each product with the product formula for
the prior (`integral_prior_mul`).
-/

open MeasureTheory Function Set Finset

namespace Auctions

namespace BilateralTrade

variable (S B : ValueDistribution)

/-- **The product formula for the prior.**  It needs no integrability: both sides are `0` when
a factor is not integrable. -/
theorem integral_prior_mul (a b : ℝ → ℝ) :
    ∫ θ, a (θ 0) * b (θ 1) ∂(env S B).prior = (∫ s, a s ∂S.law) * ∫ v, b v ∂B.law := by
  have h := integral_fintype_prod_eq_prod (ι := Fin 2) (E := fun _ => ℝ) (μ := (env S B).μ)
    (fun i => (![a, b] : Fin 2 → ℝ → ℝ) i)
  simp only [Fin.prod_univ_two] at h
  exact h

/-- A product of an integrable function of the cost and an integrable function of the value
is integrable for the prior.

Proof sketch. `MeasureTheory.Integrable.fintype_prod_dep` for the family `![a, b]` (integrable
for `(env S B).μ i` by `Fin.forall_fin_two`), and `Fin.prod_univ_two`. -/
theorem integrable_prior_mul {a b : ℝ → ℝ} (ha : Integrable a S.law) (hb : Integrable b B.law) :
    Integrable (fun θ : Fin 2 → ℝ => a (θ 0) * b (θ 1)) (env S B).prior := by
  have h := Integrable.fintype_prod_dep (ι := Fin 2) (E := fun _ => ℝ) (μ := (env S B).μ)
    (f := fun i => (![a, b] : Fin 2 → ℝ → ℝ) i) (Fin.forall_fin_two.mpr ⟨ha, hb⟩)
  simp only [Fin.prod_univ_two] at h
  exact h

variable {n N : ℕ}

/-- The contribution of the pair of cells `(i, j)` to `v (θ 1) - u (θ 0)`. -/
noncomputable def cellTerm (n : ℕ) (u v : ℝ → ℝ) (i j : ℕ) (θ : Fin 2 → ℝ) : ℝ :=
  (sellerCell S n i).indicator (fun _ => (1 : ℝ)) (θ 0) * (buyerCell S n j).indicator v (θ 1)
    - (sellerCell S n i).indicator u (θ 0) * (buyerCell S n j).indicator (fun _ => (1 : ℝ)) (θ 1)

/-- A cell term is `v (θ 1) - u (θ 0)` on its pair of cells and `0` elsewhere. -/
theorem cellTerm_eq (u v : ℝ → ℝ) (i j : ℕ) (θ : Fin 2 → ℝ) :
    cellTerm S n u v i j θ
      = if sellerIdx S n (θ 0) = i ∧ buyerIdx S n (θ 1) = j then v (θ 1) - u (θ 0) else 0 := by
  by_cases h0 : sellerIdx S n (θ 0) = i <;> by_cases h1 : buyerIdx S n (θ 1) = j <;>
    simp [cellTerm, indicator_of_mem, indicator_of_notMem, h0, h1]

/-- Almost every profile has both indices below `N`, once the grid covers the buyer's values.

Proof sketch. `(env S B).ae_mem_typeBox.mono`; by `mem_typeBox_iff`, `θ 0 ≤ S.hi` and
`θ 1 ≤ B.hi`.  Then `sellerIdx_lt S hn` with `hnN`, and `buyerIdx_lt S hn (hn.trans_le hnN)`
with `θ 1 ≤ B.hi < gridPoint S n (N + 1)`. -/
theorem ae_idx_lt (hn : 0 < n) (hnN : n ≤ N) (hN : B.hi < gridPoint S n (N + 1)) :
    ∀ᵐ θ ∂(env S B).prior, sellerIdx S n (θ 0) < N ∧ buyerIdx S n (θ 1) < N := by
  filter_upwards [(env S B).ae_mem_typeBox] with θ hθ
  rw [mem_typeBox_iff] at hθ
  exact ⟨(sellerIdx_lt S hn hθ.1.2).trans_le hnN,
    buyerIdx_lt S hn (hn.trans_le hnN) (hθ.2.2.trans_lt hN)⟩

/-- The pointwise decomposition into cells.

Proof sketch. On the right only the term `i = sellerIdx S n (θ 0)`, `j = buyerIdx S n (θ 1)`
survives: `Finset.sum_eq_single` twice (the indices lie in `range N` by `h0`, `h1`); for other
`i` or `j` an indicator vanishes (`Set.indicator_of_notMem`, `mem_sellerCell`,
`mem_buyerCell`), and at the surviving term all four indicators are evaluated by
`Set.indicator_of_mem`; `ring`. -/
theorem sub_mul_eq_sum_cellTerm (u v : ℝ → ℝ) (φ : ℕ → ℕ → ℝ) {θ : Fin 2 → ℝ}
    (h0 : sellerIdx S n (θ 0) < N) (h1 : buyerIdx S n (θ 1) < N) :
    (v (θ 1) - u (θ 0)) * φ (sellerIdx S n (θ 0)) (buyerIdx S n (θ 1))
      = ∑ i ∈ range N, ∑ j ∈ range N, φ i j * cellTerm S n u v i j θ := by
  simp_rw [cellTerm_eq]
  rw [Finset.sum_eq_single_of_mem _ (mem_range.2 h0)]
  · rw [Finset.sum_eq_single_of_mem _ (mem_range.2 h1)]
    · simp [mul_comm]
    · intro j _ hj
      simp [Ne.symm hj]
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [Ne.symm hi]

/-- A cell term is integrable.

Proof sketch. `Integrable.sub` of two instances of `integrable_prior_mul`; the factors are
`(integrable_const 1).indicator (measurableSet_sellerCell S n i)`,
`hv.indicator (measurableSet_buyerCell S n j)`, `hu.indicator _` and
`(integrable_const 1).indicator _`. -/
theorem integrable_cellTerm {u v : ℝ → ℝ} (hu : Integrable u S.law) (hv : Integrable v B.law)
    (i j : ℕ) : Integrable (cellTerm S n u v i j) (env S B).prior := by
  exact (integrable_prior_mul S B ((integrable_const 1).indicator (measurableSet_sellerCell S n i))
    (hv.indicator (measurableSet_buyerCell S n j))).sub
    (integrable_prior_mul S B (hu.indicator (measurableSet_sellerCell S n i))
      ((integrable_const 1).indicator (measurableSet_buyerCell S n j)))

/-- The integral of a cell term.

Proof sketch. Unfold `cellTerm`; `MeasureTheory.integral_sub` (integrable as in
`integrable_cellTerm`), `integral_prior_mul` twice, and
`MeasureTheory.integral_indicator` with the measurable cells: the indicator of the constant `1`
integrates to the mass (`MeasureTheory.setIntegral_const`, `smul_eq_mul`, `mul_one`), the
indicators of `u`, `v` to the set integrals; `mul_comm`. -/
theorem integral_cellTerm {u v : ℝ → ℝ} (hu : Integrable u S.law) (hv : Integrable v B.law)
    (i j : ℕ) :
    ∫ θ, cellTerm S n u v i j θ ∂(env S B).prior
      = S.law.real (sellerCell S n i) * ∫ b in buyerCell S n j, v b ∂B.law
        - B.law.real (buyerCell S n j) * ∫ s in sellerCell S n i, u s ∂S.law := by
  have h1 := integrable_prior_mul S B
    ((integrable_const (1 : ℝ)).indicator (measurableSet_sellerCell S n i))
    (hv.indicator (measurableSet_buyerCell S n j))
  have h2 := integrable_prior_mul S B (hu.indicator (measurableSet_sellerCell S n i))
    ((integrable_const (1 : ℝ)).indicator (measurableSet_buyerCell S n j))
  simp only [cellTerm]
  rw [integral_sub h1 h2, integral_prior_mul, integral_prior_mul,
    integral_indicator (measurableSet_sellerCell S n i),
    integral_indicator (measurableSet_buyerCell S n j),
    integral_indicator (measurableSet_sellerCell S n i),
    integral_indicator (measurableSet_buyerCell S n j), setIntegral_const, setIntegral_const,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, mul_comm (∫ s in _, u s ∂S.law)]

/-- **The cell formula.**

Proof sketch. `MeasureTheory.integral_congr_ae` along `ae_idx_lt S B hn hnN hN` and
`sub_mul_eq_sum_cellTerm`; then `MeasureTheory.integral_finsetSum` twice (each term integrable
by `(integrable_cellTerm S B hu hv i j).const_mul _`, sums by
`MeasureTheory.integrable_finsetSum`), `MeasureTheory.integral_const_mul` and
`integral_cellTerm`. -/
theorem integral_sub_mul_comp_idx (hn : 0 < n) (hnN : n ≤ N) (hN : B.hi < gridPoint S n (N + 1))
    {u v : ℝ → ℝ} (hu : Integrable u S.law) (hv : Integrable v B.law) (φ : ℕ → ℕ → ℝ) :
    ∫ θ, (v (θ 1) - u (θ 0)) * φ (sellerIdx S n (θ 0)) (buyerIdx S n (θ 1)) ∂(env S B).prior
      = ∑ i ∈ range N, ∑ j ∈ range N, φ i j *
          (S.law.real (sellerCell S n i) * ∫ b in buyerCell S n j, v b ∂B.law
            - B.law.real (buyerCell S n j) * ∫ s in sellerCell S n i, u s ∂S.law) := by
  rw [integral_congr_ae ((ae_idx_lt S B hn hnN hN).mono fun θ hθ =>
    sub_mul_eq_sum_cellTerm S u v φ hθ.1 hθ.2)]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrable_cellTerm S B hu hv i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_cellTerm S B hu hv i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_cellTerm S B hu hv]

/-- A function of the two cell indices is integrable for the prior.

Proof sketch. By `ae_idx_lt` and `sub_mul_eq_sum_cellTerm` with `u = 0`, `v = 1` the function is
almost everywhere equal to `∑ i ∈ range N, ∑ j ∈ range N, φ i j * cellTerm S n 0 1 i j θ`
(`sub_zero`, `one_mul`), which is integrable by `MeasureTheory.integrable_finsetSum` and
`integrable_cellTerm` (`integrable_zero`, `integrable_const`); `Integrable.congr`. -/
theorem integrable_comp_idx (hn : 0 < n) (hnN : n ≤ N) (hN : B.hi < gridPoint S n (N + 1))
    (φ : ℕ → ℕ → ℝ) :
    Integrable (fun θ : Fin 2 → ℝ => φ (sellerIdx S n (θ 0)) (buyerIdx S n (θ 1)))
      (env S B).prior := by
  refine (integrable_finsetSum (range N) fun i _ => integrable_finsetSum (range N) fun j _ =>
    (integrable_cellTerm S B (n := n) (integrable_const (0 : ℝ)) (integrable_const (1 : ℝ)) i j).const_mul
      (φ i j)).congr ?_
  filter_upwards [ae_idx_lt S B hn hnN hN] with θ hθ
  have h := sub_mul_eq_sum_cellTerm S (fun _ => (0 : ℝ)) (fun _ => (1 : ℝ)) φ hθ.1 hθ.2
  simp only [sub_zero, one_mul] at h
  rw [h]

/-- The expectation of a function of the two cell indices.

Proof sketch. `integral_sub_mul_comp_idx` with `u = fun _ => 0`, `v = fun _ => 1`
(`integrable_zero`, `integrable_const`): the left side simplifies by `sub_zero`, `one_mul`; on
the right `MeasureTheory.integral_zero`, `mul_zero`, `sub_zero`,
`MeasureTheory.setIntegral_const`, `smul_eq_mul`, `mul_one`. -/
theorem integral_comp_idx (hn : 0 < n) (hnN : n ≤ N) (hN : B.hi < gridPoint S n (N + 1))
    (φ : ℕ → ℕ → ℝ) :
    ∫ θ, φ (sellerIdx S n (θ 0)) (buyerIdx S n (θ 1)) ∂(env S B).prior
      = ∑ i ∈ range N, ∑ j ∈ range N,
          φ i j * (S.law.real (sellerCell S n i) * B.law.real (buyerCell S n j)) := by
  have h := integral_sub_mul_comp_idx S B hn hnN hN (integrable_const (0 : ℝ))
    (integrable_const (1 : ℝ)) φ
  simp only [sub_zero, one_mul, integral_zero, mul_zero, setIntegral_const, smul_eq_mul,
    mul_one] at h
  exact h

end BilateralTrade

end Auctions
