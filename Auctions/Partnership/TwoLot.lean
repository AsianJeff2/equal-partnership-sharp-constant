/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.TwoPartner

/-!
# The two-lot mechanism for dissolving a two-person partnership

Partner `0` owns the lot `r` of the asset, partner `1` the lot `1 - r` (`TwoPartner.env r D₀ D₁`).
Take a bilateral trade mechanism `M` in which partner `0` sells (seller `D₀`, buyer `D₁`:
`BilateralTrade.env D₀ D₁`) and a bilateral trade mechanism `M'` in which partner `1` sells
(seller `D₁`, buyer `D₀`: `BilateralTrade.env D₁ D₀`, whose coordinates are those of the
partnership exchanged by `TwoPartner.swapProfile`).  The *two-lot mechanism*
`TwoPartner.twoLot` runs `M` on partner `0`'s lot and `M'` on partner `1`'s lot: at the reported
profile `θ` partner `0` ends with the share

`r * (1 - p θ) + (1 - r) * p' (swapProfile θ)`,

where `p = M.alloc` and `p' = M'.alloc` are the probabilities of trade, and each partner pays `r`
times the payment in `M` plus `1 - r` times the payment in `M'` (in the role the partner has
there).  Each partner's ex post utility is the same combination of the utilities in `M` and
`M'`, hence so are interim utilities; incentive compatibility, interim individual rationality and
budget balance carry over, and the gains are `r * gains(M) + (1 - r) * gains(M')`.

## Main definitions

* `TwoPartner.twoLot`: the two-lot mechanism.
* `TwoPartner.ofOne`: for `r = 1`, a dissolution mechanism read as a bilateral trade mechanism.

## Main statements

* `TwoPartner.add_mem_feasibleGains`: the share-weighted sum of feasible bilateral gains is
  feasible for the partnership.
* `TwoPartner.secondBest_ge`: `r * BilateralTrade.secondBest D₀ D₁ +
  (1 - r) * BilateralTrade.secondBest D₁ D₀ ≤ secondBest r D₀ D₁` for `r ∈ [0, 1]`.
* `TwoPartner.secondBest_one`: with `r = 1` the dissolution problem is bilateral trade with seller
  `D₀` and buyer `D₁`: `secondBest 1 D₀ D₁ = BilateralTrade.secondBest D₀ D₁`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace TwoPartner

variable {r : ℝ} {D₀ D₁ : ValueDistribution}

/-- The relabelling of the two partners. -/
abbrev σ : Equiv.Perm (Fin 2) :=
  Equiv.swap 0 1

theorem swapProfile_update (θ : Fin 2 → ℝ) (i : Fin 2) (s : ℝ) :
    swapProfile (update θ i s) = update (swapProfile θ) (σ i) s := by
  fin_cases i
  · exact swapProfile_update_zero θ s
  · exact swapProfile_update_one θ s

theorem mem_typeSet_swap {i : Fin 2} {s : ℝ} (hs : s ∈ (env r D₀ D₁).typeSet i) :
    s ∈ (BilateralTrade.env D₁ D₀).typeSet (σ i) := by
  fin_cases i <;> exact hs

theorem twoLot_mem_Icc (hr : r ∈ Icc (0 : ℝ) 1) (a b : unitInterval) :
    r * (1 - (a : ℝ)) + (1 - r) * b ∈ Icc (0 : ℝ) 1 := by
  have h1 := sub_nonneg.2 hr.2
  have ha := sub_nonneg.2 a.2.2
  constructor
  · have := mul_nonneg hr.1 ha
    have := mul_nonneg h1 b.2.1
    linarith
  · have := mul_le_mul_of_nonneg_left (sub_le_self 1 a.2.1) hr.1
    have := mul_le_mul_of_nonneg_left b.2.2 h1
    linarith

section TwoLot

variable (hr : r ∈ Icc (0 : ℝ) 1) (M : Mechanism (BilateralTrade.env D₀ D₁))
  (M' : Mechanism (BilateralTrade.env D₁ D₀))

/-- The two-lot mechanism: the bilateral mechanism `M` (partner `0` sells to partner `1`) runs on
partner `0`'s lot `r`, and the bilateral mechanism `M'` (partner `1` sells to partner `0`, with
the coordinates exchanged) runs on partner `1`'s lot `1 - r`.  Partner `0`'s final share is
`r * (1 - p θ) + (1 - r) * p' (swapProfile θ)`, and partner `i` pays
`r * M.payment i θ + (1 - r) * M'.payment (σ i) (swapProfile θ)`. -/
noncomputable def twoLot : Mechanism (env r D₀ D₁) where
  alloc θ := ⟨r * (1 - (M.alloc θ : ℝ)) + (1 - r) * M'.alloc (swapProfile θ),
    twoLot_mem_Icc hr _ _⟩
  payment i θ := r * M.payment i θ + (1 - r) * M'.payment (σ i) (swapProfile θ)
  measurable_alloc := by
    have h1 : Measurable fun θ => ((M.alloc θ : unitInterval) : ℝ) :=
      measurable_subtype_coe.comp M.measurable_alloc
    have h2 : Measurable fun θ => ((M'.alloc (swapProfile θ) : unitInterval) : ℝ) :=
      measurable_subtype_coe.comp (M'.measurable_alloc.comp swapProfile.measurable)
    exact ((measurable_const.mul (measurable_const.sub h1)).add
      (measurable_const.mul h2)).subtype_mk
  measurable_payment i :=
    (measurable_const.mul (M.measurable_payment i)).add
      (measurable_const.mul ((M'.measurable_payment (σ i)).comp swapProfile.measurable))
  integrable_payment i :=
    ((M.integrable_payment i).const_mul r).add
      ((integrable_comp_swapProfile D₀ D₁ (M'.integrable_payment (σ i))).const_mul (1 - r))
  integrable_payment_update i s hs := by
    have h2 : Integrable (fun θ => M'.payment (σ i) (swapProfile (update θ i s)))
        (BilateralTrade.env D₀ D₁).prior := by
      simp only [swapProfile_update]
      exact integrable_comp_swapProfile D₀ D₁
        (f := fun θ => M'.payment (σ i) (update θ (σ i) s))
        (M'.integrable_payment_update (σ i) s (mem_typeSet_swap hs))
    exact ((M.integrable_payment_update i s hs).const_mul r).add (h2.const_mul (1 - r))

theorem coe_twoLot_alloc (θ : Fin 2 → ℝ) :
    ((twoLot hr M M').alloc θ : ℝ) =
      r * (1 - (M.alloc θ : ℝ)) + (1 - r) * M'.alloc (swapProfile θ) :=
  rfl

/-- Each partner's ex post utility in the two-lot mechanism is `r` times the utility in `M` plus
`1 - r` times the utility in `M'` (in the role the partner has there). -/
theorem utility_twoLot (i : Fin 2) (t : ℝ) (θ : Fin 2 → ℝ) :
    (twoLot hr M M').utility i t θ =
      r * M.utility i t θ + (1 - r) * M'.utility (σ i) t (swapProfile θ) := by
  fin_cases i <;>
    simp [Mechanism.utility, Environment.value_def, twoLot, σ] <;> ring

/-- Interim utilities in the two-lot mechanism are the same combination of the interim utilities
in `M` and `M'`, at every report `s` of the type interval. -/
theorem interimUtility_twoLot (i : Fin 2) (t : ℝ) {s : ℝ} (hs : s ∈ (env r D₀ D₁).typeSet i) :
    (twoLot hr M M').interimUtility i t s =
      r * M.interimUtility i t s + (1 - r) * M'.interimUtility (σ i) t s := by
  have h1 : Integrable (fun θ => r * M.utility i t (update θ i s))
      (BilateralTrade.env D₀ D₁).prior :=
    (M.integrable_utility_update i t hs).const_mul r
  have h2 : Integrable
      (fun θ => (1 - r) * M'.utility (σ i) t (update (swapProfile θ) (σ i) s))
      (BilateralTrade.env D₀ D₁).prior :=
    (integrable_comp_swapProfile D₀ D₁
      (f := fun θ => M'.utility (σ i) t (update θ (σ i) s))
      (M'.integrable_utility_update (σ i) t (mem_typeSet_swap hs))).const_mul (1 - r)
  have h3 : ∫ θ, M'.utility (σ i) t (update (swapProfile θ) (σ i) s)
      ∂(BilateralTrade.env D₀ D₁).prior =
      ∫ θ, M'.utility (σ i) t (update θ (σ i) s) ∂(BilateralTrade.env D₁ D₀).prior :=
    integral_swapProfile D₀ D₁ (fun θ => M'.utility (σ i) t (update θ (σ i) s))
  have key : (twoLot hr M M').interimUtility i t s =
      ∫ θ, (r * M.utility i t (update θ i s) +
        (1 - r) * M'.utility (σ i) t (update (swapProfile θ) (σ i) s))
        ∂(BilateralTrade.env D₀ D₁).prior := by
    simp only [Mechanism.interimUtility, interim_def, utility_twoLot, swapProfile_update]
    rfl
  rw [key, integral_add h1 h2, integral_const_mul, integral_const_mul, h3]
  rfl

theorem truthfulUtility_twoLot (i : Fin 2) {t : ℝ} (ht : t ∈ (env r D₀ D₁).typeSet i) :
    (twoLot hr M M').truthfulUtility i t =
      r * M.truthfulUtility i t + (1 - r) * M'.truthfulUtility (σ i) t :=
  interimUtility_twoLot hr M M' i t ht

theorem isBIC_twoLot (hM : M.IsBIC) (hM' : M'.IsBIC) : (twoLot hr M M').IsBIC := by
  intro i t ht s hs
  rw [interimUtility_twoLot hr M M' i t hs, truthfulUtility_twoLot hr M M' i ht]
  have h1 := mul_le_mul_of_nonneg_left (hM i t ht s hs) hr.1
  have h2 := mul_le_mul_of_nonneg_left
    (hM' (σ i) t (mem_typeSet_swap ht) s (mem_typeSet_swap hs)) (sub_nonneg.2 hr.2)
  exact add_le_add h1 h2

theorem isIR_twoLot (hM : M.IsIR) (hM' : M'.IsIR) : (twoLot hr M M').IsIR := by
  intro i t ht
  rw [truthfulUtility_twoLot hr M M' i ht]
  exact add_nonneg (mul_nonneg hr.1 (hM i t ht))
    (mul_nonneg (sub_nonneg.2 hr.2) (hM' (σ i) t (mem_typeSet_swap ht)))

theorem isBudgetBalanced_twoLot (hM : M.IsBudgetBalanced) (hM' : M'.IsBudgetBalanced) :
    (twoLot hr M M').IsBudgetBalanced := by
  intro θ hθ
  have h1 := (BilateralTrade.isBudgetBalanced_iff D₀ D₁).1 hM θ hθ
  have h2 := (BilateralTrade.isBudgetBalanced_iff D₁ D₀).1 hM' (swapProfile θ)
    ((swapProfile_mem_typeBox_iff D₀ D₁).2 hθ)
  simp only [Fin.sum_univ_two, twoLot, σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
  linear_combination r * h1 + (1 - r) * h2

/-- The gains of the two-lot mechanism are `r` times the gains of `M` plus `1 - r` times the
gains of `M'`. -/
theorem gains_twoLot :
    gains r D₀ D₁ (twoLot hr M M').alloc =
      r * BilateralTrade.gains D₀ D₁ M.alloc + (1 - r) * BilateralTrade.gains D₁ D₀ M'.alloc := by
  obtain ⟨C, hC⟩ := BilateralTrade.exists_abs_sub_le D₀ D₁
  obtain ⟨C', hC'⟩ := BilateralTrade.exists_abs_sub_le D₁ D₀
  have hm : Measurable fun θ : Fin 2 → ℝ => θ 1 - θ 0 :=
    (measurable_pi_apply 1).sub (measurable_pi_apply 0)
  have h1 : Integrable (fun θ : Fin 2 → ℝ => r * ((θ 1 - θ 0) * (M.alloc θ : ℝ)))
      (BilateralTrade.env D₀ D₁).prior :=
    (BilateralTrade.integrable_mul_coe D₀ D₁ hm hC M.measurable_alloc).const_mul r
  have h2 : Integrable (fun θ : Fin 2 → ℝ =>
      (1 - r) * ((swapProfile θ 1 - swapProfile θ 0) * (M'.alloc (swapProfile θ) : ℝ)))
      (BilateralTrade.env D₀ D₁).prior :=
    (integrable_comp_swapProfile D₀ D₁ (f := fun θ => (θ 1 - θ 0) * (M'.alloc θ : ℝ))
      (BilateralTrade.integrable_mul_coe D₁ D₀ hm hC' M'.measurable_alloc)).const_mul (1 - r)
  have h3 : ∫ θ, (swapProfile θ 1 - swapProfile θ 0) * (M'.alloc (swapProfile θ) : ℝ)
      ∂(BilateralTrade.env D₀ D₁).prior =
      ∫ θ, (θ 1 - θ 0) * (M'.alloc θ : ℝ) ∂(BilateralTrade.env D₁ D₀).prior :=
    integral_swapProfile D₀ D₁ (fun θ => (θ 1 - θ 0) * (M'.alloc θ : ℝ))
  have key : gains r D₀ D₁ (twoLot hr M M').alloc =
      ∫ θ, (r * ((θ 1 - θ 0) * (M.alloc θ : ℝ)) +
        (1 - r) * ((swapProfile θ 1 - swapProfile θ 0) * (M'.alloc (swapProfile θ) : ℝ)))
        ∂(BilateralTrade.env D₀ D₁).prior := by
    unfold gains
    refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp only [coe_twoLot_alloc, swapProfile_zero, swapProfile_one]
    ring
  rw [key, integral_add h1 h2, integral_const_mul, integral_const_mul, h3]
  rfl

end TwoLot

/-- The share-weighted sum of a feasible gain for partner `0` selling to partner `1` and a
feasible gain for partner `1` selling to partner `0` is a feasible gain of dissolving the
partnership, for `r ∈ [0, 1]`. -/
theorem add_mem_feasibleGains (hr : r ∈ Icc (0 : ℝ) 1) {g g' : ℝ}
    (hg : g ∈ BilateralTrade.feasibleGains D₀ D₁)
    (hg' : g' ∈ BilateralTrade.feasibleGains D₁ D₀) :
    r * g + (1 - r) * g' ∈ feasibleGains r D₀ D₁ := by
  obtain ⟨M, hBIC, hIR, hBB, rfl⟩ := hg
  obtain ⟨M', hBIC', hIR', hBB', rfl⟩ := hg'
  exact ⟨twoLot hr M M', isBIC_twoLot hr M M' hBIC hBIC', isIR_twoLot hr M M' hIR hIR',
    isBudgetBalanced_twoLot hr M M' hBB hBB', gains_twoLot hr M M'⟩

variable (D₀ D₁) in
/-- **Headline.**  For shares `r ∈ [0, 1]` and `1 - r`, the second-best gains of dissolving the
partnership are at least the share-weighted sum of the two bilateral second bests, partner `0`
selling to partner `1` (seller `D₀`, buyer `D₁`) and partner `1` selling to partner `0` (seller
`D₁`, buyer `D₀`):
`r * BilateralTrade.secondBest D₀ D₁ + (1 - r) * BilateralTrade.secondBest D₁ D₀ ≤
  secondBest r D₀ D₁`. -/
theorem secondBest_ge (hr : r ∈ Icc (0 : ℝ) 1) :
    r * BilateralTrade.secondBest D₀ D₁ + (1 - r) * BilateralTrade.secondBest D₁ D₀ ≤
      secondBest r D₀ D₁ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨M, hBIC, hIR, hBB, hM⟩ := BilateralTrade.exists_secondBest_sub_lt D₀ D₁ hε
  obtain ⟨M', hBIC', hIR', hBB', hM'⟩ := BilateralTrade.exists_secondBest_sub_lt D₁ D₀ hε
  have hmem := add_mem_feasibleGains hr ⟨M, hBIC, hIR, hBB, rfl⟩ ⟨M', hBIC', hIR', hBB', rfl⟩
  have hle := le_csSup (bddAbove_feasibleGains D₀ D₁ hr) hmem
  have h1 := mul_le_mul_of_nonneg_left hM.le hr.1
  have h2 := mul_le_mul_of_nonneg_left hM'.le (sub_nonneg.2 hr.2)
  rw [secondBest]
  nlinarith

/-! ### One owner -/

variable (N : Mechanism (env 1 D₀ D₁))

/-- With `r = 1`, a dissolution mechanism read as a bilateral trade mechanism with seller `D₀`
and buyer `D₁`: the probability of trade is the share `1 - x` that partner `0` gives up, and the
payments are unchanged. -/
noncomputable def ofOne : Mechanism (BilateralTrade.env D₀ D₁) where
  alloc θ := unitInterval.symm (N.alloc θ)
  payment := N.payment
  measurable_alloc := unitInterval.continuous_symm.measurable.comp N.measurable_alloc
  measurable_payment := N.measurable_payment
  integrable_payment := N.integrable_payment
  integrable_payment_update := N.integrable_payment_update

theorem utility_ofOne : (ofOne N).utility = N.utility := by
  funext i t θ
  fin_cases i <;> simp [Mechanism.utility, Environment.value_def, ofOne]

theorem interimUtility_ofOne : (ofOne N).interimUtility = N.interimUtility := by
  funext i t s
  simp only [Mechanism.interimUtility, utility_ofOne]
  rfl

theorem gains_ofOne : BilateralTrade.gains D₀ D₁ (ofOne N).alloc = gains 1 D₀ D₁ N.alloc := by
  unfold BilateralTrade.gains gains
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [ofOne, unitInterval.coe_symm_eq]
  ring

theorem feasibleGains_one_subset : feasibleGains 1 D₀ D₁ ⊆ BilateralTrade.feasibleGains D₀ D₁ := by
  rintro _ ⟨N, hBIC, hIR, hBB, rfl⟩
  refine ⟨ofOne N, ?_, ?_, ?_, gains_ofOne N⟩
  · intro i t ht s hs
    simp only [Mechanism.truthfulUtility, interimUtility_ofOne]
    exact hBIC i t ht s hs
  · intro i t ht
    simp only [Mechanism.truthfulUtility, interimUtility_ofOne]
    exact hIR i t ht
  · exact hBB

variable (D₀ D₁) in
/-- **Headline.**  With `r = 1` (partner `0` owns the whole asset) the second-best gains of
dissolving the partnership are the second-best gains from trade with seller `D₀` and buyer
`D₁`. -/
theorem secondBest_one : secondBest 1 D₀ D₁ = BilateralTrade.secondBest D₀ D₁ := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine le_antisymm (csSup_le (feasibleGains_nonempty D₀ D₁ h1) fun g hg =>
    le_csSup (BilateralTrade.bddAbove_feasibleGains D₀ D₁) (feasibleGains_one_subset hg)) ?_
  simpa using secondBest_ge D₀ D₁ h1

end TwoPartner

end Auctions
