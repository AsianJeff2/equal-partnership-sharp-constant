/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Probability.CdfLeft

/-!
# Common quantiles of two value laws

For two value laws `L₀`, `L₁` with distribution functions `F₀`, `F₁`, a point `m` is a *common
quantile at the share `r`* when `m` is an `r`-quantile of `L₁` and a `(1 - r)`-quantile of `L₀`:
`F₁(m-) ≤ r ≤ F₁(m)` and `F₀(m-) ≤ 1 - r ≤ F₀(m)`, where `F(m-) = P(v < m)` is
`ValueLaw.cdfLeft`.  With atoms the shares that have a common quantile at a given point form an
interval, which may be a single share.

The point `quantilePoint L₀ L₁` is the least `t` with `F₀(t) + F₁(t) ≥ 1`.  The shares between
`shareLo L₀ L₁ = max (F₁(m-)) (1 - F₀(m))` and `shareHi L₀ L₁ = min (F₁(m)) (1 - F₀(m-))`, with
`m` this point, are exactly the shares at which `m` is a common quantile, and this interval is
a nonempty subinterval of `[0, 1]`.

## Main definitions

* `LawTwoPartner.IsCommonQuantile r L₀ L₁ m`.
* `LawTwoPartner.quantilePoint L₀ L₁`, `LawTwoPartner.shareLo L₀ L₁`,
  `LawTwoPartner.shareHi L₀ L₁`.

## Main statements

* `LawTwoPartner.one_le_cdf_add_cdf_quantilePoint`,
  `LawTwoPartner.cdfLeft_add_cdfLeft_quantilePoint_le_one`.
* `LawTwoPartner.shareLo_le_shareHi`, `LawTwoPartner.Icc_share_subset`.
* `LawTwoPartner.isCommonQuantile_quantilePoint_iff`.
-/

open MeasureTheory Function Set Filter Topology

namespace Auctions

namespace LawTwoPartner

variable (r : ℝ) (L₀ L₁ : ValueLaw)

/-! ### Common quantiles -/

/-- The point `m` is an `r`-quantile of `L₁` and a `(1 - r)`-quantile of `L₀`:
`P(v₁ < m) ≤ r ≤ P(v₁ ≤ m)` and `P(v₀ < m) ≤ 1 - r ≤ P(v₀ ≤ m)`. -/
def IsCommonQuantile (m : ℝ) : Prop :=
  L₁.cdfLeft m ≤ r ∧ r ≤ L₁.cdf m ∧ L₀.cdfLeft m ≤ 1 - r ∧ 1 - r ≤ L₀.cdf m

variable {r L₀ L₁}

/-- A share with a common quantile lies in `[0, 1]`. -/
theorem IsCommonQuantile.mem_Icc {m : ℝ} (h : IsCommonQuantile r L₀ L₁ m) : r ∈ Icc (0 : ℝ) 1 :=
  ⟨(L₁.cdfLeft_nonneg m).trans h.1, h.2.1.trans (L₁.cdf_le_one m)⟩

/-- Exchanging the partners: a common quantile at the share `r` for `(L₀, L₁)` is a common
quantile at the share `1 - r` for `(L₁, L₀)`. -/
theorem IsCommonQuantile.swap {m : ℝ} (h : IsCommonQuantile r L₀ L₁ m) :
    IsCommonQuantile (1 - r) L₁ L₀ m :=
  ⟨h.2.2.1, h.2.2.2, by rw [sub_sub_cancel]; exact h.1, by rw [sub_sub_cancel]; exact h.2.1⟩

variable (L₀ L₁)

/-! ### The least point at which the distribution functions sum to one -/

/-- The points at which the two distribution functions sum to at least one. -/
def quantileSet : Set ℝ :=
  {t | 1 ≤ L₀.cdf t + L₁.cdf t}

/-- The least point `t` with `L₀.cdf t + L₁.cdf t ≥ 1`
(`one_le_cdf_add_cdf_quantilePoint`, `cdf_add_cdf_lt_one`). -/
noncomputable def quantilePoint : ℝ :=
  sInf (quantileSet L₀ L₁)

theorem quantileSet_nonempty : (quantileSet L₀ L₁).Nonempty :=
  ⟨max L₀.hi L₁.hi, by
    show 1 ≤ L₀.cdf _ + L₁.cdf _
    rw [L₀.cdf_of_hi_le (le_max_left _ _), L₁.cdf_of_hi_le (le_max_right _ _)]
    norm_num⟩

theorem bddBelow_quantileSet : BddBelow (quantileSet L₀ L₁) :=
  ⟨min L₀.lo L₁.lo, fun t ht => by
    by_contra h
    rw [not_le] at h
    have h0 := L₀.cdf_of_lt_lo (h.trans_le (min_le_left _ _))
    have h1 := L₁.cdf_of_lt_lo (h.trans_le (min_le_right _ _))
    have h2 : (1 : ℝ) ≤ L₀.cdf t + L₁.cdf t := ht
    rw [h0, h1] at h2
    norm_num at h2⟩

/-- Below the point the distribution functions sum to less than one. -/
theorem cdf_add_cdf_lt_one {s : ℝ} (hs : s < quantilePoint L₀ L₁) : L₀.cdf s + L₁.cdf s < 1 :=
  lt_of_not_ge fun h => absurd (csInf_le (bddBelow_quantileSet L₀ L₁) h) (not_le.2 hs)

/-- At the point the distribution functions sum to at least one.

Proof sketch.  Put `m := quantilePoint L₀ L₁` and `g t := L₀.cdf t + L₁.cdf t`.  For every
`t > m` there is `s` in `quantileSet L₀ L₁` with `s < t` (`exists_lt_of_csInf_lt` with
`quantileSet_nonempty`), so `1 ≤ g s ≤ g t` by `ValueLaw.monotone_cdf`.  The function `g` is
right continuous at `m` (`ValueLaw.continuousWithinAt_cdf_Ici` for both laws, `.add`; restrict
to `Ioi m` with `ContinuousWithinAt.mono` and `Ioi_subset_Ici_self`), so `g` tends to `g m`
along `𝓝[>] m`, a nontrivial filter.  Conclude with `ge_of_tendsto` and
`eventually_nhdsWithin_of_forall` (or `self_mem_nhdsWithin`). -/
theorem one_le_cdf_add_cdf_quantilePoint :
    1 ≤ L₀.cdf (quantilePoint L₀ L₁) + L₁.cdf (quantilePoint L₀ L₁) := by
  set m := quantilePoint L₀ L₁
  have hc : ContinuousWithinAt (fun t => L₀.cdf t + L₁.cdf t) (Ioi m) m :=
    ((L₀.continuousWithinAt_cdf_Ici m).add (L₁.continuousWithinAt_cdf_Ici m)).mono
      Ioi_subset_Ici_self
  refine ge_of_tendsto hc.tendsto (eventually_nhdsWithin_of_forall fun t (ht : m < t) => ?_)
  obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt (quantileSet_nonempty L₀ L₁) ht
  have hs' : 1 ≤ L₀.cdf s + L₁.cdf s := hs
  linarith [L₀.monotone_cdf hst.le, L₁.monotone_cdf hst.le]

/-- The left limits of the distribution functions at the point sum to at most one.

Proof sketch.  Put `m := quantilePoint L₀ L₁`.  By `ValueLaw.tendsto_cdf_nhdsLT` for both laws
(`Filter.Tendsto.add`), `t ↦ L₀.cdf t + L₁.cdf t` tends to `L₀.cdfLeft m + L₁.cdfLeft m` along
`𝓝[<] m`, a nontrivial filter.  For every `t < m` the sum is `< 1` by `cdf_add_cdf_lt_one`.
Conclude with `le_of_tendsto` and `eventually_nhdsWithin_of_forall`. -/
theorem cdfLeft_add_cdfLeft_quantilePoint_le_one :
    L₀.cdfLeft (quantilePoint L₀ L₁) + L₁.cdfLeft (quantilePoint L₀ L₁) ≤ 1 := by
  exact le_of_tendsto ((L₀.tendsto_cdf_nhdsLT _).add (L₁.tendsto_cdf_nhdsLT _))
    (eventually_nhdsWithin_of_forall fun t (ht : t < quantilePoint L₀ L₁) =>
      (cdf_add_cdf_lt_one L₀ L₁ ht).le)

/-- The point does not depend on the order of the two laws. -/
theorem quantilePoint_comm : quantilePoint L₁ L₀ = quantilePoint L₀ L₁ := by
  unfold quantilePoint quantileSet
  simp only [add_comm]

/-! ### The interval of common-quantile shares -/

/-- The smallest share at which `quantilePoint L₀ L₁` is a common quantile:
`max (P(v₁ < m)) (1 - P(v₀ ≤ m))`. -/
noncomputable def shareLo : ℝ :=
  max (L₁.cdfLeft (quantilePoint L₀ L₁)) (1 - L₀.cdf (quantilePoint L₀ L₁))

/-- The largest share at which `quantilePoint L₀ L₁` is a common quantile:
`min (P(v₁ ≤ m)) (1 - P(v₀ < m))`. -/
noncomputable def shareHi : ℝ :=
  min (L₁.cdf (quantilePoint L₀ L₁)) (1 - L₀.cdfLeft (quantilePoint L₀ L₁))

/-- The interval of common-quantile shares is nonempty. -/
theorem shareLo_le_shareHi : shareLo L₀ L₁ ≤ shareHi L₀ L₁ := by
  have h1 := one_le_cdf_add_cdf_quantilePoint L₀ L₁
  have h2 := cdfLeft_add_cdfLeft_quantilePoint_le_one L₀ L₁
  have h3 := L₀.cdfLeft_le_cdf (quantilePoint L₀ L₁)
  have h4 := L₁.cdfLeft_le_cdf (quantilePoint L₀ L₁)
  exact max_le (le_min h4 (by linarith)) (le_min (by linarith) (by linarith))

theorem shareLo_nonneg : 0 ≤ shareLo L₀ L₁ :=
  (L₁.cdfLeft_nonneg _).trans (le_max_left _ _)

theorem shareHi_le_one : shareHi L₀ L₁ ≤ 1 :=
  (min_le_left _ _).trans (L₁.cdf_le_one _)

/-- The interval of common-quantile shares lies in `[0, 1]`. -/
theorem Icc_share_subset : Icc (shareLo L₀ L₁) (shareHi L₀ L₁) ⊆ Icc (0 : ℝ) 1 :=
  Icc_subset_Icc (shareLo_nonneg L₀ L₁) (shareHi_le_one L₀ L₁)

theorem nonempty_Icc_share : (Icc (shareLo L₀ L₁) (shareHi L₀ L₁)).Nonempty :=
  nonempty_Icc.2 (shareLo_le_shareHi L₀ L₁)

variable {L₀ L₁} in
/-- The shares between `shareLo` and `shareHi` are exactly the shares at which the point
`quantilePoint L₀ L₁` is a common quantile. -/
theorem isCommonQuantile_quantilePoint_iff {r : ℝ} :
    IsCommonQuantile r L₀ L₁ (quantilePoint L₀ L₁) ↔
      r ∈ Icc (shareLo L₀ L₁) (shareHi L₀ L₁) := by
  simp only [IsCommonQuantile, shareLo, shareHi, mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨h1, h3, by linarith, by linarith⟩

/-- Every pair of laws has a common quantile at some share. -/
theorem exists_isCommonQuantile : ∃ m r : ℝ, IsCommonQuantile r L₀ L₁ m :=
  ⟨quantilePoint L₀ L₁, shareLo L₀ L₁,
    isCommonQuantile_quantilePoint_iff.2 ⟨le_rfl, shareLo_le_shareHi L₀ L₁⟩⟩

/-- Without atoms the interval of common-quantile shares is a single share. -/
theorem shareLo_eq_shareHi [NoAtoms L₀.law] [NoAtoms L₁.law] :
    shareLo L₀ L₁ = shareHi L₀ L₁ := by
  have h1 := one_le_cdf_add_cdf_quantilePoint L₀ L₁
  have h2 := cdfLeft_add_cdfLeft_quantilePoint_le_one L₀ L₁
  rw [L₀.cdfLeft_eq_cdf, L₁.cdfLeft_eq_cdf] at h2
  unfold shareLo shareHi
  rw [L₀.cdfLeft_eq_cdf, L₁.cdfLeft_eq_cdf]
  have h : L₁.cdf (quantilePoint L₀ L₁) = 1 - L₀.cdf (quantilePoint L₀ L₁) := by linarith
  rw [h, max_self, min_self]

/-- Sanity check: when the two distribution functions are continuous and equal to `r` and
`1 - r` at `m`, the point `m` is a common quantile at the share `r` (the hypothesis of
`TwoPartner.secondBest_eq_firstBest_of_cdf_eq`). -/
example [NoAtoms L₀.law] [NoAtoms L₁.law] {m : ℝ} (h₁ : L₁.cdf m = r) (h₀ : L₀.cdf m = 1 - r) :
    IsCommonQuantile r L₀ L₁ m :=
  ⟨by rw [L₁.cdfLeft_eq_cdf, h₁], h₁.ge, by rw [L₀.cdfLeft_eq_cdf, h₀], h₀.ge⟩

end LawTwoPartner

end Auctions
