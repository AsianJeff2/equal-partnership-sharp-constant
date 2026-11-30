/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Law.EfficientShare
import Auctions.Partnership.Law.Mixing
import Auctions.Partnership.Law.PostedPrice
import Auctions.Partnership.UniformBound

/-!
# A uniform lower bound for two-person partnerships with arbitrary value laws

For every share `r ∈ [0, 1]` of partner `0` and every pair of value laws (atoms allowed), with
`R = max r (1 - r)`:
`2 * √(1 - R) / (1 + √(1 - R)) * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁`.

The proof is that of `Auctions.Partnership.UniformBound`.  Take a share `q` with a common
quantile `m` (`LawTwoPartner.exists_isCommonQuantile`); there the second best is the first best.
If `q ≤ r`, concavity of the second best between the shares `q` and `1` and the posted price `m`
at the share `1`, `(1 - q) * firstBest 1 ≤ secondBest 1`, give the bound with the constant
`TwoPartner.lowerRatio r`, by the inequality between real numbers
`TwoPartner.lowerRatio_mul_le_of_interp`.  If `r ≤ q`, exchange the partners.  No lower bound
for bilateral trade is used.

## Main statements

* `LawTwoPartner.lowerRatio_mul_firstBest_le_secondBest`.
* `LawTwoPartner.sqrt_two_mul_firstBest_le_secondBest`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

open TwoPartner (lowerRatio lowerRatio_le_one lowerRatio_anti lowerRatio_half
  lowerRatio_mul_le_of_interp)

variable {r : ℝ} {L₀ L₁ : ValueLaw}

/-- The bound on one side of a common-quantile share: if `m` is a common quantile at the share
`q` and `q ≤ r ≤ 1`, then `lowerRatio r * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁`. -/
theorem lowerRatio_mul_firstBest_le_secondBest_of_le {m q : ℝ}
    (hq : IsCommonQuantile q L₀ L₁ m) (hqr : q ≤ r) (hr : r ≤ 1) :
    lowerRatio r * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁ := by
  have hp : q ∈ Icc (0 : ℝ) 1 := hq.mem_Icc
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hqr, hr⟩
  rcases hqr.eq_or_lt with heq | hlt
  · rw [← heq, secondBest_eq_firstBest_of_isCommonQuantile hq]
    exact mul_le_of_le_one_left (firstBest_nonneg L₀ L₁ hp) (lowerRatio_le_one hp.1)
  · have hint := secondBest_interp L₀ L₁ hp ⟨zero_le_one, le_rfl⟩ hqr hr
    rw [secondBest_eq_firstBest_of_isCommonQuantile hq, firstBest_eq q] at hint
    rw [firstBest_eq r]
    have h1 := mul_firstBest_one_le_secondBest (r := 1) hq ⟨zero_le_one, le_rfl⟩
    rw [one_mul] at h1
    exact lowerRatio_mul_le_of_interp hr' hqr (hlt.trans_le hr)
      (firstBest_nonneg L₀ L₁ ⟨le_rfl, zero_le_one⟩)
      (firstBest_nonneg L₀ L₁ ⟨zero_le_one, le_rfl⟩) h1 hint

/-- The uniform bound with the constant written as `lowerRatio (max r (1 - r))`. -/
theorem lowerRatio_max_mul_firstBest_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) :
    lowerRatio (max r (1 - r)) * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁ := by
  obtain ⟨m, q, hq⟩ := exists_isCommonQuantile L₀ L₁
  have hFB := firstBest_nonneg L₀ L₁ hr
  rcases le_total q r with hqr | hrq
  · exact (mul_le_mul_of_nonneg_right (lowerRatio_anti (le_max_left _ _)) hFB).trans
      (lowerRatio_mul_firstBest_le_secondBest_of_le hq hqr hr.2)
  · have h := lowerRatio_mul_firstBest_le_secondBest_of_le (r := 1 - r) hq.swap (by linarith)
      (by linarith [hr.1])
    rw [firstBest_relabel, secondBest_relabel] at h
    exact (mul_le_mul_of_nonneg_right (lowerRatio_anti (le_max_right _ _)) hFB).trans h

/-- **Headline.**  For every share `r ∈ [0, 1]` of partner `0` and every pair of value laws
`L₀`, `L₁` (arbitrary probability laws on compact intervals, atoms allowed), with
`R = max r (1 - r)` the larger share, the second-best gains of dissolving the partnership are at
least `2 * √(1 - R) / (1 + √(1 - R))` times the first-best gains.  No lower bound for bilateral
trade is assumed. -/
theorem lowerRatio_mul_firstBest_le_secondBest (hr : r ∈ Icc (0 : ℝ) 1) :
    2 * √(1 - max r (1 - r)) / (1 + √(1 - max r (1 - r))) * firstBest r L₀ L₁ ≤
      secondBest r L₀ L₁ :=
  lowerRatio_max_mul_firstBest_le_secondBest hr

variable (L₀ L₁) in
/-- **Headline.**  With equal shares, for every pair of value laws `L₀`, `L₁` (atoms allowed),
the second-best gains of dissolving the partnership are at least `2 * √2 - 2` times the
first-best gains. -/
theorem sqrt_two_mul_firstBest_le_secondBest :
    (2 * √2 - 2) * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁ := by
  have h := lowerRatio_max_mul_firstBest_le_secondBest (L₀ := L₀) (L₁ := L₁) (r := 1 / 2)
    ⟨by norm_num, by norm_num⟩
  rwa [show max (1 / 2 : ℝ) (1 - 1 / 2) = 1 / 2 by norm_num, lowerRatio_half] at h

/-- Sanity check: at a common-quantile share the bound holds with the constant `1`. -/
example {m : ℝ} (hq : IsCommonQuantile r L₀ L₁ m) :
    1 * firstBest r L₀ L₁ ≤ secondBest r L₀ L₁ := by
  rw [one_mul, secondBest_eq_firstBest_of_isCommonQuantile hq]

end LawTwoPartner

end Auctions
