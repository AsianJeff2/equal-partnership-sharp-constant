/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Main
import Auctions.Partnership.Extremal.Series

/-!
# A numerical bound at equal shares

At the parameters `x₀ = (11 / 13) ^ 13` and `k₀ = 1 / 13` (so that `x₀ ^ k₀ = 11 / 13`), the
bound of `Auctions.Partnership.Extremal.Main` at the share `1 / 2` is at most `0.96859`:

`LawTwoPartner.rho (1 / 2) ≤ 96859 / 100000` (`Extremal.rho_half_le`).

The upper bound `UB (1 / 2) x₀ k₀ = 125 / 312` is a rational number.  The first best
`FB (1 / 2) x₀ k₀` contains `(1 - x₀) ^ (12 / 13)` and the incomplete beta integral
`betaInt x₀ k₀`, which are bounded by rational numbers: `(1 - x₀) ^ (12 / 13) ≤ 0.8943033`
(a comparison of thirteenth powers), `1.1125314 ≤ 4 ^ (1 / 13)`, and
`0.875765 ≤ betaInt x₀ k₀` by the truncated series of
`Auctions.Partnership.Extremal.Series`.  All comparisons are between rational numbers; no
floating-point evaluation is used.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

/-- The parameter `x₀ = (11 / 13) ^ 13 ≈ 0.11398`. -/
noncomputable def x₀ : ℝ := (11 / 13) ^ 13

/-- The parameter `k₀ = 1 / 13`. -/
noncomputable def k₀ : ℝ := 1 / 13

theorem x₀_pos : 0 < x₀ := by
  unfold x₀
  positivity

theorem x₀_lt_half : x₀ < 1 / 2 := by
  unfold x₀
  norm_num

/-- `x₀ ^ k₀ = 11 / 13`.

Proof sketch.  `Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 11 / 13) (by norm_num :
(13 : ℕ) ≠ 0)` after writing `k₀ = ((13 : ℕ) : ℝ)⁻¹` (`one_div`, `Nat.cast_ofNat`). -/
theorem x₀_rpow_k₀ : x₀ ^ k₀ = 11 / 13 := by
  sorry

/-- `x₀ ^ (1 - k₀) = (11 / 13) ^ 12`.

Proof sketch.  `Real.rpow_sub x₀_pos`, `Real.rpow_one`, `x₀_rpow_k₀`: the value is
`x₀ / (11 / 13)`; unfold `x₀` and `norm_num` (or `field_simp`, `ring`). -/
theorem x₀_rpow_one_sub : x₀ ^ (1 - k₀) = (11 / 13) ^ 12 := by
  sorry

/-- `(1 - x₀) ^ (1 - k₀) ≤ 0.8943033`.

Proof sketch.  With `s = 8943033 / 10000000`, it suffices that
`((1 - x₀) ^ (1 - k₀)) ^ (13 : ℕ) ≤ s ^ 13` (`pow_le_pow_left₀` in the contrapositive form
`le_of_pow_le_pow_left₀ (by norm_num : (13 : ℕ) ≠ 0)`, both sides nonnegative).  The left side
is `(1 - x₀) ^ 12`: `← Real.rpow_natCast`, `← Real.rpow_mul` (`0 ≤ 1 - x₀`),
`(1 - 1 / 13) * 13 = 12`, `Real.rpow_natCast`.  The inequality `(1 - x₀) ^ 12 ≤ s ^ 13` between
rational numbers is closed by `norm_num` after unfolding `x₀`. -/
theorem one_sub_x₀_rpow_le : (1 - x₀) ^ (1 - k₀) ≤ 8943033 / 10000000 := by
  sorry

/-- `1.1125314 ≤ 4 ^ k₀`.

Proof sketch.  With `r = 11125314 / 10000000`, `r ^ 13 ≤ 4` by `norm_num`, and
`(4 ^ k₀) ^ (13 : ℕ) = 4` (`← Real.rpow_natCast`, `← Real.rpow_mul`, `norm_num`,
`Real.rpow_one`); conclude with `le_of_pow_le_pow_left₀`. -/
theorem le_four_rpow_k₀ : (11125314 / 10000000 : ℝ) ≤ 4 ^ k₀ := by
  sorry

/-- `UB (1 / 2) x₀ k₀ = 125 / 312`.

Proof sketch.  Unfold `UB`, rewrite with `x₀_rpow_k₀`, unfold `k₀`, `norm_num`. -/
theorem UB_half : UB (1 / 2) x₀ k₀ = 125 / 312 := by
  sorry

/-- `0.875765 ≤ betaInt x₀ k₀`.

Proof sketch.  `betaInt_ge x₀_pos x₀_lt_half (by norm_num [k₀]) 14` bounds the integral below by
`4 ^ k₀ * ∑ j ∈ Finset.range 15, binomCoeff k₀ j * (1 - 2 * x₀) ^ (2 * j + 1) / (2 * j + 1)`.
All terms are nonnegative and increasing in `1 - 2 * x₀`, and `7720333 / 10000000 ≤ 1 - 2 * x₀`
(`norm_num [x₀]`), so the sum is at least the same sum at `7720333 / 10000000`
(`Finset.sum_le_sum`, `pow_le_pow_left₀`, `binomCoeff_nonneg`); with `le_four_rpow_k₀` it remains
to check `875765 / 1000000 ≤ 11125314 / 10000000 * ∑ ...` for rational numbers:
`simp only [Finset.sum_range_succ, binomCoeff, Finset.prod_range_succ, k₀]` and `norm_num`.
(Twelve terms, `Finset.range 13`, already suffice.) -/
theorem betaInt_x₀_ge : (875765 / 1000000 : ℝ) ≤ betaInt x₀ k₀ := by
  sorry

/-- `0.413634 ≤ FB (1 / 2) x₀ k₀`.

Proof sketch.  Unfold `FB`, `meanGap`, `buyerMean`, `revGains`; rewrite `x₀ ^ k₀` and
`x₀ ^ (1 - k₀)` with `x₀_rpow_k₀`, `x₀_rpow_one_sub`.  The remaining irrational quantities enter
monotonically: `(1 - x₀) ^ (1 - k₀)` with the negative coefficient
`-2 * (11 / 13) / (1 - k₀)` (use `one_sub_x₀_rpow_le`), and `betaInt x₀ k₀` with the positive
coefficient `(11 / 13) ^ 2` (use `betaInt_x₀_ge`).  After these two substitutions
(`have`, then `nlinarith`/`linarith` with the products stated explicitly) the claim is an
inequality between rational numbers: unfold `x₀`, `k₀`, `norm_num`. -/
theorem FB_half_ge : (413634 / 1000000 : ℝ) ≤ FB (1 / 2) x₀ k₀ := by
  sorry

/-- **Headline.**  With equal shares, the worst-case ratio of second-best to first-best gains
over all pairs of value laws is at most `0.96859`. -/
theorem rho_half_le : LawTwoPartner.rho (1 / 2) ≤ 96859 / 100000 := by
  have h := rho_le_UB_div_FB (q := 1 / 2) (x := x₀) (k := k₀) ⟨by norm_num, by norm_num⟩ x₀_pos
    x₀_lt_half (by norm_num [k₀]) (by norm_num [k₀])
  rw [UB_half] at h
  have hF := FB_half_ge
  have hpos : (0 : ℝ) < FB (1 / 2) x₀ k₀ := lt_of_lt_of_le (by norm_num) hF
  refine h.trans ?_
  rw [div_le_iff₀ hpos]
  nlinarith

/-- Sanity check: the bound is below `0.9686` and above the lower bound `2 * √2 - 2` of
`LawTwoPartner.sqrt_two_le_rho_half`, so that
`2 * √2 - 2 ≤ rho (1 / 2) ≤ 0.96859 < 0.9686`. -/
example :
    2 * √2 - 2 ≤ LawTwoPartner.rho (1 / 2) ∧ LawTwoPartner.rho (1 / 2) ≤ 96859 / 100000 ∧
      (96859 / 100000 : ℝ) < 9686 / 10000 :=
  ⟨LawTwoPartner.sqrt_two_le_rho_half, rho_half_le, by norm_num⟩

end Extremal

end Auctions
