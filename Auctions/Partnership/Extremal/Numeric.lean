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
bound of `Auctions.Partnership.Extremal.Main` at the share `1 / 2` is at most `0.968582`:

`LawTwoPartner.rho (1 / 2) ≤ 968582 / 1000000` (`Extremal.rho_half_le`).

The upper bound `UB (1 / 2) x₀ k₀ = 125 / 312` is a rational number.  The first best
`FB (1 / 2) x₀ k₀` contains `(1 - x₀) ^ (12 / 13)` and the incomplete beta integral
`betaInt x₀ k₀`, which are bounded by rational numbers: `(1 - x₀) ^ (12 / 13) ≤ 0.89430329`
(a comparison of thirteenth powers), `1.11253147 ≤ 4 ^ (1 / 13)`, and
`0.8757657 ≤ betaInt x₀ k₀` by the truncated series of
`Auctions.Partnership.Extremal.Series` with seventeen terms, evaluated at the rational lower
bound `0.7720333` of `1 - 2 * x₀`.  All comparisons are between rational numbers; no
floating-point evaluation is used.  (The value of `UB (1 / 2) x₀ k₀ / FB (1 / 2) x₀ k₀` is
`0.96858144…`.)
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
  have h : k₀ = ((13 : ℕ) : ℝ)⁻¹ := by norm_num [k₀]
  rw [h, x₀]
  exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)

/-- `x₀ ^ (1 - k₀) = (11 / 13) ^ 12`.

Proof sketch.  `Real.rpow_sub x₀_pos`, `Real.rpow_one`, `x₀_rpow_k₀`: the value is
`x₀ / (11 / 13)`; unfold `x₀` and `norm_num` (or `field_simp`, `ring`). -/
theorem x₀_rpow_one_sub : x₀ ^ (1 - k₀) = (11 / 13) ^ 12 := by
  rw [Real.rpow_sub x₀_pos, Real.rpow_one, x₀_rpow_k₀, x₀]
  norm_num

/-- `(1 - x₀) ^ (1 - k₀) ≤ 0.89430329`.

Proof sketch.  With `s = 89430329 / 100000000`, it suffices that
`((1 - x₀) ^ (1 - k₀)) ^ (13 : ℕ) ≤ s ^ 13` (`pow_le_pow_left₀` in the contrapositive form
`le_of_pow_le_pow_left₀ (by norm_num : (13 : ℕ) ≠ 0)`, both sides nonnegative).  The left side
is `(1 - x₀) ^ 12`: `← Real.rpow_natCast`, `← Real.rpow_mul` (`0 ≤ 1 - x₀`),
`(1 - 1 / 13) * 13 = 12`, `Real.rpow_natCast`.  The inequality `(1 - x₀) ^ 12 ≤ s ^ 13` between
rational numbers is closed by `norm_num` after unfolding `x₀`. -/
theorem one_sub_x₀_rpow_le : (1 - x₀) ^ (1 - k₀) ≤ 89430329 / 100000000 := by
  have h0 : (0 : ℝ) ≤ 1 - x₀ := by linarith [x₀_lt_half]
  have h13 : ((1 - x₀) ^ (1 - k₀)) ^ (13 : ℕ) = (1 - x₀) ^ (12 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.rpow_natCast]
    norm_num [k₀]
  refine le_of_pow_le_pow_left₀ (by norm_num : (13 : ℕ) ≠ 0) (by norm_num) ?_
  rw [h13, x₀]
  norm_num

/-- `1.11253147 ≤ 4 ^ k₀`.

Proof sketch.  With `r = 111253147 / 100000000`, `r ^ 13 ≤ 4` by `norm_num`, and
`(4 ^ k₀) ^ (13 : ℕ) = 4` (`← Real.rpow_natCast`, `← Real.rpow_mul`, `norm_num`,
`Real.rpow_one`); conclude with `le_of_pow_le_pow_left₀`. -/
theorem le_four_rpow_k₀ : (111253147 / 100000000 : ℝ) ≤ 4 ^ k₀ := by
  have h13 : ((4 : ℝ) ^ k₀) ^ (13 : ℕ) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [k₀]
  refine le_of_pow_le_pow_left₀ (by norm_num : (13 : ℕ) ≠ 0)
    (Real.rpow_nonneg (by norm_num) _) ?_
  rw [h13]
  norm_num

/-- `UB (1 / 2) x₀ k₀ = 125 / 312`.

Proof sketch.  Unfold `UB`, rewrite with `x₀_rpow_k₀`, unfold `k₀`, `norm_num`. -/
theorem UB_half : UB (1 / 2) x₀ k₀ = 125 / 312 := by
  rw [UB, x₀_rpow_k₀, k₀]
  norm_num

/-- `0.7720333 ≤ 1 - 2 * x₀`. -/
theorem le_one_sub_two_mul_x₀ : (7720333 / 10000000 : ℝ) ≤ 1 - 2 * x₀ := by
  unfold x₀
  norm_num

/-- The truncated series with seventeen terms at `0.7720333`, times `1.11253147`, is at least
`0.8757657`: an inequality between rational numbers.  (Sixteen terms, `Finset.range 16`, also
suffice; fifteen do not.) -/
theorem series_ge :
    (8757657 / 10000000 : ℝ) ≤ 111253147 / 100000000 * ∑ j ∈ Finset.range 17,
      binomCoeff k₀ j * (7720333 / 10000000) ^ (2 * j + 1) / (2 * j + 1) := by
  unfold binomCoeff k₀
  simp only [Finset.sum_range_succ, Finset.prod_range_succ, Finset.sum_range_zero,
    Finset.prod_range_zero]
  norm_num

/-- `0.8757657 ≤ betaInt x₀ k₀`.

The lower bound `betaInt_ge` with `N = 16` (seventeen terms), the monotonicity
`sum_binomCoeff_odd_mono` of the truncated series in `1 - 2 * x₀ ≥ 0.7720333`
(`le_one_sub_two_mul_x₀`), the bound `le_four_rpow_k₀` and the rational inequality
`series_ge`. -/
theorem betaInt_x₀_ge : (8757657 / 10000000 : ℝ) ≤ betaInt x₀ k₀ := by
  have hk : (0 : ℝ) ≤ k₀ := by norm_num [k₀]
  have h1 := betaInt_ge x₀_pos x₀_lt_half hk 16
  have h2 := sum_binomCoeff_odd_mono hk (by norm_num) le_one_sub_two_mul_x₀ 16
  have hS : 0 ≤ ∑ j ∈ Finset.range (16 + 1),
      binomCoeff k₀ j * (7720333 / 10000000 : ℝ) ^ (2 * j + 1) / (2 * j + 1) :=
    Finset.sum_nonneg fun j _ =>
      div_nonneg (mul_nonneg (binomCoeff_nonneg hk j) (by positivity)) (by positivity)
  have h4 : (0 : ℝ) ≤ 4 ^ k₀ := Real.rpow_nonneg (by norm_num) _
  exact series_ge.trans ((mul_le_mul_of_nonneg_right le_four_rpow_k₀ hS).trans
    ((mul_le_mul_of_nonneg_left h2 h4).trans h1))

/-- `0.41363675 ≤ FB (1 / 2) x₀ k₀`.

Proof sketch.  Unfold `FB`, `meanGap`, `buyerMean`, `revGains`; rewrite `x₀ ^ k₀` and
`x₀ ^ (1 - k₀)` with `x₀_rpow_k₀`, `x₀_rpow_one_sub`.  The remaining irrational quantities enter
monotonically: `(1 - x₀) ^ (1 - k₀)` with the negative coefficient
`-2 * (11 / 13) / (1 - k₀)` (use `one_sub_x₀_rpow_le`), and `betaInt x₀ k₀` with the positive
coefficient `(11 / 13) ^ 2` (use `betaInt_x₀_ge`).  After these two substitutions
(`have`, then `nlinarith`/`linarith` with the products stated explicitly) the claim is an
inequality between rational numbers: unfold `x₀`, `k₀`, `norm_num`. -/
theorem FB_half_ge : (41363675 / 100000000 : ℝ) ≤ FB (1 / 2) x₀ k₀ := by
  have hP := one_sub_x₀_rpow_le
  have hB := betaInt_x₀_ge
  unfold FB meanGap buyerMean revGains
  rw [x₀_rpow_k₀, x₀_rpow_one_sub]
  generalize (1 - x₀) ^ (1 - k₀) = P at hP ⊢
  generalize betaInt x₀ k₀ = B at hB ⊢
  rw [x₀, k₀]
  norm_num
  linarith

/-- **Headline.**  With equal shares, the worst-case ratio of second-best to first-best gains
over all pairs of value laws is at most `0.968582`. -/
theorem rho_half_le : LawTwoPartner.rho (1 / 2) ≤ 968582 / 1000000 := by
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
`2 * √2 - 2 ≤ rho (1 / 2) ≤ 0.968582 < 0.9686`. -/
example :
    2 * √2 - 2 ≤ LawTwoPartner.rho (1 / 2) ∧ LawTwoPartner.rho (1 / 2) ≤ 968582 / 1000000 ∧
      (968582 / 1000000 : ℝ) < 9686 / 10000 :=
  ⟨LawTwoPartner.sqrt_two_le_rho_half, rho_half_le, by norm_num⟩

end Extremal

end Auctions
