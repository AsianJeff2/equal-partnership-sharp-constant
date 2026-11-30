/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Analysis.MonotonePairBound
import Auctions.Partnership.Law.EfficientShare
import Auctions.Partnership.Law.MedianSplitBudget
import Auctions.Partnership.Law.Ratio

/-!
# Equal shares: the second best is at least 7/8 of the first best, for arbitrary laws

For all value laws `L₀`, `L₁`,
`7/8 * firstBest (1/2) L₀ L₁ ≤ secondBest (1/2) L₀ L₁`, hence `7/8 ≤ rho (1/2)`.

Take medians `a` of `L₀` and `b` of `L₁`.  If `a = b` the efficient rule is feasible
(`secondBest_eq_firstBest_of_isCommonQuantile`).  If `a < b`, every median-split rule with cut
`m ∈ (a, b)` is feasible and has gains `firstBest - (J - K m) / 4`, so
`K m ≤ J - 4 * (firstBest - secondBest)` for every `m`; the scalar inequality
`MonotonePair.seven_mul_sub_eight_mul_le` then gives
`32 * (firstBest - secondBest) ≤ (b - a) + J`, and `(b - a) + J ≤ 4 * firstBest`.  If `b < a`
exchange the partners.

## Main statements

* `LawTwoPartner.firstBest_half_ge`, `LawTwoPartner.monotonePair_split`.
* `LawTwoPartner.seven_eighths_mul_firstBest_le_secondBest`,
  `LawTwoPartner.seven_eighths_le_rho_half`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace LawTwoPartner

variable {L₀ L₁ : ValueLaw} {a b : ℝ}

/-- For medians `a < b` of `L₀` and `L₁`, the first best at equal shares is at least
`((b - a) + J) / 4`.

Proof sketch.  `firstBest_half_eq_intervalIntegral` on
`[c, d] = [min L₀.lo L₁.lo, max L₀.hi L₁.hi]` (`law_Icc_min_max_left`, `law_Icc_min_max_right`).
The integrand `F * (1 - H) + H * (1 - F)` is nonnegative (`ValueLaw.cdf_nonneg`,
`ValueLaw.cdf_le_one`), and `c ≤ a < b ≤ d` (`IsMedian.mem_Icc`), so the integral over `c..d`
is at least the integral over `a..b` (`intervalIntegral.integral_add_adjacent_intervals` twice
and `intervalIntegral.integral_nonneg` on the two outer pieces).  On `a..b` the integrand is
`(1 + splitX L₀ z * splitY L₁ z) / 2` (`ring`), whose integral is `((b - a) + J) / 2`
(`intervalIntegral.integral_add`, `integral_const`, `intervalIntegral.integral_div`). -/
theorem firstBest_half_ge (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (hab : a < b) :
    ((b - a) + splitJ L₀ L₁ a b) / 4 ≤ firstBest (1 / 2) L₀ L₁ := by
  set g : ℝ → ℝ := fun z => L₀.cdf z * (1 - L₁.cdf z) + L₁.cdf z * (1 - L₀.cdf z) with hg
  have hFH : Monotone fun z => L₀.cdf z * L₁.cdf z := fun x y hxy =>
    mul_le_mul (L₀.monotone_cdf hxy) (L₁.monotone_cdf hxy) (L₁.cdf_nonneg x) (L₀.cdf_nonneg y)
  have hgi : ∀ u v : ℝ, IntervalIntegrable g volume u v := by
    intro u v
    have e : g = fun z => L₀.cdf z + L₁.cdf z - 2 * (L₀.cdf z * L₁.cdf z) := by
      funext z
      simp only [hg]
      ring
    rw [e]
    exact ((L₀.monotone_cdf.intervalIntegrable).add (L₁.monotone_cdf.intervalIntegrable)).sub
      (hFH.intervalIntegrable.const_mul 2)
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    have := L₀.cdf_nonneg z
    have := L₀.cdf_le_one z
    have := L₁.cdf_nonneg z
    have := L₁.cdf_le_one z
    simp only [hg]
    nlinarith
  have hfb := firstBest_half_eq_intervalIntegral L₀ L₁ (law_Icc_min_max_left L₀ L₁)
    (law_Icc_min_max_right L₀ L₁)
  rw [← hg] at hfb
  set c := min L₀.lo L₁.lo
  set d := max L₀.hi L₁.hi
  have hca : c ≤ a := (min_le_left _ _).trans h₀.mem_Icc.1
  have hbd : b ≤ d := h₁.mem_Icc.2.trans (le_max_right _ _)
  have hab' : a ≤ b := hab.le
  have hsplit : (∫ z in c..d, g z) =
      (∫ z in c..a, g z) + (∫ z in a..b, g z) + ∫ z in b..d, g z := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hgi c a) (hgi a b),
      intervalIntegral.integral_add_adjacent_intervals (hgi c b) (hgi b d)]
  have h1 : 0 ≤ ∫ z in c..a, g z := intervalIntegral.integral_nonneg hca fun z _ => hg0 z
  have h3 : 0 ≤ ∫ z in a..b, g z := intervalIntegral.integral_nonneg hab' fun z _ => hg0 z
  have h2 : 0 ≤ ∫ z in b..d, g z := intervalIntegral.integral_nonneg hbd fun z _ => hg0 z
  have hJ : splitJ L₀ L₁ a b = 2 * (∫ z in a..b, g z) - (b - a) := by
    have e : (fun z => splitX L₀ z * splitY L₁ z) = fun z => 2 * g z - 1 := by
      funext z
      simp only [splitX, splitY, hg]
      ring
    unfold splitJ
    rw [e, intervalIntegral.integral_sub ((hgi a b).const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  rw [hfb, hsplit, hJ]
  linarith

/-- For medians `a < b` of `L₀` and `L₁`, the functions `X = 2 * F - 1` and `Y = 1 - 2 * H` on
`(a, b)` with the bound `J - 4 * (firstBest - secondBest)` form a `MonotonePair`.

Proof sketch.  `mono`: `L₀.monotone_cdf` (`fun _ _ h => by unfold splitX; linarith [...]`);
`anti` likewise.  `X_mem`: for `a < z`, `1/2 ≤ L₀.cdf z ≤ 1` (`h₀.half_le_cdf`,
`L₀.cdf_le_one`); `Y_mem`: for `z < b`, `0 ≤ L₁.cdf z ≤ 1/2` (`L₁.cdf_nonneg`,
`h₁.cdf_le_half`).  `bound`: the left side is `splitK L₀ L₁ a b z` by definition, and
`firstBest_sub_le_secondBest z h₀ h₁ hz.1 hz.2` rearranges to the claim (`linarith`). -/
theorem monotonePair_split (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (hab : a < b) :
    MonotonePair a b (splitX L₀) (splitY L₁)
      (splitJ L₀ L₁ a b - 4 * (firstBest (1 / 2) L₀ L₁ - secondBest (1 / 2) L₀ L₁)) where
  lt := hab
  mono := fun x y hxy => by
    have := L₀.monotone_cdf hxy
    unfold splitX
    linarith
  anti := fun x y hxy => by
    have := L₁.monotone_cdf hxy
    unfold splitY
    linarith
  X_mem := fun z hz => by
    have h1 := h₀.half_le_cdf hz.1.le
    have h2 := L₀.cdf_le_one z
    unfold splitX
    constructor <;> linarith
  Y_mem := fun z hz => by
    have h1 := h₁.cdf_le_half hz.2
    have h2 := L₁.cdf_nonneg z
    unfold splitY
    constructor <;> linarith
  bound := fun z hz => by
    have h := firstBest_sub_le_secondBest h₀ h₁ hz.1 hz.2
    have hK : splitK L₀ L₁ a b z =
        splitY L₁ z * (∫ u in a..z, splitX L₀ u) + splitX L₀ z * ∫ u in z..b, splitY L₁ u := rfl
    rw [← hK]
    linarith

/-- The bound `7/8` when partner `0` has a median strictly below a median of partner `1`. -/
theorem seven_eighths_of_lt (h₀ : L₀.IsMedian a) (h₁ : L₁.IsMedian b) (hab : a < b) :
    7 / 8 * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁ := by
  have h : 7 * splitJ L₀ L₁ a b -
      8 * (splitJ L₀ L₁ a b - 4 * (firstBest (1 / 2) L₀ L₁ - secondBest (1 / 2) L₀ L₁)) ≤
        b - a :=
    (monotonePair_split h₀ h₁ hab).seven_mul_sub_eight_mul_le
  have h2 := firstBest_half_ge h₀ h₁ hab
  linarith

variable (L₀ L₁)

/-- **Headline.**  With equal shares and arbitrary value laws (each law carried by a bounded
interval; the incentive and participation constraints are imposed at every value of each
interval), the second-best gains of dissolving the partnership are at least `7/8` of the
first-best gains.

Proof sketch.  `L₀.exists_isMedian`, `L₁.exists_isMedian` give medians `a`, `b`;
`lt_trichotomy a b`.  If `a < b`: `seven_eighths_of_lt`.  If `a = b`:
`secondBest_eq_firstBest_of_isCommonQuantile (h₀.isCommonQuantile h₁)` and
`firstBest_nonneg` (`linarith`).  If `b < a`: `seven_eighths_of_lt h₁ h₀` for the pair
`(L₁, L₀)`, transported with `secondBest_relabel` and `firstBest_relabel` at `r = 1/2`
(`1 - 1/2 = 1/2` by `norm_num`). -/
theorem seven_eighths_mul_firstBest_le_secondBest :
    7 / 8 * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁ := by
  obtain ⟨a, h₀⟩ := L₀.exists_isMedian
  obtain ⟨b, h₁⟩ := L₁.exists_isMedian
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact seven_eighths_of_lt h₀ h₁ hab
  · rw [secondBest_eq_firstBest_of_isCommonQuantile (h₀.isCommonQuantile h₁)]
    have := firstBest_nonneg (r := 1 / 2) (L₀ := L₀) (L₁ := L₁) ⟨by norm_num, by norm_num⟩
    linarith
  · have h := seven_eighths_of_lt h₁ h₀ hba
    have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hs := secondBest_relabel (r := 1 / 2) (L₀ := L₀) (L₁ := L₁)
    have hf := firstBest_relabel (r := 1 / 2) (L₀ := L₀) (L₁ := L₁)
    rw [e] at hs hf
    rw [← hs, ← hf]
    exact h

/-- **Headline.**  With equal shares the worst-case ratio of second-best to first-best gains
over all pairs of value laws is at least `7/8`. -/
theorem seven_eighths_le_rho_half : 7 / 8 ≤ rho (1 / 2) :=
  le_rho fun L₀ L₁ => seven_eighths_mul_firstBest_le_secondBest L₀ L₁

/-- Sanity check: the bound `7/8` is larger than the bound `2 * √2 - 2` of
`sqrt_two_le_rho_half`. -/
example : 2 * √2 - 2 < (7 / 8 : ℝ) := by
  have h : √2 < 23 / 16 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end LawTwoPartner

end Auctions
