/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions

/-!
# The results summary, checked

This file restates, in the order of `RESULTS.md`, every theorem stated there, each proved by the
library theorem that `RESULTS.md` names (in the places marked *derived here*, by a few lines
combining the named library theorems). Run

    lake env lean Results.lean

after `lake build`: the file compiles only if every statement below is proved, and the
`#print axioms` lines at the end show that each depends only on `propext`, `Classical.choice`
and `Quot.sound`. `scripts/check.sh` runs it and fails on any other axiom.

Notation. A `ValueDistribution` is a law on a compact interval `[lo, hi]` with `lo < hi` and a
continuous density that is positive on the interval. In a two-person partnership partner `0`
owns the share `r` and partner `1` the share `1 - r`; their values are independent with laws
`D₀` and `D₁`. `TwoPartner.firstBest r D₀ D₁` is the expected gain
`E[max v₀ v₁ - (r v₀ + (1 - r) v₁)]` of giving the whole asset to the partner who values it most,
and `TwoPartner.secondBest r D₀ D₁` is the supremum of the expected gains over Bayesian incentive
compatible, interim individually rational, ex post budget balanced mechanisms. For bilateral
trade (seller `S`, buyer `B`) the benchmarks are `BilateralTrade.firstBest S B` and
`BilateralTrade.secondBest S B`.

Section (L) works with arbitrary laws. A `ValueLaw` is a probability measure on `ℝ` that gives
mass one to a compact interval `[lo, hi]`; no density is assumed, so atoms and gaps are allowed.
`LawTwoPartner.firstBest r L₀ L₁` and `LawTwoPartner.secondBest r L₀ L₁` are the benchmarks for
two partners with independent values of laws `L₀` and `L₁`; the incentive and participation
constraints are imposed at every valuation of the interval `[lo, hi]` of each law. The worst-case
ratio `LawTwoPartner.rho r` is the infimum of `secondBest r L₀ L₁ / firstBest r L₀ L₁` over all
pairs of value laws with `firstBest r L₀ L₁ > 0`.
-/

open Set

namespace Results

open Auctions

/-! ## (A) Partnership dissolution with ownership shares `r` and `1 - r` -/

section Partnership

variable {r : ℝ}

/-- (A1) The benchmarks. The first best is the share-weighted sum of the first bests of the two
bilateral trades (partner `0` selling to partner `1`, and the reverse).
`Auctions/Partnership/TwoPartner.lean`, `TwoPartner.firstBest_eq`. -/
theorem A1_firstBest_eq (r : ℝ) (D₀ D₁ : ValueDistribution) :
    TwoPartner.firstBest r D₀ D₁ =
      r * BilateralTrade.firstBest D₀ D₁ + (1 - r) * BilateralTrade.firstBest D₁ D₀ :=
  TwoPartner.firstBest_eq r D₀ D₁

/-- (A1) The second best never exceeds the first best.
`Auctions/Partnership/TwoPartner.lean`, `TwoPartner.secondBest_le_firstBest`. -/
theorem A1_secondBest_le_firstBest (hr : r ∈ Icc (0 : ℝ) 1) (D₀ D₁ : ValueDistribution) :
    TwoPartner.secondBest r D₀ D₁ ≤ TwoPartner.firstBest r D₀ D₁ :=
  TwoPartner.secondBest_le_firstBest (D₀ := D₀) (D₁ := D₁) hr

/-- (A1) At the shares `1` and `0` the partnership is bilateral trade.
`Auctions/Partnership/TwoLot.lean`, `TwoPartner.secondBest_one`. -/
theorem A1_secondBest_one (D₀ D₁ : ValueDistribution) :
    TwoPartner.secondBest 1 D₀ D₁ = BilateralTrade.secondBest D₀ D₁ :=
  TwoPartner.secondBest_one D₀ D₁

/-- `Auctions/Partnership/Relabel.lean`, `TwoPartner.secondBest_zero`. -/
theorem A1_secondBest_zero (D₀ D₁ : ValueDistribution) :
    TwoPartner.secondBest 0 D₀ D₁ = BilateralTrade.secondBest D₁ D₀ :=
  TwoPartner.secondBest_zero D₀ D₁

/-- (A2) The uniform lower bound. With `R = max r (1 - r)` the larger share, for every pair of
distributions the second best is at least `2 √(1 - R) / (1 + √(1 - R))` times the first best.
No result on bilateral trade is used.
`Auctions/Partnership/UniformBound.lean`, `TwoPartner.lowerRatio_mul_firstBest_le_secondBest`. -/
theorem A2_uniform_lower_bound (hr : r ∈ Icc (0 : ℝ) 1) (D₀ D₁ : ValueDistribution) :
    2 * √(1 - max r (1 - r)) / (1 + √(1 - max r (1 - r))) * TwoPartner.firstBest r D₀ D₁ ≤
      TwoPartner.secondBest r D₀ D₁ :=
  TwoPartner.lowerRatio_mul_firstBest_le_secondBest (D₀ := D₀) (D₁ := D₁) hr

/-- (A3) Equal shares: at least `2 √2 - 2 ≈ 0.828` of the first best, for every pair.
`Auctions/Partnership/UniformBound.lean`, `TwoPartner.sqrt_two_mul_firstBest_le_secondBest`. -/
theorem A3_equal_shares (D₀ D₁ : ValueDistribution) :
    (2 * √2 - 2) * TwoPartner.firstBest (1 / 2) D₀ D₁ ≤ TwoPartner.secondBest (1 / 2) D₀ D₁ :=
  TwoPartner.sqrt_two_mul_firstBest_le_secondBest D₀ D₁

/-- (A4) One half at every share, for every pair, with no regularity assumption.
`Auctions/Partnership/HalfEfficiency.lean`, `TwoPartner.half_firstBest_le_secondBest`. -/
theorem A4_half_every_share (hr : r ∈ Icc (0 : ℝ) 1) (D₀ D₁ : ValueDistribution) :
    TwoPartner.firstBest r D₀ D₁ / 2 ≤ TwoPartner.secondBest r D₀ D₁ :=
  TwoPartner.half_firstBest_le_secondBest (D₀ := D₀) (D₁ := D₁) hr

/-- (A5) The constant `1 / (2R)` when the larger share `R` is at least `3 / 4`.
`Auctions/Partnership/HalfEfficiency.lean`,
`TwoPartner.firstBest_div_two_mul_max_le_secondBest`. -/
theorem A5_one_div_two_R (hr : r ∈ Icc (0 : ℝ) 1) (hR : 3 / 4 ≤ max r (1 - r))
    (D₀ D₁ : ValueDistribution) :
    TwoPartner.firstBest r D₀ D₁ / (2 * max r (1 - r)) ≤ TwoPartner.secondBest r D₀ D₁ :=
  TwoPartner.firstBest_div_two_mul_max_le_secondBest (D₀ := D₀) (D₁ := D₁) hr hR

/-- (A6) Concavity: for every pair, the second best is a concave function of the share.
`Auctions/Partnership/Mixing.lean`, `TwoPartner.concaveOn_secondBest`. -/
theorem A6_concave (D₀ D₁ : ValueDistribution) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) fun r => TwoPartner.secondBest r D₀ D₁ :=
  TwoPartner.concaveOn_secondBest D₀ D₁

/-- (A6) Symmetry: exchanging the partners' names exchanges the shares.
`Auctions/Partnership/Relabel.lean`, `TwoPartner.secondBest_relabel`. -/
theorem A6_relabel (r : ℝ) (D₀ D₁ : ValueDistribution) :
    TwoPartner.secondBest (1 - r) D₁ D₀ = TwoPartner.secondBest r D₀ D₁ :=
  TwoPartner.secondBest_relabel r D₀ D₁

/-- (A7) The efficient share: for every pair there are a price `m` and a share `r` with
`F₁(m) = r` and `F₀(m) = 1 - r`, and at that share the second best equals the first best.
`Auctions/Partnership/EfficientShare.lean`, `TwoPartner.exists_efficientShare`. -/
theorem A7_efficient_share (D₀ D₁ : ValueDistribution) :
    ∃ m r : ℝ, r ∈ Icc (0 : ℝ) 1 ∧ D₁.cdf m = r ∧ D₀.cdf m = 1 - r ∧
      TwoPartner.secondBest r D₀ D₁ = TwoPartner.firstBest r D₀ D₁ :=
  TwoPartner.exists_efficientShare D₀ D₁

/-- (A8) *Derived here* from (A2) and (A5). At every interior share some constant strictly above
one half is guaranteed for all pairs: bilateral trade is the unique worst ownership structure
within the class. -/
theorem A8_interior_gt_half (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ c : ℝ, 1 / 2 < c ∧ ∀ D₀ D₁ : ValueDistribution,
      c * TwoPartner.firstBest r D₀ D₁ ≤ TwoPartner.secondBest r D₀ D₁ := by
  have hr' : r ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hr
  have hR1 : max r (1 - r) < 1 := max_lt hr.2 (by linarith [hr.1])
  have hR0 : 1 / 2 ≤ max r (1 - r) := by
    rcases le_total r (1 - r) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rcases le_or_gt (3 / 4) (max r (1 - r)) with hR | hR
  · refine ⟨1 / (2 * max r (1 - r)), ?_, fun D₀ D₁ => ?_⟩
    · rw [lt_div_iff₀ (by linarith)]
      linarith
    · have h := A5_one_div_two_R hr' hR D₀ D₁
      calc 1 / (2 * max r (1 - r)) * TwoPartner.firstBest r D₀ D₁
          = TwoPartner.firstBest r D₀ D₁ / (2 * max r (1 - r)) := by ring
        _ ≤ _ := h
  · refine ⟨2 / 3, by norm_num, fun D₀ D₁ => ?_⟩
    have hq : TwoPartner.lowerRatio (3 / 4) = 2 / 3 := by
      rw [TwoPartner.lowerRatio, show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    have hmono : 2 / 3 ≤ TwoPartner.lowerRatio (max r (1 - r)) :=
      hq ▸ TwoPartner.lowerRatio_anti hR.le
    have hFB := TwoPartner.firstBest_nonneg (D₀ := D₀) (D₁ := D₁) hr'
    have h : TwoPartner.lowerRatio (max r (1 - r)) * TwoPartner.firstBest r D₀ D₁ ≤
        TwoPartner.secondBest r D₀ D₁ :=
      A2_uniform_lower_bound hr' D₀ D₁
    exact (mul_le_mul_of_nonneg_right hmono hFB).trans h

/-- (A9) *Derived here* from (A1), (A4) and (B2). At the share `1` (bilateral trade, partner `0`
selling) one half is the largest constant guaranteed for all pairs in the class; by (A6) the same
holds at the share `0`. -/
theorem A9_isGreatest_share_one :
    IsGreatest {c : ℝ | ∀ D₀ D₁ : ValueDistribution,
      c * TwoPartner.firstBest 1 D₀ D₁ ≤ TwoPartner.secondBest 1 D₀ D₁} (1 / 2) := by
  refine ⟨fun D₀ D₁ => ?_, fun c hc => BilateralTrade.le_half_of_forall_mul_firstBest_le_secondBest
    fun S B => ?_⟩
  · have h := A4_half_every_share (r := 1) ⟨zero_le_one, le_rfl⟩ D₀ D₁
    linarith
  · have h := hc S B
    rw [A1_firstBest_eq, A1_secondBest_one] at h
    simpa using h

end Partnership

/-! ## (L) Partnership dissolution with arbitrary laws: the worst-case ratio -/

section Laws

variable {r : ℝ}

/-- (L1) **The worst case at equal shares, enclosed:** over all pairs of value laws (arbitrary
probability laws on compact intervals, atoms allowed), the worst-case ratio of second-best to
first-best gains at equal shares lies between `7/8` and `0.968582`. *Derived here* as the
conjunction of two library theorems:
`Auctions/Partnership/Law/SevenEighths.lean`, `LawTwoPartner.seven_eighths_le_rho_half`, and
`Auctions/Partnership/Extremal/Numeric.lean`, `Extremal.rho_half_le`. -/
theorem L1_rho_half_enclosure :
    7 / 8 ≤ LawTwoPartner.rho (1 / 2) ∧ LawTwoPartner.rho (1 / 2) ≤ 968582 / 1000000 :=
  ⟨LawTwoPartner.seven_eighths_le_rho_half, Extremal.rho_half_le⟩

/-- (L1) The lower half of (L1), pair by pair: at equal shares, for every pair of value laws, the
second best is at least `7/8` of the first best.
`Auctions/Partnership/Law/SevenEighths.lean`,
`LawTwoPartner.seven_eighths_mul_firstBest_le_secondBest`. -/
theorem L1_seven_eighths (L₀ L₁ : ValueLaw) :
    7 / 8 * LawTwoPartner.firstBest (1 / 2) L₀ L₁ ≤ LawTwoPartner.secondBest (1 / 2) L₀ L₁ :=
  LawTwoPartner.seven_eighths_mul_firstBest_le_secondBest L₀ L₁

/-- (L2) The uniform lower bound for arbitrary laws: with `R = max r (1 - r)`, the worst-case
ratio at every share `r` in `[0, 1]` is at least `2 √(1 - R) / (1 + √(1 - R))`
(`TwoPartner.lowerRatio R`).
`Auctions/Partnership/Law/Ratio.lean`, `LawTwoPartner.lowerRatio_le_rho`. -/
theorem L2_lowerRatio_le_rho (hr : r ∈ Icc (0 : ℝ) 1) :
    2 * √(1 - max r (1 - r)) / (1 + √(1 - max r (1 - r))) ≤ LawTwoPartner.rho r :=
  LawTwoPartner.lowerRatio_le_rho hr

/-- (L3) Symmetry: `rho (1 - r) = rho r` for every real `r`.
`Auctions/Partnership/Law/Ratio.lean`, `LawTwoPartner.rho_one_sub`. -/
theorem L3_rho_one_sub (r : ℝ) : LawTwoPartner.rho (1 - r) = LawTwoPartner.rho r :=
  LawTwoPartner.rho_one_sub r

/-- (L3) At every share in `[0, 1]` the worst-case ratio is at most `1`.
`Auctions/Partnership/Law/Ratio.lean`, `LawTwoPartner.rho_le_one`. -/
theorem L3_rho_le_one (hr : r ∈ Icc (0 : ℝ) 1) : LawTwoPartner.rho r ≤ 1 :=
  LawTwoPartner.rho_le_one hr

/-- (L4) Quasi-concavity: for `a`, `r'`, `r''` in `[0, 1]`,
`min (rho r') (rho r'') ≤ rho (a r' + (1 - a) r'')`.
`Auctions/Partnership/Law/Ratio.lean`, `LawTwoPartner.min_rho_le_rho_mix`. -/
theorem L4_quasiconcave {a r' r'' : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    (hr'' : r'' ∈ Icc (0 : ℝ) 1) :
    min (LawTwoPartner.rho r') (LawTwoPartner.rho r'') ≤
      LawTwoPartner.rho (a * r' + (1 - a) * r'') :=
  LawTwoPartner.min_rho_le_rho_mix ha hr' hr''

/-- (L5) The upper bound from the explicit family: at every share `q` in `[0, 1]` the worst-case
ratio is at most `Extremal.B q`, the infimum over the parameters `0 < x < 1/2`, `0 < k < 1` of
the bound `UB q x k / FB q x k` given by the family of pairs of laws with atoms.
`Auctions/Partnership/Extremal/Main.lean`, `Extremal.rho_le_B`. -/
theorem L5_rho_le_B {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) : LawTwoPartner.rho q ≤ Extremal.B q :=
  Extremal.rho_le_B hq

/-- (L6) **The worst-case ratio at equal shares:** `rho (1 / 2) = B (1 / 2)`. At equal shares the
upper bound (L5) of the explicit family is the value of the worst-case ratio over all pairs of
value laws. Here `B (1 / 2)` is the infimum over all parameters `0 < x < 1/2`, `0 < k < 1`; the
paper's `B(1/2)` is the infimum over the admissible parameters only, and that the two are equal
(the minimizing parameters are admissible) is proved in the paper, not in this library.
`Auctions/Partnership/Sharp/Main.lean`, `LawTwoPartner.rho_half_eq`. -/
theorem L6_rho_half_eq : LawTwoPartner.rho (1 / 2) = Extremal.B (1 / 2) :=
  LawTwoPartner.rho_half_eq

/-- (L6) Twelve digits of the worst-case ratio at equal shares:
`968579669716 / 10 ^ 12 ≤ rho (1 / 2) ≤ 968579669717 / 10 ^ 12`. This sharpens both bounds of
(L1).
`Auctions/Partnership/Sharp/Main.lean`, `LawTwoPartner.rho_half_enclosure`. -/
theorem L6_rho_half_enclosure :
    (968579669716 / 10 ^ 12 : ℝ) ≤ LawTwoPartner.rho (1 / 2) ∧
      LawTwoPartner.rho (1 / 2) ≤ 968579669717 / 10 ^ 12 :=
  LawTwoPartner.rho_half_enclosure

/-- (L6) The lower half of (L6), pair by pair: at equal shares, for every pair of value laws, the
second best is at least `B (1 / 2)` times the first best.
`Auctions/Partnership/Sharp/Main.lean`, `LawTwoPartner.B_half_mul_firstBest_le_secondBest`. -/
theorem L6_B_half (L₀ L₁ : ValueLaw) :
    Extremal.B (1 / 2) * LawTwoPartner.firstBest (1 / 2) L₀ L₁ ≤
      LawTwoPartner.secondBest (1 / 2) L₀ L₁ :=
  LawTwoPartner.B_half_mul_firstBest_le_secondBest L₀ L₁

/-- (L6) The worst case at equal shares is attained: some pair of value laws with positive first
best has ratio of second best to first best equal to `rho (1 / 2)`.
`Auctions/Partnership/Sharp/Main.lean`, `LawTwoPartner.exists_ratio_eq_rho_half`. -/
theorem L6_attained :
    ∃ L₀ L₁ : ValueLaw, 0 < LawTwoPartner.firstBest (1 / 2) L₀ L₁ ∧
      LawTwoPartner.secondBest (1 / 2) L₀ L₁ / LawTwoPartner.firstBest (1 / 2) L₀ L₁ =
        LawTwoPartner.rho (1 / 2) :=
  LawTwoPartner.exists_ratio_eq_rho_half

/-- (L6) The worst case at equal shares is attained by a pair of laws of the explicit family: for
some parameters `0 < x < 1/2`, `0 < k < 1`, the pair `Extremal.buyerLaw`, `Extremal.sellerLaw`
has positive first best and ratio of second best to first best equal to `rho (1 / 2)`.
`Auctions/Partnership/Sharp/Main.lean`, `LawTwoPartner.exists_family_ratio_eq_rho_half`. -/
theorem L6_attained_family :
    ∃ (x k : ℝ) (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k), x < 1 / 2 ∧ k < 1 ∧
      0 < LawTwoPartner.firstBest (1 / 2) (Extremal.buyerLaw hx hx1 hk)
        (Extremal.sellerLaw hx hx1 hk) ∧
      LawTwoPartner.secondBest (1 / 2) (Extremal.buyerLaw hx hx1 hk)
          (Extremal.sellerLaw hx hx1 hk) /
        LawTwoPartner.firstBest (1 / 2) (Extremal.buyerLaw hx hx1 hk)
          (Extremal.sellerLaw hx hx1 hk) = LawTwoPartner.rho (1 / 2) :=
  LawTwoPartner.exists_family_ratio_eq_rho_half

end Laws

/-! ## (B) Bilateral trade -/

section Bilateral

/-- (B1) For every seller distribution `S` and buyer distribution `B` in the class, with no
regularity assumption, the second best is at least half of the first best.
`Auctions/HalfEfficiency/LowerBoundAll.lean`, `BilateralTrade.half_firstBest_le_secondBest`. -/
theorem B1_half (S B : ValueDistribution) :
    BilateralTrade.firstBest S B / 2 ≤ BilateralTrade.secondBest S B :=
  BilateralTrade.half_firstBest_le_secondBest S B

/-- (B2) One half is tight: for every `ε > 0` there is a pair with densities on `[0, 1]`, positive
first best, and second best at most `(1 / 2 + ε)` times the first best.
`Auctions/HalfEfficiency/Tightness.lean`, `BilateralTrade.exists_secondBest_le_mul_firstBest`. -/
theorem B2_tight {ε : ℝ} (hε : 0 < ε) :
    ∃ S B : ValueDistribution, S.lo = 0 ∧ S.hi = 1 ∧ B.lo = 0 ∧ B.hi = 1 ∧
      0 < BilateralTrade.firstBest S B ∧
      BilateralTrade.secondBest S B ≤ (1 / 2 + ε) * BilateralTrade.firstBest S B :=
  BilateralTrade.exists_secondBest_le_mul_firstBest hε

/-- (B2) No constant above one half works for all pairs.
`Auctions/HalfEfficiency/Tightness.lean`,
`BilateralTrade.le_half_of_forall_mul_firstBest_le_secondBest`. -/
theorem B2_le_half {c : ℝ}
    (h : ∀ S B : ValueDistribution,
      c * BilateralTrade.firstBest S B ≤ BilateralTrade.secondBest S B) : c ≤ 1 / 2 :=
  BilateralTrade.le_half_of_forall_mul_firstBest_le_secondBest h

/-- (B3) *Derived here* from (B1) and (B2). One half is the largest constant `c` such that the
second best is at least `c` times the first best for all pairs in the class. -/
theorem B3_isGreatest :
    IsGreatest {c : ℝ | ∀ S B : ValueDistribution,
      c * BilateralTrade.firstBest S B ≤ BilateralTrade.secondBest S B} (1 / 2) :=
  ⟨fun S B => by simpa [div_eq_inv_mul] using B1_half S B, fun _ hc => B2_le_half hc⟩

end Bilateral

/-! ## (C) Other results of the library (the names exist; see `AxiomAudit.lean` for the audit) -/

example := @Auctions.BilateralTrade.implementable_iff
example := @Auctions.BilateralTrade.exists_secondBest
example := @Auctions.BilateralTrade.Uniform.linearMechanism_isSecondBest
example := @Auctions.BilateralTrade.Uniform.gains_le
example := @Auctions.BilateralTrade.secondBest_mirror
example := @Auctions.BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn
example := @Auctions.BilateralTrade.Discrete.hasCertificate
example := @Auctions.BilateralTrade.Discrete.hasGeneralCertificate
example := @Auctions.Partnership.isDissolvable_iff
example := @Auctions.Partnership.isDissolvable_of_share_eq
example := @Auctions.Partnership.not_isDissolvable_of_share_eq_one
example := @Auctions.ValueDistribution.dissolvableShares_subset_convex_symmetric
example := @Auctions.LawPartnership.exists_mechanism_iff
example := @Auctions.Environment.generalizedVCG_maximizes_expectedPayment
example := @Auctions.Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff
example := @Auctions.PublicGood.provisionProb_le
example := @Auctions.PublicGood.tendsto_provisionProb_zero
example := @Auctions.Settlement.tendsto_buildProb_zero
example := @Auctions.Settlement.tendsto_gains_div_potentialGains_zero
example := @Auctions.SymmetricAuction.isEquilibrium_firstPrice
example := @Auctions.SymmetricAuction.firstPriceRevenue_le_secondPriceRevenue
example := @Auctions.SymmetricAuction.firstPriceRevenue_lt_secondPriceRevenue

end Results

/-! ## Axioms -/

#print axioms Results.A1_firstBest_eq
#print axioms Results.A1_secondBest_le_firstBest
#print axioms Results.A1_secondBest_one
#print axioms Results.A1_secondBest_zero
#print axioms Results.A2_uniform_lower_bound
#print axioms Results.A3_equal_shares
#print axioms Results.A4_half_every_share
#print axioms Results.A5_one_div_two_R
#print axioms Results.A6_concave
#print axioms Results.A6_relabel
#print axioms Results.A7_efficient_share
#print axioms Results.A8_interior_gt_half
#print axioms Results.A9_isGreatest_share_one
#print axioms Results.L1_rho_half_enclosure
#print axioms Results.L1_seven_eighths
#print axioms Results.L2_lowerRatio_le_rho
#print axioms Results.L3_rho_one_sub
#print axioms Results.L3_rho_le_one
#print axioms Results.L4_quasiconcave
#print axioms Results.L5_rho_le_B
#print axioms Results.L6_rho_half_eq
#print axioms Results.L6_rho_half_enclosure
#print axioms Results.L6_B_half
#print axioms Results.L6_attained
#print axioms Results.L6_attained_family
#print axioms Results.B1_half
#print axioms Results.B2_tight
#print axioms Results.B2_le_half
#print axioms Results.B3_isGreatest
