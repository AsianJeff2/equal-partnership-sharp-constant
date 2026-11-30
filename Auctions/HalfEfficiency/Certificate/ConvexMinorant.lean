/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Certificate.FineMass
import Auctions.HalfEfficiency.Certificate.FineComparison
import Auctions.HalfEfficiency.Certificate.Certificate

/-!
# Mass sequences for a convex minorant of the cumulative virtual cost

Let `f` be nonnegative seller masses with `0 < f 0`, vanishing from `N` on, with no regularity
assumption, and let `α > 0`.  Let `Φ` be convex, continuous and nonnegative on `[0, cum f N]`,
zero on `[0, f 0]`, and at most the cumulative virtual cost `cumCost α f (i + 1)` at the
cumulative mass `cum f (i + 1)` of every seller `i` of positive mass.  The main result,
`Discrete.exists_masses_of_convex_minorant`, gives a nondecreasing sequence `m` in
`[0, cum f N]` with `m 0 = 0` and, for every buyer `b`,

`0 ≤ (1 + α) * b * m b - Φ (m b) - α * ∑ j < b, m j - cumArea f b / 2`.

The proof compares `f` with the fine seller of `Auctions.HalfEfficiency.Certificate.FineMass`
for the cost `K * Φ` on the grid refined `K` times, where `K` is any natural number with
`(1 + α) ^ 2 * cum f N ≤ α * (K - 1) * f 0`.  The fine seller is weakly regular, so it has a
mass solution `μ` (`Discrete.exists_isMassSolution`), and `m b = μ (K * b)` works: the row
cost of the fine seller dominates `K * Φ`, the rent paid to the fine buyers between two coarse
buyers leaves the slack `α * (K - 1) * μ 1`, and this slack pays for the error
`(1 + α) * cum f N` of the first-best comparison.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

variable {f : ℕ → ℝ} {α c T : ℝ} {Φ : ℝ → ℝ} {μ : ℕ → ℝ} {N K : ℕ}

/-- A natural multiple of an admissible cost is a cost for the fine scheme. -/
theorem isFineCost_mul (hc : 0 < c) (hcT : c ≤ T) (hΦ : ConvexOn ℝ (Set.Icc 0 T) Φ)
    (hΦc : ContinuousOn Φ (Set.Icc 0 T)) (hΦ0 : ∀ q ∈ Set.Icc 0 T, 0 ≤ Φ q)
    (hΦ1 : ∀ q ∈ Set.Icc 0 c, Φ q = 0) (K : ℕ) : IsFineCost c T fun q => K * Φ q where
  pos := hc
  le := hcT
  convexOn := by simpa only [smul_eq_mul] using hΦ.smul (Nat.cast_nonneg K)
  continuousOn := continuousOn_const.mul hΦc
  nonneg := fun q hq => mul_nonneg (Nat.cast_nonneg K) (hΦ0 q hq)
  eq_zero := fun q hq => by rw [hΦ1 q hq, mul_zero]

/-- **Left Riemann sums on a refined grid.**  For a nondecreasing sequence `μ` with `μ 0 = 0`,
the sum over the fine indices below `K * b` is at least `K` times the sum over the coarse
indices below `b`, plus `(K - 1) * μ 1` from the fine indices `1, …, K - 1`.

Proof sketch: induction on `b ≥ 1` (`Nat.le_induction`).  For `b = 1`,
`∑ k < K, μ k ≥ (K - 1) * μ 1`: drop the term `k = 0` (which is `0`) and bound the others below
by `μ 1` (`Finset.sum_range_succ'`, `Finset.card_nsmul_le_sum`), and `K * μ (K * 0) = 0`.
For the step, `K * (b + 1) = K * b + K`, split the range (`Finset.sum_range_add`), and bound
each `μ (K * b + k)` below by `μ (K * b)` (`hμ`, `Finset.card_nsmul_le_sum` or
`Finset.sum_le_sum` against a constant sum). -/
theorem mul_sum_add_le_sum_range_mul (hμ : Monotone μ) (hμ0 : μ 0 = 0) (hK : 1 ≤ K) {b : ℕ}
    (hb : 1 ≤ b) :
    (K : ℝ) * ∑ j ∈ range b, μ (K * j) + ((K : ℝ) - 1) * μ 1 ≤ ∑ k ∈ range (K * b), μ k := by
  induction b, hb using Nat.le_induction with
  | base =>
    obtain ⟨L, rfl⟩ : ∃ L, K = L + 1 := ⟨K - 1, by omega⟩
    have h1 : ∀ k ∈ range L, μ 1 ≤ μ (k + 1) := fun k _ => hμ (by omega)
    have h2 := Finset.sum_le_sum h1
    simp only [sum_const, card_range, nsmul_eq_mul] at h2
    have h3 : ∑ k ∈ range (L + 1), μ k = ∑ k ∈ range L, μ (k + 1) + μ 0 := sum_range_succ' _ _
    simp only [mul_one, range_one, sum_singleton, mul_zero, hμ0, Nat.cast_add, Nat.cast_one] at h3 ⊢
    linarith
  | succ b hb ih =>
    rw [sum_range_succ, show K * (b + 1) = K * b + K by ring, sum_range_add]
    have h1 : ∀ k ∈ range K, μ (K * b) ≤ μ (K * b + k) := fun k _ => hμ (by omega)
    have h2 := Finset.sum_le_sum h1
    simp only [sum_const, card_range, nsmul_eq_mul] at h2
    nlinarith

/-- The first positive row of a mass solution serves at least `f 0 / (2 * (1 + α))`.

Proof sketch: unfold `h.slack 1` (`rowSlack`).  `rowCost α f 1 (μ 1)` is the single term
`thresholdRow f (μ 1) 0 * costMass α f 0 = 0` (`Finset.sum_range_one`, `costMass_zero`),
`∑ j < 1, μ j = μ 0 = 0` (`IsMassSolution.apply_zero`), and `cumArea f 1 = cum f 1 = f 0`
(`cumArea_succ`, `cumArea_zero`, `cum_one`). -/
theorem IsMassSolution.le_mul_apply_one (h : IsMassSolution α f μ) :
    f 0 / 2 ≤ (1 + α) * μ 1 := by
  have h1 := h.slack 1
  have h0 := h.apply_zero
  simp only [rowSlack, rowCost, sum_range_one, costMass_zero, mul_zero, h0, Nat.cast_one,
    mul_one, zero_add, cumArea_succ, cumArea_zero, cum_one] at h1
  linarith

/-- **The coarse rows.**  A mass solution `μ` of the fine seller for the cost `K * Φ`, read at
the fine buyers `K * b`, satisfies the row inequalities of `f` with the cost `Φ`, provided
`(1 + α) ^ 2 * cum f N ≤ α * (K - 1) * f 0`. -/
theorem coarse_slack_nonneg (hα : 0 < α) (hf : ∀ s, 0 ≤ f s) (hN : ∀ s, N ≤ s → f s = 0)
    (h : IsFineCost (f 0) (cum f N) fun q => K * Φ q)
    (hΦG : ∀ i, 0 < f i → Φ (cum f (i + 1)) ≤ cumCost α f (i + 1)) (hK : 1 ≤ K)
    (hmesh : (1 + α) ^ 2 * cum f N ≤ α * ((K : ℝ) - 1) * f 0)
    (hμ : IsMassSolution α (fineMass α (f 0) (cum f N) fun q => K * Φ q) μ) (b : ℕ) :
    0 ≤ (1 + α) * b * μ (K * b) - Φ (μ (K * b)) - α * ∑ j ∈ range b, μ (K * j)
      - cumArea f b / 2 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have h0 : Φ 0 = 0 :=
      (mul_eq_zero.1 (h.eq_zero 0 ⟨le_rfl, h.pos.le⟩)).resolve_left hK0.ne'
    simp [hμ.apply_zero, h0]
  · have hs := hμ.slack (K * b)
    rw [rowSlack, cumArea_fineMass] at hs
    have hr := le_rowCost_fineMass h hα (hμ.nonneg (K * b)) (hμ.le_cum (K * b))
    have hR := mul_le_mul_of_nonneg_left
      (mul_sum_add_le_sum_range_mul hμ.mono hμ.apply_zero hK hb) hα.le
    have h1 := hμ.le_mul_apply_one
    rw [fineMass_zero] at h1
    have h3 := mul_cumArea_sub_le_fineArea (K := K) hα hf hN h
      (fun i hi => mul_le_mul_of_nonneg_left (hΦG i hi) hK0.le) b
    have hk1 : 0 ≤ α * ((K : ℝ) - 1) :=
      mul_nonneg hα.le (sub_nonneg.2 (by exact_mod_cast hK))
    have h1' := mul_le_mul_of_nonneg_left h1 hk1
    have hμ1 : (1 + α) * cum f N / 2 ≤ α * ((K : ℝ) - 1) * μ 1 := by
      have hα1 : 0 < 1 + α := by linarith
      refine le_of_mul_le_mul_left ?_ hα1
      nlinarith
    push_cast at hs
    have key : 0 ≤ (K : ℝ) * ((1 + α) * b * μ (K * b) - Φ (μ (K * b))
        - α * ∑ j ∈ range b, μ (K * j) - cumArea f b / 2) := by
      nlinarith
    exact le_of_mul_le_mul_left (by simpa using key) hK0

/-- **Mass sequences for a convex minorant.**  For `α > 0`, nonnegative masses `f` with
`0 < f 0` vanishing from `N` on, and a function `Φ` that is convex, continuous and nonnegative
on `[0, cum f N]`, zero on `[0, f 0]` and at most `cumCost α f (i + 1)` at `cum f (i + 1)` for
every seller `i` of positive mass, there is a nondecreasing sequence `m` in `[0, cum f N]`
with `m 0 = 0` whose row inequalities with the cost `Φ` hold at every buyer.  No regularity of
`f` is assumed. -/
theorem exists_masses_of_convex_minorant (hα : 0 < α) (hf : ∀ s, 0 ≤ f s) (hf0 : 0 < f 0)
    (hN : ∀ s, N ≤ s → f s = 0) (hΦ : ConvexOn ℝ (Set.Icc 0 (cum f N)) Φ)
    (hΦc : ContinuousOn Φ (Set.Icc 0 (cum f N))) (hΦ0 : ∀ q ∈ Set.Icc 0 (cum f N), 0 ≤ Φ q)
    (hΦ1 : ∀ q ∈ Set.Icc 0 (f 0), Φ q = 0)
    (hΦG : ∀ i, 0 < f i → Φ (cum f (i + 1)) ≤ cumCost α f (i + 1)) :
    ∃ m : ℕ → ℝ, Monotone m ∧ m 0 = 0 ∧ (∀ b, m b ∈ Set.Icc 0 (cum f N)) ∧
      ∀ b, 0 ≤ (1 + α) * b * m b - Φ (m b) - α * ∑ j ∈ range b, m j - cumArea f b / 2 := by
  have hN1 : 0 < N := by
    by_contra h0
    exact hf0.ne' (hN 0 (by omega))
  have hcT : f 0 ≤ cum f N := le_cum_of_pos hf hN1
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 + α) ^ 2 * cum f N / (α * f 0))
  have hmesh : (1 + α) ^ 2 * cum f N ≤ α * (((n + 1 : ℕ) : ℝ) - 1) * f 0 := by
    rw [div_lt_iff₀ (mul_pos hα hf0)] at hn
    push_cast
    nlinarith
  have h := isFineCost_mul hf0 hcT hΦ hΦc hΦ0 hΦ1 (n + 1)
  obtain ⟨J, hJ⟩ := exists_fineMass_eq_zero h hα
  obtain ⟨μ, hμ⟩ := exists_isMassSolution hα J _ (fineMass_nonneg h hα) h.pos
    (isWeaklyRegular_fineMass h hα) hJ
  refine ⟨fun b => μ ((n + 1) * b), fun a b hab => hμ.mono (Nat.mul_le_mul_left _ hab), ?_,
    fun b => ⟨hμ.nonneg _, (hμ.le_cum _).trans (cum_fineMass_le h hα _)⟩, fun b => ?_⟩
  · simpa using hμ.apply_zero
  · exact coarse_slack_nonneg hα hf hN h hΦG (Nat.succ_le_succ (Nat.zero_le n)) hmesh hμ b

end Discrete

end BilateralTrade

end Auctions
