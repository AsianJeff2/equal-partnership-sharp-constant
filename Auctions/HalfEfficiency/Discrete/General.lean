/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.Discrete.Identity

/-!
# The buyer-wise decomposition for rules that may trade at or above the diagonal

`Auctions.HalfEfficiency.Discrete.Identity` decomposes the discrete Lagrangian
`dGains + α * dSurplus - β * dFirstBest` buyer by buyer for a rule with no trade when `b ≤ s`.
This file drops that hypothesis.  For a rule `x` that may also trade between a buyer `b` and
sellers `s ≥ b`, the contribution of buyer `b` is `Discrete.HFull f α β N b x`, in which the
sums over sellers run over all of `range N`:

`dGains N f g x + α * dSurplus N f g x - β * dFirstBest N f g
  = ∑ b ∈ range N, g b * HFull f α β N b x`

(`Discrete.dGains_add_mul_dSurplus_sub_eq_sum_HFull`), with no hypothesis on `f`, `g`, `x`,
`α`, `β`.  When `x s b = 0` for `b ≤ s` and `b ≤ N`, `HFull f α β N b x = H f α β b x`
(`Discrete.HFull_eq_H`).

Because `dSurplus` charges the seller's information rent `cum f s` at every grid index `s < N`,
also where `f s = 0`, `HFull` depends on `N` and not only on the support of `f`; for a rule
with nonnegative values it is nonincreasing in `N` beyond the support of `f`
(`Discrete.HFull_le_HFull`).  Trade at or above the diagonal never raises `HFull`: cutting a
rule to the triangle `s < b` and to `s < N` (`Discrete.cutRule`) keeps it monotone and does not
decrease `HFull` (`Discrete.HFull_le_HFull_cutRule`), and on the cut rule `HFull = H` at every
buyer index (`Discrete.HFull_cutRule_eq_H`).

The file also states `Discrete.HasGeneralCertificate`, the analogue of
`Discrete.HasCertificate` with no regularity assumption on the seller and no restriction to
the triangle `s < b`.  It is stated here and proved as `Discrete.hasGeneralCertificate` in
`Auctions.HalfEfficiency.Certificate.CertificateAll`.

## Main definitions

* `Discrete.tradedMass N f x b`: the seller mass that trades with buyer `b`.
* `Discrete.tradedVirtualCost α N f x b`: the seller's `α`-virtual cost of the trades with buyer
  `b`, written without division.
* `Discrete.HFull f α β N b x`: the contribution of buyer `b` to the discrete Lagrangian.
* `Discrete.HasGeneralCertificate`: the general certificate property.
* `Discrete.cutRule N x`: the rule `x` cut to the triangle `s < b` and to `s < N`.
-/

open Finset

namespace Auctions

namespace BilateralTrade

namespace Discrete

/-- The seller mass that trades with the buyer of index `b` under the rule `x`, over the
seller indices `s < N`. -/
def tradedMass (N : ℕ) (f : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ s ∈ range N, f s * x s b

/-- The seller's `α`-virtual cost of the trades with the buyer of index `b`, over the seller
indices `s < N`, written without division: the seller `s` contributes
`x s b * ((1 + α) * s * f s + α * cum f s)`, that is `x s b * f s * φ s` for the virtual cost
`φ s = (1 + α) * s + α * cum f s / f s` when `f s ≠ 0`, and the rent `x s b * α * cum f s` when
`f s = 0`. -/
def tradedVirtualCost (α : ℝ) (N : ℕ) (f : ℕ → ℝ) (x : ℕ → ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ s ∈ range N, x s b * ((1 + α) * s * f s + α * cum f s)

/-- The contribution of the buyer with index `b` to `dGains + α * dSurplus - β * dFirstBest`,
per unit of buyer mass, for a rule `x` that may also trade with sellers `s ≥ b`; seller
indices run over `range N`.  It is
`(1 + α) * b * tradedMass N f x b - α * ∑ b' ∈ range b, tradedMass N f x b'
  - tradedVirtualCost α N f x b - β * ∑ s ∈ range b, f s * (b - s)`. -/
def HFull (f : ℕ → ℝ) (α β : ℝ) (N b : ℕ) (x : ℕ → ℕ → ℝ) : ℝ :=
  (1 + α) * b * tradedMass N f x b - α * ∑ b' ∈ range b, tradedMass N f x b'
    - tradedVirtualCost α N f x b - β * ∑ s ∈ range b, f s * ((b : ℝ) - s)

/-- The general certificate property: for every multiplier `α ≥ 0`, every `N` and all
nonnegative seller masses `f` with `0 < f 0` and `f s = 0` for `s ≥ N` (no regularity
assumption), there is a discrete trade rule with values in `[0, 1]`, nondecreasing in the
buyer's index, nonincreasing in the seller's index, with no trade with the buyer of index `0`,
for which every buyer's contribution `HFull f α (1 / 2) N b x` to the Lagrangian at `β = 1 / 2`
is nonnegative.  Trade between a buyer `b` and a seller `s ≥ b` is allowed.

It is proved as `Discrete.hasGeneralCertificate`.  For weakly regular masses it also follows
from `Discrete.hasCertificate` (`Discrete.exists_HFull_nonneg_of_isWeaklyRegular`). -/
def HasGeneralCertificate : Prop :=
  ∀ (α : ℝ) (N : ℕ) (f : ℕ → ℝ), 0 ≤ α → (∀ s, 0 ≤ f s) → 0 < f 0 → (∀ s, N ≤ s → f s = 0) →
    ∃ x : ℕ → ℕ → ℝ, (∀ s b, x s b ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ s, Monotone (x s)) ∧
      (∀ b, Antitone fun s => x s b) ∧ (∀ s, x s 0 = 0) ∧ ∀ b, 0 ≤ HFull f α (1 / 2) N b x

variable {N : ℕ} {f g : ℕ → ℝ} {x : ℕ → ℕ → ℝ} {α β : ℝ}

/-- `HFull` with the virtual cost split into the gains and the seller's information rent. -/
theorem HFull_eq (f : ℕ → ℝ) (α β : ℝ) (N b : ℕ) (x : ℕ → ℕ → ℝ) :
    HFull f α β N b x = (1 + α) * ∑ s ∈ range N, x s b * (f s * ((b : ℝ) - s))
      - β * ∑ s ∈ range b, f s * ((b : ℝ) - s)
      - α * ∑ s ∈ range N, x s b * cum f s
      - α * ∑ b' ∈ range b, tradedMass N f x b' := by
  have h : (1 + α) * b * tradedMass N f x b - tradedVirtualCost α N f x b
      = (1 + α) * ∑ s ∈ range N, x s b * (f s * ((b : ℝ) - s))
        - α * ∑ s ∈ range N, x s b * cum f s := by
    rw [tradedMass, tradedVirtualCost, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [HFull]
  linarith

/-- The discrete gains as a sum over buyers, with no hypothesis on the rule. -/
theorem dGains_eq_sum (N : ℕ) (f g : ℕ → ℝ) (x : ℕ → ℕ → ℝ) :
    dGains N f g x = ∑ b ∈ range N, g b * ∑ s ∈ range N, x s b * (f s * ((b : ℝ) - s)) := by
  rw [dGains, Finset.sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun s _ => by ring

/-- The discrete virtual surplus as the gains minus the two information rents, with no
hypothesis on the rule. -/
theorem dSurplus_eq_sum (N : ℕ) (f g : ℕ → ℝ) (x : ℕ → ℕ → ℝ) :
    dSurplus N f g x = dGains N f g x
      - ∑ s ∈ range N, ∑ b ∈ range N, x s b * (f s * tail N g b)
      - ∑ b ∈ range N, g b * ∑ s ∈ range N, x s b * cum f s := by
  have h : ∑ b ∈ range N, g b * ∑ s ∈ range N, x s b * cum f s
      = ∑ s ∈ range N, ∑ b ∈ range N, x s b * (g b * cum f s) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun s _ => by ring
  rw [h, dSurplus, dGains, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun b _ => by ring

/-- The buyer's information rent, summed over the rows: the buyer mass above `b'` pays for the
seller mass traded at `b'`. -/
theorem sum_mul_sum_tradedMass_eq (N : ℕ) (f g : ℕ → ℝ) (x : ℕ → ℕ → ℝ) :
    ∑ b ∈ range N, g b * ∑ b' ∈ range b, tradedMass N f x b'
      = ∑ s ∈ range N, ∑ b ∈ range N, x s b * (f s * tail N g b) := by
  calc ∑ b ∈ range N, g b * ∑ b' ∈ range b, tradedMass N f x b'
      = ∑ b ∈ range N, ∑ b' ∈ range b, g b * tradedMass N f x b' :=
        sum_congr rfl fun b _ => Finset.mul_sum _ _ _
    _ = ∑ b' ∈ range N, ∑ b ∈ Ioo b' N, g b * tradedMass N f x b' :=
        sum_range_sum_range_comm N (fun b' b => g b * tradedMass N f x b')
    _ = ∑ b ∈ range N, ∑ s ∈ range N, x s b * (f s * tail N g b) := by
        refine sum_congr rfl fun b' _ => ?_
        rw [← Finset.sum_mul, tradedMass, Finset.mul_sum]
        simp only [tail]
        exact sum_congr rfl fun s _ => by ring
    _ = ∑ s ∈ range N, ∑ b ∈ range N, x s b * (f s * tail N g b) := Finset.sum_comm

/-- The buyer-weighted sum of the functions `HFull`, term by term. -/
theorem sum_mul_HFull_eq (N : ℕ) (f g : ℕ → ℝ) (α β : ℝ) (x : ℕ → ℕ → ℝ) :
    ∑ b ∈ range N, g b * HFull f α β N b x
      = (1 + α) * (∑ b ∈ range N, g b * ∑ s ∈ range N, x s b * (f s * ((b : ℝ) - s)))
        - β * (∑ b ∈ range N, g b * ∑ s ∈ range b, f s * ((b : ℝ) - s))
        - α * (∑ b ∈ range N, g b * ∑ s ∈ range N, x s b * cum f s)
        - α * (∑ b ∈ range N, g b * ∑ b' ∈ range b, tradedMass N f x b') := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [HFull_eq]
  ring

/-- **The buyer-wise decomposition for arbitrary rules.**  For every discrete rule `x`, also
one that trades between a buyer `b` and sellers `s ≥ b`, the Lagrangian
`dGains + α * dSurplus - β * dFirstBest` is the buyer-weighted sum of the functions
`HFull f α β N b x`.  No hypothesis on `f`, `g`, `x`, `α` or `β` is needed. -/
theorem dGains_add_mul_dSurplus_sub_eq_sum_HFull (N : ℕ) (f g : ℕ → ℝ) (α β : ℝ)
    (x : ℕ → ℕ → ℝ) :
    dGains N f g x + α * dSurplus N f g x - β * dFirstBest N f g
      = ∑ b ∈ range N, g b * HFull f α β N b x := by
  rw [sum_mul_HFull_eq, sum_mul_sum_tradedMass_eq, dSurplus_eq_sum, dGains_eq_sum,
    dFirstBest_eq]
  ring

/-- If the buyer's masses are nonnegative and every `HFull f α (1 / 2) N b x` with `b < N` is
nonnegative, the discrete Lagrangian of `x` is at least half of the discrete first best.  No
hypothesis on the rule `x` is needed. -/
theorem half_dFirstBest_le_of_HFull (hg : ∀ b, 0 ≤ g b)
    (hH : ∀ b < N, 0 ≤ HFull f α (1 / 2) N b x) :
    dFirstBest N f g / 2 ≤ dGains N f g x + α * dSurplus N f g x := by
  have h := dGains_add_mul_dSurplus_sub_eq_sum_HFull N f g α (1 / 2) x
  have h0 : 0 ≤ ∑ b ∈ range N, g b * HFull f α (1 / 2) N b x :=
    sum_nonneg fun b hb => mul_nonneg (hg b) (hH b (mem_range.1 hb))
  linarith

/-- For a rule with no trade when `b ≤ s`, `HFull` and `H` agree at every buyer index
`b ≤ N`. -/
theorem HFull_eq_H (hx : ∀ s b, b ≤ s → x s b = 0) {b : ℕ} (hb : b ≤ N) :
    HFull f α β N b x = H f α β b x := by
  have h1 : ∑ s ∈ range N, x s b * (f s * ((b : ℝ) - s))
      = ∑ s ∈ range b, x s b * (f s * ((b : ℝ) - s)) := by
    refine (Finset.sum_subset (range_subset_range.2 hb) fun s _ hs => ?_).symm
    rw [hx s b (not_lt.1 fun h => hs (mem_range.2 h)), zero_mul]
  have h2 : ∑ s ∈ range N, x s b * cum f s = ∑ s ∈ range b, x s b * cum f s := by
    refine (Finset.sum_subset (range_subset_range.2 hb) fun s _ hs => ?_).symm
    rw [hx s b (not_lt.1 fun h => hs (mem_range.2 h)), zero_mul]
  have h3 : ∑ b' ∈ range b, tradedMass N f x b' = ∑ b' ∈ range b, ∑ s ∈ range b', f s * x s b' := by
    refine sum_congr rfl fun b' hb' => ?_
    have hb'N : b' ≤ N := ((mem_range.1 hb').trans_le hb).le
    refine (Finset.sum_subset (range_subset_range.2 hb'N) fun s _ hs => ?_).symm
    rw [hx s b' (not_lt.1 fun h => hs (mem_range.2 h)), mul_zero]
  rw [HFull_eq, H_eq, h1, h2, h3]

/-- Beyond the support of `f`, `HFull` is nonincreasing in the number `N` of seller indices
it sums over, for a rule with nonnegative values, nonnegative masses and `α ≥ 0`: the extra
indices carry no mass and only add the seller's rent `x s b * α * cum f s ≥ 0`. -/
theorem HFull_le_HFull {M : ℕ} (hNM : N ≤ M) (hf : ∀ s, 0 ≤ f s)
    (hfN : ∀ s, N ≤ s → f s = 0) (hx : ∀ s b, 0 ≤ x s b) (hα : 0 ≤ α) (b : ℕ) :
    HFull f α β M b x ≤ HFull f α β N b x := by
  have hm : ∀ b', tradedMass M f x b' = tradedMass N f x b' := fun b' =>
    (Finset.sum_subset (range_subset_range.2 hNM) fun s _ hs => by
      rw [hfN s (not_lt.1 fun h => hs (mem_range.2 h)), zero_mul]).symm
  have hv : tradedVirtualCost α N f x b ≤ tradedVirtualCost α M f x b := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hNM) fun s _ hs => ?_
    rw [hfN s (not_lt.1 fun h => hs (mem_range.2 h)), mul_zero, zero_add]
    exact mul_nonneg (hx s b) (mul_nonneg (by linarith) (cum_nonneg hf s))
  rw [HFull, HFull, hm]
  simp only [hm]
  linarith

/-- The rule `x` cut to the triangle `s < b` and to the seller indices `s < N`: it agrees with
`x` where `s < b` and `s < N`, and is `0` elsewhere. -/
def cutRule (N : ℕ) (x : ℕ → ℕ → ℝ) (s b : ℕ) : ℝ :=
  if s < b ∧ s < N then x s b else 0

/-- The cut rule of a rule with values in `[0, 1]` has values in `[0, 1]`. -/
theorem cutRule_mem_Icc (hx : ∀ s b, x s b ∈ Set.Icc (0 : ℝ) 1) (s b : ℕ) :
    cutRule N x s b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cutRule
  split_ifs
  · exact hx s b
  · exact ⟨le_rfl, zero_le_one⟩

/-- The cut rule does not trade when `b ≤ s`. -/
theorem cutRule_of_le {s b : ℕ} (h : b ≤ s) : cutRule N x s b = 0 := by
  unfold cutRule
  exact ite_eq_right_iff.2 fun h' => absurd h' (by omega)

/-- The cut rule of a rule with nonnegative values that is nondecreasing in the buyer's index is
nondecreasing in the buyer's index. -/
theorem monotone_cutRule (hx : ∀ s b, 0 ≤ x s b) (hb : ∀ s, Monotone (x s)) (s : ℕ) :
    Monotone (cutRule N x s) := by
  intro b b' hbb'
  unfold cutRule
  split_ifs with h h'
  · exact hb s hbb'
  · omega
  · exact hx s b'
  · exact le_rfl

/-- The cut rule of a rule with nonnegative values that is nonincreasing in the seller's index is
nonincreasing in the seller's index. -/
theorem antitone_cutRule (hx : ∀ s b, 0 ≤ x s b) (hs : ∀ b, Antitone fun s => x s b) (b : ℕ) :
    Antitone fun s => cutRule N x s b := by
  intro s s' hss'
  show cutRule N x s' b ≤ cutRule N x s b
  unfold cutRule
  split_ifs with h h'
  · exact hs b hss'
  · omega
  · exact hx s b
  · exact le_rfl

/-- A sum over `range N` equals the sum over `range b` when the summand vanishes unless
`s < b` and `s < N`. -/
theorem sum_range_eq_sum_range_of_vanish {b : ℕ} {w : ℕ → ℝ}
    (hw : ∀ s, ¬(s < b ∧ s < N) → w s = 0) :
    ∑ s ∈ range N, w s = ∑ s ∈ range b, w s := by
  have h1 : ∑ s ∈ range (min b N), w s = ∑ s ∈ range N, w s :=
    Finset.sum_subset (range_subset_range.2 (min_le_right b N)) fun s _ hs =>
      hw s fun h => hs (mem_range.2 (lt_min h.1 h.2))
  have h2 : ∑ s ∈ range (min b N), w s = ∑ s ∈ range b, w s :=
    Finset.sum_subset (range_subset_range.2 (min_le_left b N)) fun s _ hs =>
      hw s fun h => hs (mem_range.2 (lt_min h.1 h.2))
  rw [← h1, h2]

/-- For the cut rule, `HFull` and `H` agree at every buyer index `b`. -/
theorem HFull_cutRule_eq_H (f : ℕ → ℝ) (α β : ℝ) (N b : ℕ) (x : ℕ → ℕ → ℝ) :
    HFull f α β N b (cutRule N x) = H f α β b (cutRule N x) := by
  have hv : ∀ {b s : ℕ}, ¬(s < b ∧ s < N) → cutRule N x s b = 0 := fun h => by
    unfold cutRule
    exact ite_eq_right_iff.2 fun h' => absurd h' h
  have h1 : ∑ s ∈ range N, cutRule N x s b * (f s * ((b : ℝ) - s))
      = ∑ s ∈ range b, cutRule N x s b * (f s * ((b : ℝ) - s)) :=
    sum_range_eq_sum_range_of_vanish fun s h => by rw [hv h, zero_mul]
  have h2 : ∑ s ∈ range N, cutRule N x s b * cum f s
      = ∑ s ∈ range b, cutRule N x s b * cum f s :=
    sum_range_eq_sum_range_of_vanish fun s h => by rw [hv h, zero_mul]
  have h3 : ∑ b' ∈ range b, tradedMass N f (cutRule N x) b'
      = ∑ b' ∈ range b, ∑ s ∈ range b', f s * cutRule N x s b' :=
    sum_congr rfl fun b' _ => sum_range_eq_sum_range_of_vanish fun s h => by rw [hv h, mul_zero]
  rw [HFull_eq, H_eq, h1, h2, h3]

/-- Cutting a rule with nonnegative values to the triangle `s < b` and to `s < N` does not
decrease `HFull f α β N b`, for nonnegative masses and `α ≥ 0`: trade with a seller `s ≥ b`
contributes `x s b * ((1 + α) * f s * (b - s) - α * cum f s) ≤ 0` to the row of `b` and
`-α * f s * x s b ≤ 0` to every later row, and `HFull f α β N` does not see sellers `s ≥ N`. -/
theorem HFull_le_HFull_cutRule (hf : ∀ s, 0 ≤ f s)
    (hx : ∀ s b, 0 ≤ x s b) (hα : 0 ≤ α) (b : ℕ) :
    HFull f α β N b x ≤ HFull f α β N b (cutRule N x) := by
  have key : (1 + α) * ∑ s ∈ range N, x s b * (f s * ((b : ℝ) - s))
        - α * ∑ s ∈ range N, x s b * cum f s
      ≤ (1 + α) * ∑ s ∈ range N, cutRule N x s b * (f s * ((b : ℝ) - s))
        - α * ∑ s ∈ range N, cutRule N x s b * cum f s := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun s hs => ?_
    have hsN := mem_range.1 hs
    unfold cutRule
    split_ifs with h
    · exact le_rfl
    · have hbs : b ≤ s := by omega
      have hbs' : ((b : ℝ) - s) ≤ 0 := sub_nonpos.2 (Nat.cast_le.2 hbs)
      have h0 : 0 ≤ x s b * (f s * -((b : ℝ) - s)) :=
        mul_nonneg (hx s b) (mul_nonneg (hf s) (by linarith))
      have h1 : 0 ≤ x s b * cum f s := mul_nonneg (hx s b) (cum_nonneg hf s)
      nlinarith [mul_nonneg hα h1, mul_nonneg hα h0]
  have key2 : ∑ b' ∈ range b, tradedMass N f (cutRule N x) b'
      ≤ ∑ b' ∈ range b, tradedMass N f x b' := by
    refine Finset.sum_le_sum fun b' _ => Finset.sum_le_sum fun s _ => ?_
    unfold cutRule
    split_ifs
    · exact le_rfl
    · rw [mul_zero]
      exact mul_nonneg (hf s) (hx s b')
  rw [HFull_eq, HFull_eq]
  nlinarith [mul_le_mul_of_nonneg_left key2 hα]

end Discrete

end BilateralTrade

end Auctions
