/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Main

/-!
# The set of partnerships that can be dissolved efficiently

Proposition 1 of Cramton, Gibbons and Klemperer, *Dissolving a partnership efficiently*,
Econometrica 55 (1987): for a fixed distribution of valuations, the set of share vectors whose
partnership can be dissolved efficiently is a nonempty, convex and symmetric subset of the
simplex, centred on the equal-shares partnership `(1 / n, …, 1 / n)`.

The Cramton–Gibbons–Klemperer sum is a concave and symmetric function of the share vector: the
term of partner `i` is the minimum over thresholds `u` of an expression that is affine in the
share `rᵢ` (`Partnership.dissolutionSurplus_le`, with equality at the worst-off valuations by
`Partnership.dissolutionSurplus_eq`), and the common last term does not depend on the shares.

## Main definitions

* `Partnership.ofShares F r hr`: the partnership with share vector `r` and value distribution
  `F`.
* `ValueDistribution.dissolvableShares F ι`: the set of share vectors `r` over the partners `ι`
  such that the partnership with shares `r` and value distribution `F` can be dissolved
  efficiently.

## Main statements

* `ValueDistribution.convex_dissolvableShares`: the set is convex.
* `ValueDistribution.comp_perm_mem_dissolvableShares`: the set is symmetric, that is, invariant
  under permutations of the partners.
* `ValueDistribution.const_mem_dissolvableShares`: the set contains the equal-shares vector.
* `ValueDistribution.dissolvableShares_subset_shareSimplex`,
  `ValueDistribution.dissolvableShares_nonempty`.
-/

open MeasureTheory Function Set

namespace Auctions

variable {ι : Type*} [Fintype ι]

/-- The set of share vectors is convex. -/
theorem convex_shareSimplex : Convex ℝ (shareSimplex ι) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · have := mul_nonneg ha (hx.1 i)
    have := mul_nonneg hb (hy.1 i)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2, hy.2, mul_one, hab]

/-- Permuting the partners maps share vectors to share vectors. -/
theorem comp_perm_mem_shareSimplex {r : ι → ℝ} (hr : r ∈ shareSimplex ι) (σ : Equiv.Perm ι) :
    r ∘ σ ∈ shareSimplex ι :=
  ⟨fun i => hr.1 (σ i), (Equiv.sum_comp σ r).trans hr.2⟩

/-- The equal-shares vector is a share vector. -/
theorem const_mem_shareSimplex [Nonempty ι] :
    (fun _ : ι => 1 / (Fintype.card ι : ℝ)) ∈ shareSimplex ι := by
  refine ⟨fun _ => by positivity, ?_⟩
  have h : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [h]

namespace Partnership

/-- The partnership with share vector `r` and value distribution `F`. -/
def ofShares (F : ValueDistribution) (r : ι → ℝ) (hr : r ∈ shareSimplex ι) : Partnership ι where
  share := r
  share_nonneg := hr.1
  sum_share := hr.2
  dist := F

@[simp]
theorem share_ofShares (F : ValueDistribution) (r : ι → ℝ) (hr : r ∈ shareSimplex ι) :
    (ofShares F r hr).share = r :=
  rfl

@[simp]
theorem dist_ofShares (F : ValueDistribution) (r : ι → ℝ) (hr : r ∈ shareSimplex ι) :
    (ofShares F r hr).dist = F :=
  rfl

@[simp]
theorem ofShares_share_dist (P : Partnership ι) :
    ofShares P.dist P.share P.share_mem_shareSimplex = P :=
  rfl

/-- For a monotone function `G` with `G v = r`, the integral of `G` from `v` to `u` is at
least `r * (u - v)`, whichever of `u` and `v` is larger. -/
private theorem mul_sub_le_integral_of_monotone {G : ℝ → ℝ} (hG : Monotone G) {u v r : ℝ}
    (hv : G v = r) : r * (u - v) ≤ ∫ x in v..u, G x := by
  rcases le_total v u with h | h
  · have := intervalIntegral.integral_mono_on (μ := volume) h intervalIntegrable_const
      (hG.intervalIntegrable (a := v) (b := u)) (fun x hx => hv ▸ hG hx.1)
    simpa [intervalIntegral.integral_const, mul_comm] using this
  · have := intervalIntegral.integral_mono_on (μ := volume) h
      (hG.intervalIntegrable (a := u) (b := v)) intervalIntegrable_const (fun x hx => hv ▸ hG hx.2)
    rw [intervalIntegral.integral_symm]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    nlinarith

/-- The worst-off valuations minimize the Cramton–Gibbons–Klemperer sum, written in terms of
distribution functions, over all profiles of thresholds.

Proof sketch. By `dissolutionSurplus_eq` it suffices to show, for each `i`, with
`v = P.worstOffValue i` and `r = P.share i`,
`hi - v * r - ∫ x in v..hi, G x ≤ hi - u i * r - ∫ x in u i..hi, G x`, that is,
`r * (u i - v) ≤ ∫ x in v..u i, G x` (`intervalIntegral.integral_interval_sub_left`, with
interval integrability from continuity of `G = P.rivalCdf` on the interval).  Here
`G v = r` (`rivalCdf_worstOffValue`) and `G` is monotone on the interval, so for `v ≤ u i` the
integrand is at least `r` (`intervalIntegral.integral_mono_on`), and for `u i ≤ v` the integral
is `-∫ x in u i..v, G x` with integrand at most `r`.  Sum over `i` (`Finset.sum_le_sum`). -/
theorem dissolutionSurplus_le [Nontrivial ι] (P : Partnership ι) (u : ι → ℝ) :
    P.dissolutionSurplus ≤
      ∑ i, (P.dist.hi - u i * P.share i - ∫ x in u i..P.dist.hi, P.rivalCdf x)
        - ((Fintype.card ι : ℝ) - 1)
          * (P.dist.hi - ∫ x in P.dist.lo..P.dist.hi, P.dist.maxCdf (Fintype.card ι) x) := by
  rw [P.dissolutionSurplus_eq]
  refine sub_le_sub_right (Finset.sum_le_sum fun i _ => ?_) _
  have hG : Monotone P.rivalCdf := P.dist.monotone_maxCdf _
  have key := mul_sub_le_integral_of_monotone hG (u := u i) (P.rivalCdf_worstOffValue i)
  have hsub := intervalIntegral.integral_interval_sub_left (μ := volume)
    (hG.intervalIntegrable (a := P.worstOffValue i) (b := P.dist.hi))
    (hG.intervalIntegrable (a := P.worstOffValue i) (b := u i))
  have hsub' : (∫ x in P.worstOffValue i..P.dist.hi, P.rivalCdf x)
      = (∫ x in P.worstOffValue i..u i, P.rivalCdf x) + ∫ x in u i..P.dist.hi, P.rivalCdf x := by
    linarith
  linarith

/-- **The Cramton–Gibbons–Klemperer sum is concave in the share vector.**  At the worst-off
valuations of the mixed partnership the sum is affine in the shares
(`dissolutionSurplus_eq`), and these valuations are admissible thresholds for the two
partnerships that are mixed (`dissolutionSurplus_le`). -/
theorem le_dissolutionSurplus_ofShares_add [Nontrivial ι] (F : ValueDistribution)
    {r₁ r₂ : ι → ℝ} (h₁ : r₁ ∈ shareSimplex ι) (h₂ : r₂ ∈ shareSimplex ι) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * (ofShares F r₁ h₁).dissolutionSurplus + b * (ofShares F r₂ h₂).dissolutionSurplus ≤
      (ofShares F (a • r₁ + b • r₂)
        (convex_shareSimplex h₁ h₂ ha hb hab)).dissolutionSurplus := by
  set P := ofShares F (a • r₁ + b • r₂) (convex_shareSimplex h₁ h₂ ha hb hab) with hP
  set K := ((Fintype.card ι : ℝ) - 1)
    * (F.hi - ∫ x in F.lo..F.hi, F.maxCdf (Fintype.card ι) x) with hK
  set I : ι → ℝ := fun i => ∫ x in P.worstOffValue i..F.hi, F.maxCdf (Fintype.card ι - 1) x
    with hI
  have e : P.dissolutionSurplus
      = ∑ i, (F.hi - P.worstOffValue i * (a * r₁ i + b * r₂ i) - I i) - K :=
    P.dissolutionSurplus_eq
  have l₁ : (ofShares F r₁ h₁).dissolutionSurplus
      ≤ ∑ i, (F.hi - P.worstOffValue i * r₁ i - I i) - K :=
    (ofShares F r₁ h₁).dissolutionSurplus_le P.worstOffValue
  have l₂ : (ofShares F r₂ h₂).dissolutionSurplus
      ≤ ∑ i, (F.hi - P.worstOffValue i * r₂ i - I i) - K :=
    (ofShares F r₂ h₂).dissolutionSurplus_le P.worstOffValue
  have key : ∑ i, (F.hi - P.worstOffValue i * (a * r₁ i + b * r₂ i) - I i)
      = a * ∑ i, (F.hi - P.worstOffValue i * r₁ i - I i)
        + b * ∑ i, (F.hi - P.worstOffValue i * r₂ i - I i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain rfl : b = 1 - a := by linarith
    ring
  rw [e, key]
  have m₁ := mul_le_mul_of_nonneg_left l₁ ha
  have m₂ := mul_le_mul_of_nonneg_left l₂ hb
  have hK' : a * K + b * K = K := by rw [← add_mul, hab, one_mul]
  linarith

/-- **The Cramton–Gibbons–Klemperer sum is symmetric in the share vector.**  The worst-off
valuation of a partner depends only on the partner's own share, so permuting the partners
permutes the terms of the sum. -/
theorem dissolutionSurplus_ofShares_comp_perm (F : ValueDistribution) {r : ι → ℝ}
    (hr : r ∈ shareSimplex ι) (σ : Equiv.Perm ι) :
    (ofShares F (r ∘ σ) (comp_perm_mem_shareSimplex hr σ)).dissolutionSurplus =
      (ofShares F r hr).dissolutionSurplus :=
  Equiv.sum_comp σ fun j =>
    (∫ u in (ofShares F r hr).worstOffValue j..F.hi,
        (1 - F.cdf u) * u * (ofShares F r hr).rivalPdf u)
      - ∫ u in F.lo..(ofShares F r hr).worstOffValue j,
        F.cdf u * u * (ofShares F r hr).rivalPdf u

end Partnership

namespace ValueDistribution

variable (F : ValueDistribution) [DecidableEq ι]

/-- The set of share vectors over the partners `ι` such that the partnership with these shares
and value distribution `F` can be dissolved efficiently. -/
def dissolvableShares (F : ValueDistribution) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Set (ι → ℝ) :=
  {r | ∃ hr : r ∈ shareSimplex ι, (Partnership.ofShares F r hr).IsDissolvable}

variable {F}

theorem mem_dissolvableShares {r : ι → ℝ} :
    r ∈ F.dissolvableShares ι ↔
      ∃ hr : r ∈ shareSimplex ι, (Partnership.ofShares F r hr).IsDissolvable :=
  Iff.rfl

/-- A partnership can be dissolved efficiently if and only if its share vector lies in the set
of dissolvable share vectors of its value distribution. -/
theorem _root_.Auctions.Partnership.share_mem_dissolvableShares_iff (P : Partnership ι) :
    P.share ∈ P.dist.dissolvableShares ι ↔ P.IsDissolvable :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨P.share_mem_shareSimplex, h⟩⟩

/-- A share vector is dissolvable if and only if the Cramton–Gibbons–Klemperer sum of its
partnership is nonnegative. -/
theorem mem_dissolvableShares_iff [Nontrivial ι] {r : ι → ℝ} :
    r ∈ F.dissolvableShares ι ↔
      ∃ hr : r ∈ shareSimplex ι, 0 ≤ (Partnership.ofShares F r hr).dissolutionSurplus := by
  simp only [mem_dissolvableShares, Partnership.isDissolvable_iff]

variable (F)

theorem dissolvableShares_subset_shareSimplex : F.dissolvableShares ι ⊆ shareSimplex ι :=
  fun _ h => h.1

/-- **Cramton–Gibbons–Klemperer, Proposition 1 (equal shares).**  The equal-shares vector is
dissolvable. -/
theorem const_mem_dissolvableShares [Nontrivial ι] :
    (fun _ : ι => 1 / (Fintype.card ι : ℝ)) ∈ F.dissolvableShares ι :=
  ⟨const_mem_shareSimplex, Partnership.isDissolvable_of_share_eq _ fun _ => rfl⟩

/-- **Cramton–Gibbons–Klemperer, Proposition 1 (nonemptiness).** -/
theorem dissolvableShares_nonempty [Nontrivial ι] : (F.dissolvableShares ι).Nonempty :=
  ⟨_, F.const_mem_dissolvableShares⟩

/-- **Cramton–Gibbons–Klemperer, Proposition 1 (convexity).**  With at least two partners, the
set of share vectors whose partnership can be dissolved efficiently is convex. -/
theorem convex_dissolvableShares [Nontrivial ι] : Convex ℝ (F.dissolvableShares ι) := by
  intro r₁ h₁ r₂ h₂ a b ha hb hab
  obtain ⟨h₁, d₁⟩ := mem_dissolvableShares_iff.mp h₁
  obtain ⟨h₂, d₂⟩ := mem_dissolvableShares_iff.mp h₂
  refine mem_dissolvableShares_iff.mpr ⟨convex_shareSimplex h₁ h₂ ha hb hab, ?_⟩
  exact (add_nonneg (mul_nonneg ha d₁) (mul_nonneg hb d₂)).trans
    (Partnership.le_dissolutionSurplus_ofShares_add F h₁ h₂ ha hb hab)

variable {F} in
/-- **Cramton–Gibbons–Klemperer, Proposition 1 (symmetry).**  With at least two partners, the
set of share vectors whose partnership can be dissolved efficiently is invariant under
permutations of the partners. -/
theorem comp_perm_mem_dissolvableShares [Nontrivial ι] {r : ι → ℝ}
    (h : r ∈ F.dissolvableShares ι) (σ : Equiv.Perm ι) : r ∘ σ ∈ F.dissolvableShares ι := by
  obtain ⟨hr, d⟩ := mem_dissolvableShares_iff.mp h
  refine mem_dissolvableShares_iff.mpr ⟨comp_perm_mem_shareSimplex hr σ, ?_⟩
  rwa [Partnership.dissolutionSurplus_ofShares_comp_perm]

/-- **Headline** (Cramton–Gibbons–Klemperer, Proposition 1).  With at least two partners, the
set of share vectors whose partnership can be dissolved efficiently is a subset of the simplex
that is nonempty, convex, symmetric (invariant under permutations of the partners) and
contains the equal-shares vector `(1 / n, …, 1 / n)`. -/
theorem dissolvableShares_subset_convex_symmetric [Nontrivial ι] :
    F.dissolvableShares ι ⊆ shareSimplex ι ∧ (F.dissolvableShares ι).Nonempty ∧
      Convex ℝ (F.dissolvableShares ι) ∧
      (∀ σ : Equiv.Perm ι, ∀ r ∈ F.dissolvableShares ι, r ∘ σ ∈ F.dissolvableShares ι) ∧
      (fun _ : ι => 1 / (Fintype.card ι : ℝ)) ∈ F.dissolvableShares ι :=
  ⟨F.dissolvableShares_subset_shareSimplex, F.dissolvableShares_nonempty,
    F.convex_dissolvableShares, fun σ _ h => comp_perm_mem_dissolvableShares h σ,
    F.const_mem_dissolvableShares⟩

end ValueDistribution

end Auctions
