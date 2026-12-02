/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Minimum
import Auctions.Partnership.Finite.Main
import Auctions.Partnership.Sharp.Reduction

/-!
# The worst-case ratio at equal shares

This file proves `LawTwoPartner.rho_half_eq : rho (1 / 2) = Extremal.B (1 / 2)` and the
enclosure `LawTwoPartner.rho_half_enclosure`:
`968579669716 / 10 ^ 12 ≤ rho (1 / 2) ≤ 968579669717 / 10 ^ 12`.

## The two sides of the equality

* `rho (1 / 2)` (`Auctions.LawTwoPartner.rho`) is the infimum of
  `secondBest (1 / 2) L₀ L₁ / firstBest (1 / 2) L₀ L₁` over the pairs of value laws with
  positive first best.  A value law is a probability law on `ℝ` that gives mass one to a bounded
  interval, which is part of the data; atoms and gaps are allowed.  The mechanisms behind
  `secondBest` are Bayesian incentive compatible and interim individually rational at every
  value of the two intervals (not only on the supports of the laws) and ex post budget balanced.
* `Extremal.B (1 / 2)` is the infimum of the bounds `UB (1 / 2) x k / FB (1 / 2) x k` of the
  two-parameter family of pairs of laws of `Auctions.Partnership.Extremal` over `0 < x < 1 / 2`,
  `0 < k < 1`.  It is attained (`Extremal.B_half_isLeast`) and enclosed to twelve digits
  (`Extremal.B_half_enclosure`).

`Extremal.B (1 / 2)` is the infimum over the whole rectangle of parameters `0 < x < 1 / 2`,
`0 < k < 1`.  The function `B` of the paper is the infimum over the admissible parameters only
(those at which the paper's parameter `alpha` is at most `1`), so `Extremal.B (1 / 2)` is at
most the paper's `B(1/2)`.  The two agree because the parameters at which the minimum over the
rectangle is attained are admissible (paper, proof of Theorem 4.12); this step is not proved in
this library.  The enclosure `rho_half_enclosure` of `rho (1 / 2)` does not depend on it.

## The proof

`rho (1 / 2) ≤ B (1 / 2)` is `Extremal.rho_le_B`: each pair of laws of the family has ratio at
most its bound.  The other inequality is assembled here from four results.

1. `Extremal.B_half_mul_Dxy_le_psi`: the constant `B (1 / 2)` satisfies the scalar inequality
   `c * Dxy x y k ≤ psi (x ^ k) (y ^ k)` for `0 < k < 1` and `x`, `y` in `[0, 1]`.
2. `FinPartnership.Instance.mul_fb_le_secondBest`: a constant `c ∈ [0, 1]` that satisfies the
   scalar inequality has `c * I.fb ≤ I.secondBest` for every finite instance `I`.  Together
   with 1: `FinPartnership.Instance.B_half_mul_fb_le_secondBest`.
3. `mul_firstBest_le_secondBest_of_forall_instance_of_hasFiniteSupport`: the bound passes to the
   pairs of value laws with finite support
   (`B_half_mul_firstBest_le_secondBest_of_finiteSupport`).
4. `mul_firstBest_le_secondBest_of_forall_instance`: the bound passes to all pairs of value laws
   (`B_half_mul_firstBest_le_secondBest`), and `le_rho` turns it into `B (1 / 2) ≤ rho (1 / 2)`.

## Consequences

* `rho_half_isLeast`: `rho (1 / 2)` is the least of the bounds of the family.
* `exists_family_ratio_eq_rho_half`, `exists_ratio_eq_rho_half`: the infimum `rho (1 / 2)` is
  attained by a pair of value laws, namely the pair of laws of the family at some parameters.
* `exists_instance_ratio_lt_of_B_half_lt`: no constant above `B (1 / 2)` is a lower bound of the
  ratios `I.secondBest / I.fb` of the finite instances, so `B (1 / 2)` is also their infimum
  (with `FinPartnership.Instance.B_half_le_secondBest_div_fb`).

The numerical inputs are those of `Extremal.B_half_mul_Dxy_le_psi` and
`Extremal.B_half_enclosure`: covers by boxes checked by kernel reduction of an interval
evaluator (`Auctions.Partnership.Scalar.Cover`).
-/

open Set

namespace Auctions

namespace Extremal

/-- The constant `B (1 / 2)` lies in `[0, 1]`: it is at least `7 / 8` and at most
`968582 / 1000000`. -/
theorem B_half_mem_Icc : B (1 / 2) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_trans (by norm_num) seven_eighths_le_B_half, B_half_le.trans (by norm_num)⟩

end Extremal

namespace FinPartnership

namespace Instance

variable {n m : ℕ} (I : Instance n m)

/-- Every finite instance at equal shares has second best at least `B (1 / 2)` times its first
best.  Incentive compatibility and individual rationality are imposed at the types of the
instance only, and the budget is ex ante.

Proof.  `mul_fb_le_secondBest` at `c = B (1 / 2)`, whose scalar inequality is
`Extremal.B_half_mul_Dxy_le_psi`. -/
theorem B_half_mul_fb_le_secondBest : Extremal.B (1 / 2) * I.fb ≤ I.secondBest :=
  I.mul_fb_le_secondBest Extremal.B_half_mem_Icc fun _ hk _ hx _ hy =>
    Extremal.B_half_mul_Dxy_le_psi hx hy hk

/-- The ratio of second best to first best of a finite instance with positive first best is at
least `B (1 / 2)`. -/
theorem B_half_le_secondBest_div_fb (hF : 0 < I.fb) :
    Extremal.B (1 / 2) ≤ I.secondBest / I.fb :=
  (le_div_iff₀ hF).2 I.B_half_mul_fb_le_secondBest

end Instance

end FinPartnership

namespace LawTwoPartner

/-- For every pair of value laws with finite support, the second best at equal shares is at
least `B (1 / 2)` times the first best.

Proof.  `mul_firstBest_le_secondBest_of_forall_instance_of_hasFiniteSupport` with the bound
`FinPartnership.Instance.B_half_mul_fb_le_secondBest` for finite instances. -/
theorem B_half_mul_firstBest_le_secondBest_of_finiteSupport (L₀ L₁ : ValueLaw)
    (h₀ : L₀.HasFiniteSupport) (h₁ : L₁.HasFiniteSupport) :
    Extremal.B (1 / 2) * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁ :=
  mul_firstBest_le_secondBest_of_forall_instance_of_hasFiniteSupport
    (fun _ _ I => I.B_half_mul_fb_le_secondBest) L₀ L₁ h₀ h₁

/-- For every pair of value laws, the second best at equal shares is at least `B (1 / 2)` times
the first best.  The statement is in product form and holds also when the first best is `0`.

Proof.  `mul_firstBest_le_secondBest_of_forall_instance` with the bound
`FinPartnership.Instance.B_half_mul_fb_le_secondBest` for finite instances. -/
theorem B_half_mul_firstBest_le_secondBest (L₀ L₁ : ValueLaw) :
    Extremal.B (1 / 2) * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁ :=
  mul_firstBest_le_secondBest_of_forall_instance
    (fun _ _ I => I.B_half_mul_fb_le_secondBest) L₀ L₁

/-- **Headline** (the worst-case ratio at equal shares).  `rho (1 / 2) = B (1 / 2)`.

`rho (1 / 2)` is the infimum of `secondBest (1 / 2) L₀ L₁ / firstBest (1 / 2) L₀ L₁` over the
pairs of value laws with positive first best.  A value law is a probability law on `ℝ` that
gives mass one to a bounded interval, which is part of the data, and the mechanisms behind
`secondBest` are Bayesian incentive compatible and interim individually rational at every value
of the two intervals and ex post budget balanced.  `B (1 / 2)` is the infimum of the bounds
`UB (1 / 2) x k / FB (1 / 2) x k` of the two-parameter family of pairs of laws over
`0 < x < 1 / 2`, `0 < k < 1`.  This infimum is over all these parameters, not only over the
parameters that are admissible in the paper, so it is at most the paper's `B(1/2)`; that the two
are equal is the paper's statement that the minimizing parameters are admissible, which is not
proved in this library.

Proof.  `rho (1 / 2) ≤ B (1 / 2)` is `Extremal.rho_le_B`; `B (1 / 2) ≤ rho (1 / 2)` is `le_rho`
applied to `B_half_mul_firstBest_le_secondBest`. -/
theorem rho_half_eq : rho (1 / 2) = Extremal.B (1 / 2) :=
  le_antisymm (Extremal.rho_le_B ⟨by norm_num, by norm_num⟩)
    (le_rho B_half_mul_firstBest_le_secondBest)

/-- **Headline** (twelve digits of the worst-case ratio at equal shares).
`968579669716 / 10 ^ 12 ≤ rho (1 / 2) ≤ 968579669717 / 10 ^ 12`, for `rho` as in `rho_half_eq`:
the infimum of the ratio of second best to first best over all pairs of value laws with positive
first best.

Proof.  `rho_half_eq` and `Extremal.B_half_enclosure`. -/
theorem rho_half_enclosure :
    (968579669716 / 10 ^ 12 : ℝ) ≤ rho (1 / 2) ∧ rho (1 / 2) ≤ 968579669717 / 10 ^ 12 := by
  rw [rho_half_eq]
  exact Extremal.B_half_enclosure

/-- The worst-case ratio at equal shares is the least of the bounds
`UB (1 / 2) x k / FB (1 / 2) x k` of the family over `0 < x < 1 / 2`, `0 < k < 1`.

Proof.  `rho_half_eq` and `Extremal.B_half_isLeast`. -/
theorem rho_half_isLeast :
    IsLeast ((fun p : ℝ × ℝ => Extremal.UB (1 / 2) p.1 p.2 / Extremal.FB (1 / 2) p.1 p.2) ''
      Extremal.params) (rho (1 / 2)) := by
  rw [rho_half_eq]
  exact Extremal.B_half_isLeast

/-- The infimum `rho (1 / 2)` is attained by a pair of laws of the family: for some parameters
`0 < x < 1 / 2`, `0 < k < 1`, the pair `Extremal.buyerLaw`, `Extremal.sellerLaw` at `(x, k)` has
positive first best and ratio of second best to first best equal to `rho (1 / 2)`.

Proof.  Take parameters `(x, k)` at which the bound of the family is `B (1 / 2)`
(`Extremal.B_half_isLeast`) and the pair of laws of the family at these parameters.  Its first
best is `FB (1 / 2) x k > 0` and its second best is at most `UB (1 / 2) x k`, so its ratio is at
most `B (1 / 2) = rho (1 / 2)`; and `rho (1 / 2)` is at most every ratio. -/
theorem exists_family_ratio_eq_rho_half :
    ∃ (x k : ℝ) (hx : 0 < x) (hx1 : x < 1) (hk : 0 < k), x < 1 / 2 ∧ k < 1 ∧
      0 < firstBest (1 / 2) (Extremal.buyerLaw hx hx1 hk) (Extremal.sellerLaw hx hx1 hk) ∧
      secondBest (1 / 2) (Extremal.buyerLaw hx hx1 hk) (Extremal.sellerLaw hx hx1 hk) /
        firstBest (1 / 2) (Extremal.buyerLaw hx hx1 hk) (Extremal.sellerLaw hx hx1 hk) =
          rho (1 / 2) := by
  have hr : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨⟨p, ⟨hx, hx2, hk, hk1⟩, hp⟩, -⟩ := Extremal.B_half_isLeast
  have hp' : Extremal.UB (1 / 2) p.1 p.2 / Extremal.FB (1 / 2) p.1 p.2 = Extremal.B (1 / 2) := hp
  have hx1 : p.1 < 1 := by linarith
  have hF := Extremal.firstBest_family hx hx1 hk hx2 hk1 (1 / 2)
  have hpos := Extremal.FB_pos hx hx2 hk hk1 hr
  have hpos' : 0 < firstBest (1 / 2) (Extremal.buyerLaw hx hx1 hk)
      (Extremal.sellerLaw hx hx1 hk) := by
    rw [hF]
    exact hpos
  refine ⟨p.1, p.2, hx, hx1, hk, hx2, hk1, hpos',
    le_antisymm ?_ (rho_le_ratio hr _ _ hpos')⟩
  rw [rho_half_eq, ← hp', hF]
  exact div_le_div_of_nonneg_right (Extremal.secondBest_le_UB hx hx1 hk hk1 hr) hpos.le

/-- The infimum `rho (1 / 2)` is attained: some pair of value laws with positive first best has
ratio of second best to first best equal to `rho (1 / 2)`.

Proof.  `exists_family_ratio_eq_rho_half`: a pair of laws of the family. -/
theorem exists_ratio_eq_rho_half :
    ∃ L₀ L₁ : ValueLaw, 0 < firstBest (1 / 2) L₀ L₁ ∧
      secondBest (1 / 2) L₀ L₁ / firstBest (1 / 2) L₀ L₁ = rho (1 / 2) := by
  obtain ⟨x, k, hx, hx1, hk, -, -, hpos, h⟩ := exists_family_ratio_eq_rho_half
  exact ⟨Extremal.buyerLaw hx hx1 hk, Extremal.sellerLaw hx hx1 hk, hpos, h⟩

/-- No constant above `B (1 / 2)` is a lower bound of the ratios of the finite instances: for
`c > B (1 / 2)` some finite instance with positive first best has `I.secondBest / I.fb < c`.
With `FinPartnership.Instance.B_half_le_secondBest_div_fb`, the infimum of the ratios of the
finite instances (constraints at the types only) is `B (1 / 2)` as well.

Proof.  `exists_instance_ratio_lt_of_rho_half_lt` and `rho_half_eq`. -/
theorem exists_instance_ratio_lt_of_B_half_lt {c : ℝ} (hc : Extremal.B (1 / 2) < c) :
    ∃ (n m : ℕ) (I : FinPartnership.Instance n m), 0 < I.fb ∧ I.secondBest / I.fb < c :=
  exists_instance_ratio_lt_of_rho_half_lt (rho_half_eq.trans_lt hc)

/-! ### Sanity checks -/

/-- Sanity check: the hypotheses of the reduction to finite instances
(`le_rho_half_of_forall_instance`) hold at `c = B (1 / 2)`. -/
example : Extremal.B (1 / 2) ∈ Icc (0 : ℝ) 1 ∧
    ∀ (n m : ℕ) (I : FinPartnership.Instance n m), Extremal.B (1 / 2) * I.fb ≤ I.secondBest :=
  ⟨Extremal.B_half_mem_Icc, fun _ _ I => I.B_half_mul_fb_le_secondBest⟩

/-- Sanity check: the reduction to finite instances, applied at `c = B (1 / 2)`, gives the lower
bound of `rho_half_eq`. -/
example : Extremal.B (1 / 2) ≤ rho (1 / 2) :=
  le_rho_half_of_forall_instance Extremal.B_half_mem_Icc
    fun _ _ I => I.B_half_mul_fb_le_secondBest

/-- Sanity check: `rho (1 / 2)` is the infimum of a set of ratios that contains the ratio of a
pair of laws only when its first best is positive, so no quotient by `0` enters the headline. -/
example : rho (1 / 2) = sInf {x | ∃ L₀ L₁ : ValueLaw,
    0 < firstBest (1 / 2) L₀ L₁ ∧ secondBest (1 / 2) L₀ L₁ / firstBest (1 / 2) L₀ L₁ = x} :=
  rfl

/-- Sanity check: the enclosure lies strictly between the earlier bounds `7 / 8` and
`968582 / 10 ^ 6`. -/
example : (7 / 8 : ℝ) < rho (1 / 2) ∧ rho (1 / 2) < 968582 / 10 ^ 6 :=
  ⟨lt_of_lt_of_le (by norm_num) rho_half_enclosure.1,
    lt_of_le_of_lt rho_half_enclosure.2 (by norm_num)⟩

/-- Sanity check: every pair of value laws with positive first best has ratio of second best to
first best at least `968579669716 / 10 ^ 12`. -/
example (L₀ L₁ : ValueLaw) (h : 0 < firstBest (1 / 2) L₀ L₁) :
    (968579669716 / 10 ^ 12 : ℝ) ≤ secondBest (1 / 2) L₀ L₁ / firstBest (1 / 2) L₀ L₁ :=
  rho_half_enclosure.1.trans (rho_le_ratio ⟨by norm_num, by norm_num⟩ L₀ L₁ h)

/-- Sanity check: with `rho_half_eq`, the product form reads `rho (1 / 2) * FB ≤ SB` for every
pair of laws. -/
example (L₀ L₁ : ValueLaw) :
    rho (1 / 2) * firstBest (1 / 2) L₀ L₁ ≤ secondBest (1 / 2) L₀ L₁ := by
  rw [rho_half_eq]
  exact B_half_mul_firstBest_le_secondBest L₀ L₁

/-- Sanity check: the scalar inequality does not hold with `c = 1`.  Otherwise
`FinPartnership.Instance.mul_fb_le_secondBest` and the reduction to finite instances would give
`1 ≤ rho (1 / 2)`, against `rho_half_enclosure`. -/
example : ¬ ∀ k ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
    1 * Extremal.Dxy x y k ≤ Extremal.psi (x ^ k) (y ^ k) := fun h =>
  absurd ((le_rho_half_of_forall_instance ⟨zero_le_one, le_rfl⟩ fun _ _ I =>
    I.mul_fb_le_secondBest ⟨zero_le_one, le_rfl⟩ h).trans rho_half_enclosure.2) (by norm_num)

end LawTwoPartner

end Auctions
