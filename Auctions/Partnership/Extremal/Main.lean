/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Dual
import Auctions.Partnership.Extremal.FirstBest

/-!
# An upper bound on the worst-case ratio from an explicit family

For every share `q ∈ [0, 1]` and all parameters `0 < x < 1 / 2`, `0 < k < 1`,

`LawTwoPartner.rho q ≤ UB q x k / FB q x k` (`Extremal.rho_le_UB_div_FB`),

and the same bound holds for `rho (1 - q)` (`Extremal.rho_one_sub_le_UB_div_FB`).  Here `rho` is
the worst-case ratio of second-best to first-best gains over all pairs of value laws
(`Auctions.Partnership.Law.Ratio`), and `UB`, `FB` are the closed forms of
`Auctions.Partnership.Extremal.Closed`: `FB q x k` is the first best of the family and
`UB q x k` an upper bound on its second best.  Nothing is claimed here about whether the second
best of the family equals `UB q x k`.

`Extremal.B q` is the infimum of the bounds over all parameters `0 < x < 1 / 2`, `0 < k < 1`,
and `rho q ≤ B q` (`Extremal.rho_le_B`), `rho q ≤ B (1 - q)` (`Extremal.rho_le_B_one_sub`).  The
infimum is over all parameters, not only over those at which the bound is known to be the
second best of the family, so `B q` is at most the corresponding infimum over that smaller set.
-/

open MeasureTheory Function Set

namespace Auctions

namespace Extremal

open LawTwoPartner

variable {q x k : ℝ}

/-- **Headline.**  For every share `q ∈ [0, 1]` of partner `0` and all parameters
`0 < x < 1 / 2`, `0 < k < 1`, the worst-case ratio of second-best to first-best gains over all
pairs of value laws is at most `UB q x k / FB q x k`, where, with `A = x ^ k`,
`UB q x k = (A ^ 2 - q * (2 * A - 1)) / (1 - k)` and
`FB q x k = (1 - q) * meanGap x k + revGains x k` is the first best of the family. -/
theorem rho_le_UB_div_FB (hq : q ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k)
    (hk1 : k < 1) : rho q ≤ UB q x k / FB q x k := by
  have hx1 : x < 1 := by linarith
  have hF := firstBest_family hx hx1 hk hx2 hk1 q
  have hpos := FB_pos hx hx2 hk hk1 hq
  have h := rho_le_ratio hq (buyerLaw hx hx1 hk) (sellerLaw hx hx1 hk) (by rw [hF]; exact hpos)
  rw [hF] at h
  exact h.trans (div_le_div_of_nonneg_right (secondBest_le_UB hx hx1 hk hk1 hq) hpos.le)

/-- **Headline.**  The same bound at the complementary share: for `q ∈ [0, 1]`,
`0 < x < 1 / 2` and `0 < k < 1`, `rho (1 - q) ≤ UB q x k / FB q x k`. -/
theorem rho_one_sub_le_UB_div_FB (hq : q ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hx2 : x < 1 / 2)
    (hk : 0 < k) (hk1 : k < 1) : rho (1 - q) ≤ UB q x k / FB q x k := by
  rw [rho_one_sub]
  exact rho_le_UB_div_FB hq hx hx2 hk hk1

/-- The parameters of the family: `0 < x < 1 / 2` and `0 < k < 1`. -/
def params : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < 1 / 2 ∧ 0 < p.2 ∧ p.2 < 1}

/-- The infimum over all parameters `0 < x < 1 / 2`, `0 < k < 1` of the bound
`UB q x k / FB q x k`.

This is not the function `B` of the paper: there the infimum is taken only over the parameters
that are admissible for `q` (those at which the paper's parameter `alpha` is at most `1`).  The
infimum here is over a larger set of parameters, so `B q` is at most the paper's `B(q)`, and
`rho_le_B`, `rho_le_B_one_sub` imply the paper's bound `rho r ≤ B(min r (1 - r))`. -/
noncomputable def B (q : ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ => UB q p.1 p.2 / FB q p.1 p.2) '' params)

/-- The set of parameters is not empty. -/
theorem params_nonempty : params.Nonempty :=
  ⟨(1 / 4, 1 / 2), by norm_num [params]⟩

/-- For every share `q ∈ [0, 1]`, `rho q ≤ B q`: the worst-case ratio is at most the infimum of
the bounds of the family. -/
theorem rho_le_B (hq : q ∈ Icc (0 : ℝ) 1) : rho q ≤ B q := by
  refine le_csInf (params_nonempty.image _) ?_
  rintro _ ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
  exact rho_le_UB_div_FB hq h1 h2 h3 h4

/-- For every share `q ∈ [0, 1]`, `rho q ≤ B (1 - q)`: the bound of the family at the
complementary share.  With `rho_le_B`, `rho q ≤ min (B q) (B (1 - q))`. -/
theorem rho_le_B_one_sub (hq : q ∈ Icc (0 : ℝ) 1) : rho q ≤ B (1 - q) := by
  have h := rho_le_B (q := 1 - q) ⟨by linarith [hq.2], by linarith [hq.1]⟩
  rwa [rho_one_sub] at h

/-- Sanity check: `B q` is at most the bound at each parameter point, for `q ∈ [0, 1]`. -/
example (hq : q ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k) (hk1 : k < 1) :
    B q ≤ UB q x k / FB q x k :=
  csInf_le ⟨rho q, by
    rintro _ ⟨p, ⟨h1, h2, h3, h4⟩, rfl⟩
    exact rho_le_UB_div_FB hq h1 h2 h3 h4⟩ ⟨(x, k), ⟨hx, hx2, hk, hk1⟩, rfl⟩

end Extremal

end Auctions
