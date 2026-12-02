/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Enclosure
import Auctions.Partnership.Scalar.Continuity

/-!
# The infimum `B (1 / 2)` is a minimum

The infimum `B (1 / 2)` of the bounds `UB (1 / 2) x k / FB (1 / 2) x k` of the family over the
parameters `0 < x < 1 / 2`, `0 < k < 1` is attained (`Extremal.B_half_isLeast`).

In the coordinates `(a, k)` with `a = x ^ k` the bound is
`diagRatio (a, k) = psi a a / DAB a a k` (`UB_div_FB_half_eq_diagRatio`).  Let `coreDiag` be
the rectangle `[163/200, 7/8] × [3/50, 1/10]`.

* Every point of `coreDiag` comes from a parameter point (`diagRatio_eq_UB_div_FB_half`),
  `diagRatio` is continuous on `coreDiag` (`continuousOn_diagRatio`) and `coreDiag` is compact,
  so `diagRatio` has a minimum on it (`exists_isMinOn_diagRatio`).
* At a parameter point whose `(a, k)` is outside `coreDiag` the bound is at least
  `968582 / 10 ^ 6` (`le_UB_div_FB_half_of_not_core`), and `coreDiag` contains a point with a
  smaller value (`diagRatio_a₁_k₁_lt`).

So the minimum over `coreDiag` is the least bound of the family
(`exists_min_UB_div_FB_half`).  Nothing is claimed here about the number of minimizers.
-/

open Set

namespace Auctions

namespace Extremal

/-- The rectangle `[163/200, 7/8] × [3/50, 1/10]` of the atom mass `a` and the exponent `k`:
the diagonal of the box of `Scalar.anti_cover`. -/
noncomputable def coreDiag : Set (ℝ × ℝ) :=
  Icc (163 / 200 : ℝ) (7 / 8) ×ˢ Icc (3 / 50 : ℝ) (1 / 10)

/-- The ratio of the scalar problem on the diagonal, in the coordinates `p = (a, k)`:
`psi a a / DAB a a k`. -/
noncomputable def diagRatio (p : ℝ × ℝ) : ℝ :=
  psi p.1 p.1 / DAB p.1 p.1 p.2

/-- `diagRatio` is continuous on `coreDiag`.

Proof sketch.  `p ↦ DAB p.1 p.1 p.2` is `continuousOn_DAB.comp` with the continuous map
`p ↦ (p.1, p.1, p.2)`, which maps `coreDiag` into `[0, 1] × [0, 1] × (0, 1)`; the composition is
identified with this function by `ContinuousOn.congr` and `Function.comp_apply`, without
unfolding `DAB`.  `p ↦ psi p.1 p.1` is a polynomial (`unfold psi; fun_prop`).
`ContinuousOn.div` with `(DAB_diag_pos_of_core hp.1 hp.2).ne'`, and `Pi.div_apply`. -/
theorem continuousOn_diagRatio : ContinuousOn diagRatio coreDiag := by
  have hmap : Continuous (fun p : ℝ × ℝ => (p.1, p.1, p.2)) := by fun_prop
  have hmaps : MapsTo (fun p : ℝ × ℝ => (p.1, p.1, p.2)) coreDiag
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    intro p hp
    have ha : p.1 ∈ Icc (163 / 200 : ℝ) (7 / 8) := hp.1
    have hk : p.2 ∈ Icc (3 / 50 : ℝ) (1 / 10) := hp.2
    have h1 : p.1 ∈ Icc (0:ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have h2 : p.2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hk.1], by linarith [hk.2]⟩
    exact ⟨h1, h1, h2⟩
  have hD : ContinuousOn (fun p : ℝ × ℝ => DAB p.1 p.1 p.2) coreDiag :=
    (continuousOn_DAB.comp hmap.continuousOn hmaps).congr fun p _ => by
      simp only [Function.comp_apply]
  have hpsi : Continuous (fun p : ℝ × ℝ => psi p.1 p.1) := by
    unfold psi
    fun_prop
  have hne : ∀ p ∈ coreDiag, DAB p.1 p.1 p.2 ≠ 0 := fun p hp =>
    (DAB_diag_pos_of_core hp.1 hp.2).ne'
  refine (hpsi.continuousOn.div hD hne).congr fun p _ => ?_
  simp only [Pi.div_apply, diagRatio]

/-- `diagRatio` has a minimum on `coreDiag`.

Proof sketch.  `coreDiag` is compact (`isCompact_Icc.prod isCompact_Icc`) and contains
`(a₁, k₁)` (`a₁_mem`, `k₁_mem`); `IsCompact.exists_isMinOn` with `continuousOn_diagRatio`, and
`isMinOn_iff`. -/
theorem exists_isMinOn_diagRatio :
    ∃ p ∈ coreDiag, ∀ q ∈ coreDiag, diagRatio p ≤ diagRatio q := by
  have hc : IsCompact coreDiag := isCompact_Icc.prod isCompact_Icc
  have hne : coreDiag.Nonempty := ⟨(a₁, k₁), a₁_mem, k₁_mem⟩
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hne continuousOn_diagRatio
  exact ⟨p, hp, fun q hq => isMinOn_iff.1 hmin q hq⟩

/-- The bound of the family at equal shares in the coordinates `(a, k) = (x ^ k, k)`: for
`0 < x < 1 / 2` and `0 < k < 1`, `UB (1 / 2) x k / FB (1 / 2) x k = diagRatio (x ^ k, k)`.

Proof sketch.  `UB_div_FB_half_eq hx hx2 hk hk1`; `diagRatio (x ^ k, k)` is
`psi (x ^ k) (x ^ k) / DAB (x ^ k) (x ^ k) k` by definition (`show`), and
`DAB_rpow hx.le hx.le hk.ne'`. -/
theorem UB_div_FB_half_eq_diagRatio {x k : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k)
    (hk1 : k < 1) : UB (1 / 2) x k / FB (1 / 2) x k = diagRatio (x ^ k, k) := by
  rw [UB_div_FB_half_eq hx hx2 hk hk1]
  show _ = psi (x ^ k) (x ^ k) / DAB (x ^ k) (x ^ k) k
  rw [DAB_rpow hx.le hx.le hk.ne']

/-- At a point `p = (a, k)` of `coreDiag`, `diagRatio p` is the bound of the family at the
parameter point `(a ^ (1 / k), k)`.

Proof sketch.  `(UB_div_FB_half_eq_of_core hp.1 hp.2).symm`. -/
theorem diagRatio_eq_UB_div_FB_half {p : ℝ × ℝ} (hp : p ∈ coreDiag) :
    diagRatio p = UB (1 / 2) (p.1 ^ (1 / p.2)) p.2 / FB (1 / 2) (p.1 ^ (1 / p.2)) p.2 := by
  exact (UB_div_FB_half_eq_of_core hp.1 hp.2).symm

/-- Outside `coreDiag` the bounds of the family are at least `968582 / 10 ^ 6`: for
`0 < x < 1 / 2` and `0 < k < 1` with `(x ^ k, k) ∉ coreDiag`,
`968582 / 10 ^ 6 ≤ UB (1 / 2) x k / FB (1 / 2) x k`.

Proof sketch.  `(le_UB_div_FB_half_iff hx hx2 hk hk1).2` and `mul_Dxy_le_psi_of_not_core le_rfl`
at `y = x`: a point of the open box `(163/200, 7/8)² × (3/50, 1/10)` on the diagonal would lie
in `coreDiag` (`Ioo_subset_Icc_self`). -/
theorem le_UB_div_FB_half_of_not_core {x k : ℝ} (hx : 0 < x) (hx2 : x < 1 / 2) (hk : 0 < k)
    (hk1 : k < 1) (h : (x ^ k, k) ∉ coreDiag) :
    968582 / 1000000 ≤ UB (1 / 2) x k / FB (1 / 2) x k := by
  refine (le_UB_div_FB_half_iff hx hx2 hk hk1).2
    (mul_Dxy_le_psi_of_not_core le_rfl ⟨hx.le, by linarith⟩ ⟨hx.le, by linarith⟩ ⟨hk, hk1⟩ ?_)
  exact fun hh => h ⟨Ioo_subset_Icc_self hh.1, Ioo_subset_Icc_self hh.2.2⟩

/-- The value of `diagRatio` at the point `(a₁, k₁)` of `coreDiag` is below `968582 / 10 ^ 6`.

Proof sketch.  `diagRatio (a₁, k₁) = UB (1 / 2) x₁ k₁ / FB (1 / 2) x₁ k₁`
(`(UB_div_FB_half_eq_of_core a₁_mem k₁_mem).symm`), which is at most `968579669717 / 10 ^ 12`
by `UB_div_FB_half_x₁_k₁_le`; `norm_num` for the comparison of the two rationals. -/
theorem diagRatio_a₁_k₁_lt : diagRatio (a₁, k₁) < 968582 / 1000000 := by
  have h : diagRatio (a₁, k₁) = UB (1 / 2) x₁ k₁ / FB (1 / 2) x₁ k₁ :=
    (UB_div_FB_half_eq_of_core a₁_mem k₁_mem).symm
  rw [h]
  exact lt_of_le_of_lt UB_div_FB_half_x₁_k₁_le (by norm_num)

/-- The bounds of the family at equal shares have a least element: there is a parameter point
`p` with `UB (1 / 2) p.1 p.2 / FB (1 / 2) p.1 p.2` at most the bound at every parameter point.

Proof sketch.  Take the minimizer `p` of `exists_isMinOn_diagRatio` and the parameter point
`(p.1 ^ (1 / p.2), p.2)` (`rpow_one_div_mem_params_of_core`); its bound is `diagRatio p`
(`diagRatio_eq_UB_div_FB_half`).  For a parameter point `(x, k)`: if `(x ^ k, k) ∈ coreDiag`,
its bound is `diagRatio (x ^ k, k)` (`UB_div_FB_half_eq_diagRatio`), at least `diagRatio p`.
Otherwise its bound is at least `968582 / 10 ^ 6` (`le_UB_div_FB_half_of_not_core`), which
exceeds `diagRatio (a₁, k₁) ≥ diagRatio p` (`diagRatio_a₁_k₁_lt`; `linarith`). -/
theorem exists_min_UB_div_FB_half :
    ∃ p ∈ params, ∀ q ∈ params,
      UB (1 / 2) p.1 p.2 / FB (1 / 2) p.1 p.2 ≤ UB (1 / 2) q.1 q.2 / FB (1 / 2) q.1 q.2 := by
  obtain ⟨p, hp, hmin⟩ := exists_isMinOn_diagRatio
  refine ⟨(p.1 ^ (1 / p.2), p.2), rpow_one_div_mem_params_of_core hp.1 hp.2, ?_⟩
  rintro ⟨x, k⟩ hq'
  have hx : 0 < x := hq'.1
  have hx2 : x < 1 / 2 := hq'.2.1
  have hk : 0 < k := hq'.2.2.1
  have hk1 : k < 1 := hq'.2.2.2
  show UB (1 / 2) (p.1 ^ (1 / p.2)) p.2 / FB (1 / 2) (p.1 ^ (1 / p.2)) p.2
    ≤ UB (1 / 2) x k / FB (1 / 2) x k
  rw [← diagRatio_eq_UB_div_FB_half hp]
  by_cases hq : (x ^ k, k) ∈ coreDiag
  · rw [UB_div_FB_half_eq_diagRatio hx hx2 hk hk1]
    exact hmin _ hq
  · have h1 := hmin (a₁, k₁) ⟨a₁_mem, k₁_mem⟩
    have h2 := diagRatio_a₁_k₁_lt
    have h3 := le_UB_div_FB_half_of_not_core hx hx2 hk hk1 hq
    linarith

/-- **Headline** The infimum `B (1 / 2)` of the bounds `UB (1 / 2) x k / FB (1 / 2) x k` of the
family over the parameters `0 < x < 1 / 2`, `0 < k < 1` is attained: `B (1 / 2)` is the least
element of the set of these bounds.

Proof sketch.  With `p` from `exists_min_UB_div_FB_half`, the bound at `p` is a least element
of the image (`mem_image_of_mem`, and the minimality after `rintro _ ⟨q, hq, rfl⟩`), and
`IsLeast.csInf_eq` identifies it with `B (1 / 2)`. -/
theorem B_half_isLeast :
    IsLeast ((fun p : ℝ × ℝ => UB (1 / 2) p.1 p.2 / FB (1 / 2) p.1 p.2) '' params)
      (B (1 / 2)) := by
  obtain ⟨p, hp, hmin⟩ := exists_min_UB_div_FB_half
  have hleast : IsLeast ((fun p : ℝ × ℝ => UB (1 / 2) p.1 p.2 / FB (1 / 2) p.1 p.2) '' params)
      (UB (1 / 2) p.1 p.2 / FB (1 / 2) p.1 p.2) :=
    ⟨mem_image_of_mem _ hp, by rintro _ ⟨q, hq, rfl⟩; exact hmin q hq⟩
  have hB : B (1 / 2) = UB (1 / 2) p.1 p.2 / FB (1 / 2) p.1 p.2 := hleast.csInf_eq
  rw [hB]
  exact hleast

/-- Sanity check: `diagRatio` in coordinates. -/
example (a k : ℝ) : diagRatio (a, k) = psi a a / DAB a a k := rfl

/-- Sanity check: a point of `coreDiag`. -/
example : ((169 / 200 : ℝ), (2 / 25 : ℝ)) ∈ coreDiag :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

/-- Sanity check: the two readings of `B_half_isLeast`: the infimum is a value of the bound at
a parameter point, and it is at most the bound at every parameter point. -/
example : (∃ p ∈ params, UB (1 / 2) p.1 p.2 / FB (1 / 2) p.1 p.2 = B (1 / 2)) ∧
    ∀ p ∈ params, B (1 / 2) ≤ UB (1 / 2) p.1 p.2 / FB (1 / 2) p.1 p.2 :=
  ⟨B_half_isLeast.1, fun _ hp => B_half_isLeast.2 (mem_image_of_mem _ hp)⟩

end Extremal

end Auctions
