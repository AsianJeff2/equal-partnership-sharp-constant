/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.HalfEfficiency.TightFamily
import Auctions.Probability.Reflect
import Auctions.BilateralTrade.VirtualSurplus

/-!
# The tight pair of distributions

For parameters `0 < a < 1`, `0 < η` and `0 < d < 1 / 2` (a `BilateralTrade.TightParams`), the
seller's cost has the density `tightPdf a η d` on `[0, 1]` and the buyer's value is the reflection
`b = 1 - s'` of an independent copy.  On `[d, 1]` the seller's virtual cost at the multiplier `a`
is the constant `1 + η`, above every value of the buyer; on `[0, 1 - d]` the buyer's virtual value
at `a` is the constant `-η`, below every cost of the seller.  Hence the virtual gain at `a` is
nonpositive unless the cost is below `d` and the value above `1 - d`.

This is the extremal family of Liu, Qin, Ren and Wang (arXiv:2606.03849) with its two atoms (at
cost `0` and at value `1`) replaced by triangular densities of width `d`, which puts it inside the
library's class `ValueDistribution`.

## Main definitions

* `BilateralTrade.TightParams`, `BilateralTrade.TightParams.seller`,
  `BilateralTrade.TightParams.buyer`, `BilateralTrade.TightParams.ofSq` (the choice `η = d ^ 2`).

## Main statements

* `BilateralTrade.TightParams.cdf_seller`, `BilateralTrade.TightParams.cdf_buyer`.
* `BilateralTrade.TightParams.virtualCost_seller`: constant `1 + η` on `[d, 1]`.
* `BilateralTrade.TightParams.virtualValue_buyer`: constant `-η` on `[0, 1 - d]`.
* `BilateralTrade.TightParams.virtualGain_nonpos`, `BilateralTrade.TightParams.virtualGain_le_one`.
-/

open MeasureTheory Function Set

namespace Auctions

namespace BilateralTrade

/-- Parameters of the tight pair: the multiplier `a ∈ (0, 1)`, the shift `η > 0` and the width
`d ∈ (0, 1 / 2)` of the smeared atoms. -/
structure TightParams where
  /-- The multiplier, and the exponent of `tightPhi`. -/
  a : ℝ
  /-- The shift: `tightPhi a η s = (η / (η + 1 - s)) ^ a`. -/
  η : ℝ
  /-- The width of the triangular densities replacing the atoms. -/
  d : ℝ
  a_pos : 0 < a
  a_lt_one : a < 1
  η_pos : 0 < η
  d_pos : 0 < d
  d_lt_half : d < 1 / 2

namespace TightParams

variable (P : TightParams)

theorem d_lt_one : P.d < 1 :=
  P.d_lt_half.trans (by norm_num)

theorem d_le_one_sub : P.d ≤ 1 - P.d := by
  linarith [P.d_lt_half]

/-- The seller of the tight pair: cost in `[0, 1]` with density `tightPdf a η d`. -/
noncomputable def seller : ValueDistribution where
  lo := 0
  hi := 1
  lo_lt_hi := zero_lt_one
  pdf := tightPdf P.a P.η P.d
  continuousOn_pdf := continuousOn_tightPdf P.η_pos
  pdf_pos _ hs := tightPdf_pos P.a_pos P.η_pos hs
  integral_pdf := integral_tightPdf_one P.η_pos P.d_pos P.d_lt_one.le

/-- The buyer of the tight pair: the reflection `b = 1 - s` of the seller. -/
noncomputable def buyer : ValueDistribution :=
  P.seller.reflect 1

/-- The parameters with `η = d ^ 2`, for which the ratio of the two benchmarks tends to
`2 ^ (1 - a) / 2` as `d → 0`. -/
def ofSq (a d : ℝ) (ha : 0 < a) (ha1 : a < 1) (hd : 0 < d) (hd2 : d < 1 / 2) : TightParams where
  a := a
  η := d ^ 2
  d := d
  a_pos := ha
  a_lt_one := ha1
  η_pos := pow_pos hd 2
  d_pos := hd
  d_lt_half := hd2

@[simp] theorem seller_lo : P.seller.lo = 0 := rfl
@[simp] theorem seller_hi : P.seller.hi = 1 := rfl
@[simp] theorem seller_pdf : P.seller.pdf = tightPdf P.a P.η P.d := rfl
@[simp] theorem buyer_lo : P.buyer.lo = 0 := by simp [buyer]
@[simp] theorem buyer_hi : P.buyer.hi = 1 := by simp [buyer]

/-- The type box of the tight pair is the unit square. -/
theorem mem_typeBox_iff {θ : Fin 2 → ℝ} :
    θ ∈ (env P.seller P.buyer).typeBox ↔ θ 0 ∈ Icc (0 : ℝ) 1 ∧ θ 1 ∈ Icc (0 : ℝ) 1 := by
  rw [BilateralTrade.mem_typeBox_iff, seller_lo, seller_hi, buyer_lo, buyer_hi]

variable {P} {s b : ℝ}

/-- The seller's distribution function. -/
theorem cdf_seller (hs : s ∈ Icc (0 : ℝ) 1) : P.seller.cdf s = tightCdf P.a P.η P.d s :=
  (P.seller.cdf_eq_integral hs).trans (integral_tightPdf P.η_pos P.d_pos hs)

/-- On `[d, 1]` the seller's distribution function is `tightPhi`. -/
theorem cdf_seller_of_le (hs : s ∈ Icc P.d 1) : P.seller.cdf s = tightPhi P.a P.η s := by
  rw [cdf_seller ⟨P.d_pos.le.trans hs.1, hs.2⟩, tightCdf_of_le hs.1]

/-- On `[d, 1]` the seller's lower hazard term is `(η + 1 - s) / a`.

Proof sketch.  With `hs' : s ∈ Icc P.seller.lo P.seller.hi` (that is, `Icc 0 1`),
`ValueDistribution.lowerHazard_of_mem hs'`, `cdf_seller_of_le hs`, `seller_pdf` and
`tightPdf_of_le hs.1` give `tightPhi a η s / (a * tightPhi a η s / (η + 1 - s))`.  Cancel with
`field_simp`, using `(tightPhi_pos P.η_pos _).ne'`, `P.a_pos.ne'` and `η + 1 - s ≠ 0`
(`s ≤ 1 < η + 1`). -/
theorem lowerHazard_seller (hs : s ∈ Icc P.d 1) :
    P.seller.lowerHazard s = (P.η + 1 - s) / P.a := by
  have hs' : s ∈ Icc P.seller.lo P.seller.hi := ⟨P.d_pos.le.trans hs.1, hs.2⟩
  have hne : P.η + 1 - s ≠ 0 := by linarith [P.η_pos, hs.2]
  have hΦ := (tightPhi_pos (a := P.a) P.η_pos (s := s) (by linarith [P.η_pos, hs.2])).ne'
  rw [ValueDistribution.lowerHazard_of_mem hs', cdf_seller_of_le hs, seller_pdf,
    tightPdf_of_le hs.1]
  field_simp [P.a_pos.ne']

/-- **The seller's virtual cost is constant.**  On `[d, 1]` the virtual cost at the multiplier
`a` equals `1 + η`. -/
theorem virtualCost_seller (hs : s ∈ Icc P.d 1) : P.seller.virtualCost P.a s = 1 + P.η := by
  rw [ValueDistribution.virtualCost_def, lowerHazard_seller hs, mul_div_cancel₀ _ P.a_pos.ne']
  ring

/-- The buyer's distribution function.

Proof sketch.  `P.buyer = P.seller.reflect 1`; `ValueDistribution.cdf_reflect` (the hypothesis is
`hb` after `buyer_lo`, `buyer_hi`) gives `1 - P.seller.cdf (1 - b)`, and `cdf_seller` applies
since `1 - b ∈ Icc 0 1`. -/
theorem cdf_buyer (hb : b ∈ Icc (0 : ℝ) 1) :
    P.buyer.cdf b = 1 - tightCdf P.a P.η P.d (1 - b) := by
  have hb' : b ∈ Icc (P.seller.reflect 1).lo (P.seller.reflect 1).hi := by
    simpa [buyer] using hb
  rw [buyer, ValueDistribution.cdf_reflect hb', cdf_seller ⟨by linarith [hb.2], by linarith [hb.1]⟩]

/-- On `[0, 1 - d]` the buyer's survival function is `tightPhi` at the reflected point. -/
theorem one_sub_cdf_buyer (hb : b ∈ Icc (0 : ℝ) (1 - P.d)) :
    1 - P.buyer.cdf b = tightPhi P.a P.η (1 - b) := by
  rw [cdf_buyer ⟨hb.1, hb.2.trans (by linarith [P.d_pos])⟩, sub_sub_cancel,
    tightCdf_of_le (by linarith [hb.2])]

/-- **The buyer's virtual value is constant.**  On `[0, 1 - d]` the virtual value at the
multiplier `a` equals `-η`.

Proof sketch.  `ValueDistribution.virtualValue_reflect P.a hb'` with
`hb' : b ∈ Icc P.buyer.lo P.buyer.hi` gives `1 - P.seller.virtualCost P.a (1 - b)`; since
`1 - b ∈ Icc P.d 1`, `virtualCost_seller` evaluates it as `1 - (1 + η) = -η`. -/
theorem virtualValue_buyer (hb : b ∈ Icc (0 : ℝ) (1 - P.d)) :
    P.buyer.virtualValue P.a b = -P.η := by
  have hb' : b ∈ Icc (P.seller.reflect 1).lo (P.seller.reflect 1).hi := by
    simp only [ValueDistribution.reflect_lo, ValueDistribution.reflect_hi, seller_lo, seller_hi]
    exact ⟨by linarith [hb.1], by linarith [hb.2, P.d_pos]⟩
  rw [buyer, ValueDistribution.virtualValue_reflect P.a hb',
    virtualCost_seller ⟨by linarith [hb.2], by linarith [hb.1]⟩]
  ring

variable {θ : Fin 2 → ℝ}

/-- On the unit square the virtual gain at the multiplier `a` is at most `1`.

Proof sketch.  Unfold `virtualGain`.  `ValueDistribution.virtualValue_le P.a_pos.le (θ 1)` and
`θ 1 ≤ 1` bound the virtual value by `1`; `ValueDistribution.le_virtualCost P.a_pos.le (θ 0)` and
`0 ≤ θ 0` bound the virtual cost below by `0` (`(mem_typeBox_iff P).mp hθ`); `linarith`. -/
theorem virtualGain_le_one (hθ : θ ∈ (env P.seller P.buyer).typeBox) :
    virtualGain P.seller P.buyer P.a θ ≤ 1 := by
  obtain ⟨h0, h1⟩ := (mem_typeBox_iff P).mp hθ
  rw [virtualGain]
  linarith [P.buyer.virtualValue_le P.a_pos.le (θ 1), P.seller.le_virtualCost P.a_pos.le (θ 0),
    h0.1, h1.2]

/-- **Sign of the virtual gain.**  On the unit square the virtual gain at the multiplier `a` is
nonpositive unless the seller's cost is below `d` and the buyer's value is above `1 - d`.

Proof sketch.  Unfold `virtualGain` and use `(mem_typeBox_iff P).mp hθ`.  If `P.d ≤ θ 0`, the
virtual cost is `1 + η` (`virtualCost_seller`) and the virtual value is at most `θ 1 ≤ 1`
(`ValueDistribution.virtualValue_le P.a_pos.le`); the difference is at most `-η ≤ 0`.  If
`θ 1 ≤ 1 - P.d`, the virtual value is `-η` (`virtualValue_buyer`) and the virtual cost is at
least `θ 0 ≥ 0` (`ValueDistribution.le_virtualCost P.a_pos.le`); again the difference is at most
`-η ≤ 0` (`P.η_pos`, `linarith`). -/
theorem virtualGain_nonpos (hθ : θ ∈ (env P.seller P.buyer).typeBox)
    (h : P.d ≤ θ 0 ∨ θ 1 ≤ 1 - P.d) : virtualGain P.seller P.buyer P.a θ ≤ 0 := by
  obtain ⟨h0, h1⟩ := (mem_typeBox_iff P).mp hθ
  rw [virtualGain]
  rcases h with h | h
  · rw [virtualCost_seller ⟨h, h0.2⟩]
    linarith [P.buyer.virtualValue_le P.a_pos.le (θ 1), h1.2, P.η_pos]
  · rw [virtualValue_buyer ⟨h1.1, h⟩]
    linarith [P.seller.le_virtualCost P.a_pos.le (θ 0), h0.1, P.η_pos]

end TightParams

end BilateralTrade

end Auctions
