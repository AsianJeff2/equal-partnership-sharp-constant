/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Scalar.Derivatives
import Auctions.Partnership.Scalar.JDerivK

/-!
# The derivative in `k` of the denominator `DAB` on the overlap region

Notation: `0 < k < 1`, atom masses `A`, `B ∈ (0, 1)` held fixed, `x = A ^ (1 / k)`,
`y = B ^ (1 / k)`, `H = Extremal.Hint x y k` and `H_k = Extremal.HintK x y k`.  On the overlap
region `x + y < 1` the denominator is given by the formula `Extremal.DABov`
(`Extremal.DAB_eq_of_overlap`), and this file proves that its derivative in `k` is

`DABk A B k = x + y - 1 - (x * log A + y * log B) / k
  + 2 * A * (1 - y) ^ (1 - k) * log (1 - y) + 2 * B * (1 - x) ^ (1 - k) * log (1 - x)
  + 2 * A * B * ((1 - k) * H_k - H)`

(`Extremal.hasDerivAt_DAB_k`).  The lower ends depend on `k` with `dx/dk = -x * log A / k ^ 2`
(`Extremal.hasDerivAt_rpow_one_div_k`).  The terms that this dependence contributes through
`(1 - x) ^ (1 - k)` and through the lower limit of `H` cancel, because `x ^ (-k) = A⁻¹`; the
same holds for `y`.

The formula `DABov` is differentiated in three pieces: `Extremal.hasDerivAt_DABov_half_k`
(twice, with `A` and `B` exchanged) and `Extremal.hasDerivAt_mul_Hint_rpow_k`, which uses the
derivative of `Hint` with endpoints depending on the parameter
(`Extremal.hasDerivAt_Hint_comp_k`).  The derivative of the formula
(`Extremal.hasDerivAt_DABov_k`) needs no overlap condition; the condition is used to identify
`DAB` with `DABov` near `k` (`Extremal.eventually_DAB_eq_DABov`).
-/

open MeasureTheory Set Filter

open scoped Topology

namespace Auctions

namespace Extremal

/-- The derivative in `k` of `DAB A B k` on the overlap region (`hasDerivAt_DAB_k`), with
`x = A ^ (1 / k)`, `y = B ^ (1 / k)`:
`x + y - 1 - (x * log A + y * log B) / k + 2 * A * (1 - y) ^ (1 - k) * log (1 - y)
  + 2 * B * (1 - x) ^ (1 - k) * log (1 - x) + 2 * A * B * ((1 - k) * HintK x y k - Hint x y k)`. -/
noncomputable def DABk (A B k : ℝ) : ℝ :=
  let x := A ^ (1 / k); let y := B ^ (1 / k)
  x + y - 1 - (x * Real.log A + y * Real.log B) / k
    + 2 * A * (1 - y) ^ (1 - k) * Real.log (1 - y) + 2 * B * (1 - x) ^ (1 - k) * Real.log (1 - x)
    + 2 * A * B * ((1 - k) * HintK x y k - Hint x y k)

/-- The definition of `DABk` with the abbreviations `x`, `y` written out. -/
theorem DABk_eq (A B k : ℝ) :
    DABk A B k = A ^ (1 / k) + B ^ (1 / k) - 1
      - (A ^ (1 / k) * Real.log A + B ^ (1 / k) * Real.log B) / k
      + 2 * A * (1 - B ^ (1 / k)) ^ (1 - k) * Real.log (1 - B ^ (1 / k))
      + 2 * B * (1 - A ^ (1 / k)) ^ (1 - k) * Real.log (1 - A ^ (1 / k))
      + 2 * A * B * ((1 - k) * HintK (A ^ (1 / k)) (B ^ (1 / k)) k
        - Hint (A ^ (1 / k)) (B ^ (1 / k)) k) :=
  rfl

/-- Sanity check: exchanging `A` and `B` in `DABk` exchanges the arguments of the two integrals
and changes nothing else. -/
example (A B k : ℝ) (h₁ : HintK (B ^ (1 / k)) (A ^ (1 / k)) k = HintK (A ^ (1 / k)) (B ^ (1 / k)) k)
    (h₂ : Hint (B ^ (1 / k)) (A ^ (1 / k)) k = Hint (A ^ (1 / k)) (B ^ (1 / k)) k) :
    DABk B A k = DABk A B k := by
  rw [DABk_eq, DABk_eq, h₁, h₂]
  ring

/-- The derivative in `k` of the lower end `x = A ^ (1 / k)` at a fixed atom mass `A > 0`:
`-(x * log A / k ^ 2)`.

Proof sketch.  `κ ↦ 1 / κ` has derivative `-1 / k ^ 2` at `k ≠ 0` (`hasDerivAt_inv hk` with
`one_div`, or `(hasDerivAt_id' k).inv hk`).  `HasDerivAt.const_rpow hA` gives the derivative
`A ^ (1 / k) * log A * (-1 / k ^ 2)` (up to the form of the inner derivative);
`convert … using 1`, `field_simp`/`ring`. -/
theorem hasDerivAt_rpow_one_div_k {A k : ℝ} (hA : 0 < A) (hk : k ≠ 0) :
    HasDerivAt (fun κ : ℝ => A ^ (1 / κ)) (-(A ^ (1 / k) * Real.log A / k ^ 2)) k := by
  have h1 : HasDerivAt (fun κ : ℝ => 1 / κ) (-(1 / k ^ 2)) k := by
    simpa [one_div] using hasDerivAt_inv hk
  convert h1.const_rpow hA using 1
  ring

/-- The derivative in `k` of `(1 - y) ^ (1 - k)` with `y = B ^ (1 / k)` at a fixed atom mass
`B ∈ (0, 1)`: `(1 - k) * (1 - y) ^ (-k) * (y * log B / k ^ 2) - (1 - y) ^ (1 - k) * log (1 - y)`.

Proof sketch.  `f κ = 1 - B ^ (1 / κ)` has derivative `y * log B / k ^ 2`
(`hasDerivAt_rpow_one_div_k`, `HasDerivAt.const_sub`, `neg_neg`) and `f k > 0`
(`rpow_one_div_mem_Ioo`); `g κ = 1 - κ` has derivative `-1`.  `HasDerivAt.rpow hf hg` gives
`f' * g k * f k ^ (g k - 1) + g' * f k ^ g k * log (f k)`; rewrite the exponent
`1 - k - 1 = -k` and finish with `convert … using 1; ring`. -/
theorem hasDerivAt_one_sub_rpow_k {B k : ℝ} (hk : 0 < k) (hB : B ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun κ : ℝ => (1 - B ^ (1 / κ)) ^ (1 - κ))
      ((1 - k) * (1 - B ^ (1 / k)) ^ (-k) * (B ^ (1 / k) * Real.log B / k ^ 2)
        - (1 - B ^ (1 / k)) ^ (1 - k) * Real.log (1 - B ^ (1 / k))) k := by
  have hy := rpow_one_div_mem_Ioo hk hB
  have hf : HasDerivAt (fun κ : ℝ => 1 - B ^ (1 / κ)) (B ^ (1 / k) * Real.log B / k ^ 2) k := by
    convert (hasDerivAt_rpow_one_div_k hB.1 hk.ne').const_sub 1 using 1
    ring
  have hg : HasDerivAt (fun κ : ℝ => 1 - κ) (-1) k := by
    convert (hasDerivAt_id' k).const_sub 1 using 1
  have h := hf.rpow hg (by linarith [hy.2])
  convert h using 1
  rw [show 1 - k - 1 = -k by ring]
  ring

/-- The derivative in `k` of `Hint x y k` with `x = A ^ (1 / k)`, `y = B ^ (1 / k)` at fixed
atom masses: `HintK x y k + (1 - x) ^ (-k) * (x * log A / k ^ 2) / A
  + (1 - y) ^ (-k) * (y * log B / k ^ 2) / B`.

Proof sketch.  `hasDerivAt_Hint_comp_k hk.2` with `u κ = A ^ (1 / κ)`, `v κ = B ^ (1 / κ)`,
whose derivatives are given by `hasDerivAt_rpow_one_div_k` and whose values at `k` lie in
`(0, 1)` (`rpow_one_div_mem_Ioo`).  Rewrite `x ^ (-k) = A⁻¹` and `y ^ (-k) = B⁻¹`
(`rpow_one_div_rpow_neg hk.1.ne'`), then `convert … using 1` and `field_simp`/`ring`. -/
theorem hasDerivAt_Hint_rpow_k {A B k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun κ : ℝ => Hint (A ^ (1 / κ)) (B ^ (1 / κ)) κ)
      (HintK (A ^ (1 / k)) (B ^ (1 / k)) k
        + (1 - A ^ (1 / k)) ^ (-k) * (A ^ (1 / k) * Real.log A / k ^ 2) / A
        + (1 - B ^ (1 / k)) ^ (-k) * (B ^ (1 / k) * Real.log B / k ^ 2) / B) k := by
  have hx := rpow_one_div_mem_Ioo hk.1 hA
  have hy := rpow_one_div_mem_Ioo hk.1 hB
  have h := hasDerivAt_Hint_comp_k hk.2 (hasDerivAt_rpow_one_div_k hA.1 hk.1.ne')
    (hasDerivAt_rpow_one_div_k hB.1 hk.1.ne') hx hy
  convert h using 1
  rw [rpow_one_div_rpow_neg hk.1.ne' hA.1.le, rpow_one_div_rpow_neg hk.1.ne' hB.1.le]
  have hA0 : A ≠ 0 := hA.1.ne'
  have hB0 : B ≠ 0 := hB.1.ne'
  field_simp
  ring

/-- The derivative in `k` of the part of the overlap formula `DABov` that contains
`x = A ^ (1 / k)` outside the integral: `κ ↦ κ * x κ - 2 * B * (1 - x κ) ^ (1 - κ)` has
derivative `x - x * log A / k
  - 2 * B * ((1 - k) * (1 - x) ^ (-k) * (x * log A / k ^ 2) - (1 - x) ^ (1 - k) * log (1 - x))`.
Nothing is assumed about `B`.

Proof sketch.  `(hasDerivAt_id' k).mul (hasDerivAt_rpow_one_div_k hA.1 hk.ne')` for the first
term (derivative `1 * x + k * -(x * log A / k ^ 2)`), and
`(hasDerivAt_one_sub_rpow_k hk hA).const_mul (2 * B)` for the second; `HasDerivAt.sub`,
`convert … using 1`, `field_simp`, `ring`. -/
theorem hasDerivAt_DABov_half_k {A B k : ℝ} (hk : 0 < k) (hA : A ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun κ : ℝ => κ * A ^ (1 / κ) - 2 * B * (1 - A ^ (1 / κ)) ^ (1 - κ))
      (A ^ (1 / k) - A ^ (1 / k) * Real.log A / k
        - 2 * B * ((1 - k) * (1 - A ^ (1 / k)) ^ (-k) * (A ^ (1 / k) * Real.log A / k ^ 2)
          - (1 - A ^ (1 / k)) ^ (1 - k) * Real.log (1 - A ^ (1 / k)))) k := by
  have h1 := (hasDerivAt_id' k).mul (hasDerivAt_rpow_one_div_k hA.1 hk.ne')
  have h2 := (hasDerivAt_one_sub_rpow_k hk hA).const_mul (2 * B)
  convert h1.sub h2 using 1
  field_simp
  ring

/-- The derivative in `k` of the integral term `2 * (1 - k) * A * B * Hint x y k` of the overlap
formula, at fixed atom masses:
`2 * A * B * ((1 - k) * HintK x y k - Hint x y k)
  + 2 * (1 - k) * B * (1 - x) ^ (-k) * (x * log A / k ^ 2)
  + 2 * (1 - k) * A * (1 - y) ^ (-k) * (y * log B / k ^ 2)`.

Proof sketch.  `κ ↦ 2 * (1 - κ) * A * B` has derivative `-(2 * A * B)`
(`((hasDerivAt_id' k).const_sub 1).const_mul 2`, `HasDerivAt.mul_const`); multiply with
`hasDerivAt_Hint_rpow_k` by `HasDerivAt.mul`.  `convert … using 1`, `field_simp` (`A ≠ 0`,
`B ≠ 0`), `ring`. -/
theorem hasDerivAt_mul_Hint_rpow_k {A B k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun κ : ℝ => 2 * (1 - κ) * A * B * Hint (A ^ (1 / κ)) (B ^ (1 / κ)) κ)
      (2 * A * B * ((1 - k) * HintK (A ^ (1 / k)) (B ^ (1 / k)) k
          - Hint (A ^ (1 / k)) (B ^ (1 / k)) k)
        + 2 * (1 - k) * B * (1 - A ^ (1 / k)) ^ (-k) * (A ^ (1 / k) * Real.log A / k ^ 2)
        + 2 * (1 - k) * A * (1 - B ^ (1 / k)) ^ (-k) * (B ^ (1 / k) * Real.log B / k ^ 2)) k := by
  have hc : HasDerivAt (fun κ : ℝ => 2 * (1 - κ) * A * B) (-(2 * A * B)) k := by
    have := ((((hasDerivAt_id' k).const_sub 1).const_mul 2).mul_const A).mul_const B
    convert this using 1
    ring
  have h := hc.mul (hasDerivAt_Hint_rpow_k hk hA hB)
  convert h using 1
  have hA0 : A ≠ 0 := hA.1.ne'
  have hB0 : B ≠ 0 := hB.1.ne'
  field_simp
  ring

/-- The derivative in `k` of the overlap formula `DABov A B k` at fixed atom masses
`A, B ∈ (0, 1)` is `DABk A B k`.  No overlap condition is needed for the formula.

Proof sketch.  `DABov A B κ` is the sum of `1 - κ + A + B`, of
`κ * x κ - 2 * B * (1 - x κ) ^ (1 - κ)`, of the same expression with `A` and `B` exchanged, and
of `2 * (1 - κ) * A * B * Hint (x κ) (y κ) κ` (`funext`, `unfold DABov`, `ring`).  Add
`hasDerivAt_DABov_half_k hk.1 hA` (with `B`), `hasDerivAt_DABov_half_k hk.1 hB` (with `A`),
`hasDerivAt_mul_Hint_rpow_k` and the derivative `-1` of the first summand.  In the sum the
terms with `(1 - x) ^ (-k)` and `(1 - y) ^ (-k)` cancel; `convert … using 1`, `rw [DABk_eq]`,
`ring`. -/
theorem hasDerivAt_DABov_k {A B k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun κ : ℝ => DABov A B κ) (DABk A B k) k := by
  have e : (fun κ : ℝ => DABov A B κ) = fun κ => ((1 - κ + A + B)
      + (κ * A ^ (1 / κ) - 2 * B * (1 - A ^ (1 / κ)) ^ (1 - κ))
      + (κ * B ^ (1 / κ) - 2 * A * (1 - B ^ (1 / κ)) ^ (1 - κ)))
      + 2 * (1 - κ) * A * B * Hint (A ^ (1 / κ)) (B ^ (1 / κ)) κ := by
    funext κ
    unfold DABov
    ring
  rw [e]
  have h0 : HasDerivAt (fun κ : ℝ => 1 - κ + A + B) (-1) k := by
    convert (((hasDerivAt_id' k).const_sub 1).add_const A).add_const B using 1
  convert ((h0.add (hasDerivAt_DABov_half_k (B := B) hk.1 hA)).add
    (hasDerivAt_DABov_half_k (B := A) hk.1 hB)).add (hasDerivAt_mul_Hint_rpow_k hk hA hB) using 1
  rw [DABk_eq]
  ring

/-- Near a parameter `k > 0` at which the overlap condition holds, `DAB` is given by the
overlap formula.

Proof sketch.  `κ ↦ A ^ (1 / κ) + B ^ (1 / κ)` is continuous at `k`
(`(hasDerivAt_rpow_one_div_k hA hk.ne').continuousAt`, `ContinuousAt.add`), so the condition
`A ^ (1 / κ) + B ^ (1 / κ) < 1` holds near `k` (`h.eventually (gt_mem_nhds hov)` for the
continuity statement `h`, as in `eventually_overlap`), and `κ ≠ 0` near `k`
(`eventually_ne_nhds hk.ne'`).
`filter_upwards` with both and apply `DAB_eq_of_overlap`. -/
theorem eventually_DAB_eq_DABov {A B k : ℝ} (hk : 0 < k) (hA : 0 < A) (hB : 0 < B)
    (hov : A ^ (1 / k) + B ^ (1 / k) < 1) :
    (fun κ : ℝ => DAB A B κ) =ᶠ[𝓝 k] fun κ => DABov A B κ := by
  have hc : ContinuousAt (fun κ : ℝ => A ^ (1 / κ) + B ^ (1 / κ)) k :=
    (hasDerivAt_rpow_one_div_k hA hk.ne').continuousAt.add
      (hasDerivAt_rpow_one_div_k hB hk.ne').continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds hov), eventually_ne_nhds hk.ne'] with κ h1 h2
  exact DAB_eq_of_overlap h2 hA.le hB.le h1

/-- **Headline.** The derivative in `k` of the denominator of the scalar problem at fixed atom
masses, on the overlap region: for `0 < k < 1`, `A, B ∈ (0, 1)` and
`A ^ (1 / k) + B ^ (1 / k) < 1`, the function `κ ↦ DAB A B κ` has derivative `DABk A B k` at
`k`, where with `x = A ^ (1 / k)`, `y = B ^ (1 / k)`

`DABk A B k = x + y - 1 - (x * log A + y * log B) / k
  + 2 * A * (1 - y) ^ (1 - k) * log (1 - y) + 2 * B * (1 - x) ^ (1 - k) * log (1 - x)
  + 2 * A * B * ((1 - k) * HintK x y k - Hint x y k)`.

Proof.  Near `k` the function is the overlap formula (`eventually_DAB_eq_DABov`), whose
derivative is `hasDerivAt_DABov_k`. -/
theorem hasDerivAt_DAB_k {A B k : ℝ} (hk : k ∈ Ioo (0:ℝ) 1) (hA : A ∈ Ioo (0:ℝ) 1)
    (hB : B ∈ Ioo (0:ℝ) 1) (hov : A ^ (1 / k) + B ^ (1 / k) < 1) :
    HasDerivAt (fun κ => DAB A B κ) (DABk A B k) k :=
  (hasDerivAt_DABov_k hk hA hB).congr_of_eventuallyEq
    (eventually_DAB_eq_DABov hk.1 hA.1 hB.1 hov)

end Extremal

end Auctions
