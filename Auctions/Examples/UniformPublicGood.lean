/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Examples.UniformBilateralTrade
import Auctions.PublicGood.Constant
import Auctions.PublicGood.Efficient
import Auctions.PublicGood.Limit

/-!
# Example: a public good with values uniform on `[0, 1]`

For the uniform distribution `U` on `[0, 1]` the virtual value is `ψ v = 2 * v - 1`, with mean
`0 = U.lo` and variance `1 / 3`.  So with `n ≥ 1` agents and a public good that costs `c > 0`
per agent, every incentive compatible, individually rational mechanism whose expected payments
cover the expected cost provides the good with probability at most

`1 / (3 * n * c ^ 2)`

(`PublicGood.Uniform.provisionProb_le`), which tends to zero as `n` grows
(`PublicGood.Uniform.tendsto_provisionProb_zero`).  For `c < 1 / 2`, the mean value, the
efficient rule provides the good with probability tending to one
(`PublicGood.Uniform.tendsto_provisionProb_thresholdRule`).  For instance, with a cost of
`1 / 4` per agent and `100` agents, the good is provided with probability at most `4 / 75`.

The file also shows that the hypotheses of the free-rider theorem are satisfiable: never
providing the good is such a mechanism.
-/

open MeasureTheory Filter Topology Set
open scoped ProbabilityTheory

namespace Auctions

namespace PublicGood

namespace Uniform

open BilateralTrade.Uniform (U)

/-- The virtual value of the uniform distribution is `2 * v - 1` on `[0, 1]`. -/
theorem virtualValue_one_eq {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    U.virtualValue 1 v = 2 * v - 1 := by
  rw [BilateralTrade.Uniform.virtualValue_eq 1 hv]; ring

/-- The expected virtual value is the lowest value, `0`. -/
example : ∫ v, U.virtualValue 1 v ∂U.law = 0 :=
  U.integral_virtualValue_one

/-- The mean of the uniform distribution on `[0, 1]`.

Proof sketch. `ValueDistribution.mean` unfolds to `∫ u, u ∂U.law`;
`ValueDistribution.integral_uniform_law` and `integral_id` (`norm_num`). -/
theorem mean_eq : U.mean = 1 / 2 := by
  rw [ValueDistribution.mean, ValueDistribution.integral_uniform_law, integral_id]
  norm_num

/-- The second moment of `2 * u - 1` over `[0, 1]`, by the change of variables
`x = 2 * u - 1`. -/
theorem integral_sq_two_mul_sub_one : ∫ u in (0 : ℝ)..1, (2 * u - 1) ^ 2 = 1 / 3 := by
  rw [intervalIntegral.integral_comp_mul_sub (fun x : ℝ => x ^ 2) two_ne_zero 1, integral_pow]
  norm_num

/-- **The variance of the uniform virtual value** is `1 / 3`.

Proof sketch. `U.variance_virtualValue_one` (`U.lo = 0` by `rfl`, `sub_zero`),
`ValueDistribution.integral_uniform_law`, then `intervalIntegral.integral_congr`: on
`uIcc 0 1 = Icc 0 1` (`uIcc_of_le zero_le_one`) the integrand is `(2 * u - 1) ^ 2` by
`virtualValue_one_eq`; `integral_sq_two_mul_sub_one`. -/
theorem variance_virtualValue_one : Var[U.virtualValue 1; U.law] = 1 / 3 := by
  have hlo : U.lo = 0 := rfl
  rw [U.variance_virtualValue_one, hlo, ValueDistribution.integral_uniform_law,
    ← integral_sq_two_mul_sub_one]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le zero_le_one] at hu
  simp only [sub_zero, virtualValue_one_eq hu]

variable {n : ℕ} {c : ℝ}

/-- **Headline.** With `n ≥ 1` agents whose values are uniform on `[0, 1]` and a public good
that costs `c > 0` per agent, every incentive compatible, individually rational mechanism whose
expected payments cover the expected cost provides the good with probability at most
`1 / (3 * n * c ^ 2)`.

Proof sketch. `provisionProb_le_perCapita hBIC hIR hn hc hcost` (`U.lo = 0` by `rfl`), then
`variance_virtualValue_one` and `sub_zero`; `1 / 3 / (n * c ^ 2) = 1 / (3 * n * c ^ 2)` by
`div_div` and `ring_nf` (`le_of_le_of_eq`). -/
theorem provisionProb_le {M : Mechanism (env fun _ : Fin n => U)} (hBIC : M.IsBIC)
    (hIR : M.IsIR) (hn : 0 < n) (hc : 0 < c) (hcost : CoversCost M (n * c)) :
    provisionProb (fun _ : Fin n => U) M.alloc ≤ 1 / (3 * n * c ^ 2) := by
  have hlo : U.lo = 0 := rfl
  refine (provisionProb_le_perCapita hBIC hIR hn (hlo ▸ hc) hcost).trans_eq ?_
  rw [variance_virtualValue_one, hlo, sub_zero, div_div]
  ring

/-- With `100` agents and a cost of `1 / 4` per agent, the good is provided with probability
at most `4 / 75`, although by Chebyshev's inequality providing it is efficient with
probability more than `0.98` (`PublicGood.Uniform.provisionProb_thresholdRule_hundred_gt`). -/
example {M : Mechanism (env fun _ : Fin 100 => U)} (hBIC : M.IsBIC) (hIR : M.IsIR)
    (hcost : CoversCost M ((100 : ℕ) * (1 / 4))) :
    provisionProb (fun _ : Fin 100 => U) M.alloc ≤ 4 / 75 :=
  (provisionProb_le hBIC hIR (by norm_num) (by norm_num) hcost).trans (by norm_num)

/-- With uniform values the provision probability tends to zero for every positive cost per
agent. -/
theorem tendsto_provisionProb_zero {M : ∀ n : ℕ, Mechanism (env fun _ : Fin n => U)}
    (hc : 0 < c) (hBIC : ∀ n, (M n).IsBIC) (hIR : ∀ n, (M n).IsIR)
    (hcost : ∀ n : ℕ, CoversCost (M n) (n * c)) :
    Tendsto (fun n : ℕ => provisionProb (fun _ : Fin n => U) (M n).alloc) atTop (𝓝 0) :=
  PublicGood.tendsto_provisionProb_zero hc hBIC hIR hcost

/-- With uniform values and a cost per agent below `1 / 2`, efficient provision has
probability tending to one. -/
theorem tendsto_provisionProb_thresholdRule (hc : c < 1 / 2) :
    Tendsto (fun n : ℕ => provisionProb (fun _ : Fin n => U) (thresholdRule (n * c)))
      atTop (𝓝 1) :=
  PublicGood.tendsto_provisionProb_thresholdRule (by rw [mean_eq]; exact hc)

/-- The hypotheses of the free-rider theorem are satisfiable: for every number of agents and
every cost per agent some mechanism is incentive compatible, individually rational and covers
the cost. -/
example (n : ℕ) (c : ℝ) :
    ∃ M : Mechanism (env fun _ : Fin n => U), M.IsBIC ∧ M.IsIR ∧ CoversCost M (n * c) :=
  exists_isBIC_isIR_coversCost _ _

/-- Never providing the good satisfies the hypotheses of the limit theorem, at every `n`. -/
example :
    Tendsto (fun n : ℕ => provisionProb (fun _ : Fin n => U)
      (nullMechanism fun _ : Fin n => U).alloc) atTop (𝓝 0) := by
  simp

end Uniform

end PublicGood

end Auctions
