/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Examples.UniformPublicGood

/-!
# Example: how likely efficient provision is with uniform values

With `n` values uniform on `[0, 1]` and a cost `c < 1 / 2` per agent, the efficient decision
provides the good with probability at least `1 - 1 / (12 * n * (1 / 2 - c) ^ 2)`
(`PublicGood.Uniform.one_sub_le_provisionProb_thresholdRule`): Chebyshev's inequality with the
variance `1 / 12` of the uniform distribution (`PublicGood.Uniform.variance_id`).  For `100`
agents and a cost of `1 / 4` per agent this is `74 / 75`, more than `98 %`
(`PublicGood.Uniform.provisionProb_thresholdRule_hundred`), while every incentive compatible,
individually rational mechanism that covers the cost provides the good with probability at
most `4 / 75` (the example in `Auctions.Examples.UniformPublicGood`).
-/

open MeasureTheory Filter Topology Set
open scoped ProbabilityTheory

namespace Auctions

namespace PublicGood

namespace Uniform

open BilateralTrade.Uniform (U)

variable {n : ℕ} {c : ℝ}

/-- The second moment of the uniform distribution on `[0, 1]`.

Proof sketch. `ValueDistribution.integral_uniform_law`, `integral_pow`, `norm_num`. -/
theorem integral_sq : ∫ v, v ^ 2 ∂U.law = 1 / 3 := by
  rw [ValueDistribution.integral_uniform_law, integral_pow]
  norm_num

/-- The variance of the uniform distribution on `[0, 1]` is `1 / 12`.

Proof sketch. `ProbabilityTheory.variance_eq_sub` (the identity is in `L²` for `U.law`: it is
bounded on `[0, 1]`, which has full measure, `U.ae_mem_Icc`, `MemLp.of_bound`), then
`integral_sq` and the mean `1 / 2` (`mean_eq`, `ValueDistribution.mean`); `norm_num`.
Alternatively `ProbabilityTheory.variance_eq_integral` with `mean_eq` and
`ValueDistribution.integral_uniform_law`, the integrand being `(v - 1 / 2) ^ 2`. -/
theorem variance_id : Var[fun v : ℝ => v; U.law] = 1 / 12 := by
  rw [ProbabilityTheory.variance_eq_sub (U.memLp_id_law 2)]
  have hmean : ∫ v, v ∂U.law = 1 / 2 := mean_eq
  have hsq : ∫ v, ((fun v : ℝ => v) ^ 2) v ∂U.law = 1 / 3 := integral_sq
  rw [hsq, hmean]
  norm_num

/-- **Headline.**  With `n ≥ 1` values uniform on `[0, 1]` and a cost `c < 1 / 2` per agent,
the efficient decision provides the good with probability at least
`1 - 1 / (12 * n * (1 / 2 - c) ^ 2)`.

Proof sketch. `provisionProb_thresholdRule`; the prior of `env fun _ : Fin n => U` is
`Measure.pi fun _ => U.law` (by `rfl`); `one_sub_le_measureReal_sum_ge hn` with `mean_eq` and
`variance_id`; then `1 / 12 / (n * d ^ 2) = 1 / (12 * n * d ^ 2)` (`div_div`, `ring_nf`). -/
theorem one_sub_le_provisionProb_thresholdRule (hn : 0 < n) (hc : c < 1 / 2) :
    1 - 1 / (12 * n * (1 / 2 - c) ^ 2) ≤
      provisionProb (fun _ : Fin n => U) (thresholdRule (n * c)) := by
  rw [provisionProb_thresholdRule]
  have h := one_sub_le_measureReal_sum_ge (F := U) hn (by rw [mean_eq]; exact hc)
  rw [variance_id, mean_eq, div_div] at h
  refine le_trans (le_of_eq ?_) h
  ring

/-- **Headline.**  With `100` agents whose values are uniform on `[0, 1]` and a cost of `1 / 4`
per agent, the efficient decision provides the good with probability at least `74 / 75`. -/
theorem provisionProb_thresholdRule_hundred :
    74 / 75 ≤ provisionProb (fun _ : Fin 100 => U) (thresholdRule ((100 : ℕ) * (1 / 4))) :=
  le_trans (by norm_num) (one_sub_le_provisionProb_thresholdRule (by norm_num) (by norm_num))

/-- With `100` agents and a cost of `1 / 4` per agent, efficient provision has probability
above `98 %`. -/
theorem provisionProb_thresholdRule_hundred_gt :
    98 / 100 < provisionProb (fun _ : Fin 100 => U) (thresholdRule ((100 : ℕ) * (1 / 4))) :=
  lt_of_lt_of_le (by norm_num) provisionProb_thresholdRule_hundred

end Uniform

end PublicGood

end Auctions
