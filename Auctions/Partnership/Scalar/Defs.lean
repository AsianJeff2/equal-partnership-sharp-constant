/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Extremal.Closed

/-!
# The scalar problem behind the sharp constant at equal shares: definitions

For `0 < k < 1` and `x ∈ [0, 1]` let `V_x` have the law of the family of
`Auctions.Partnership.Extremal.Law`: `P(V_x > t) = (x / t) ^ k` on `[x, 1)` and an atom of mass
`x ^ k` at `1`.  For independent `V_x`, `V_y` the number `Dxy x y k` is the closed form of
`(1 - k) * E|V_x + V_y - 1|`, and `psi (x ^ k) (y ^ k)` is the corresponding dual numerator.
On the diagonal `Dxy x x k = 2 * (1 - k) * FB (1 / 2) x k` and
`psi (x ^ k) (x ^ k) = 2 * (1 - k) * UB (1 / 2) x k`.
-/

open MeasureTheory Set

namespace Auctions

namespace Extremal

/-- The numerator `1 - A - B + 2 * A * B` of the scalar problem, in the atom masses. -/
noncomputable def psi (A B : ℝ) : ℝ :=
  1 - A - B + 2 * A * B

/-- The incomplete beta integral `∫ t in x..(1 - y), t ^ (-k) * (1 - t) ^ (-k)`;
`Hint x x k = betaInt x k`. -/
noncomputable def Hint (x y k : ℝ) : ℝ :=
  ∫ t in x..(1 - y), t ^ (-k) * (1 - t) ^ (-k)

/-- The denominator of the scalar problem, `(1 - k) * E|V_x + V_y - 1|` in closed form: the
overlap case `x + y < 1` and the ordered case `1 ≤ x + y`. -/
noncomputable def Dxy (x y k : ℝ) : ℝ :=
  if x + y < 1 then
    1 - k + k * (x + y) + x ^ k + y ^ k - 2 * x ^ k * (1 - y) ^ (1 - k)
      - 2 * y ^ k * (1 - x) ^ (1 - k) + 2 * (1 - k) * (x ^ k * y ^ k) * Hint x y k
  else
    x ^ k + y ^ k - k * (x + y) - 1 + k

/-- The denominator in the atom masses `A = x ^ k`, `B = y ^ k`. -/
noncomputable def DAB (A B k : ℝ) : ℝ :=
  Dxy (A ^ (1 / k)) (B ^ (1 / k)) k

theorem Hint_self (x k : ℝ) : Hint x x k = betaInt x k := rfl

end Extremal

end Auctions
