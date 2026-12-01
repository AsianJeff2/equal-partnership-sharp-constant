/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Partnership.Finite.Contraction.Positive
import Auctions.Partnership.Finite.Contraction.Negative

/-!
# Threshold laws are dominated by mixtures of power laws

For a dual point of a finite instance at equal shares, let `v` be the vector whose virtual
values are the indicator of the types above a threshold `j`.

* `FinPartnership.exists_measure_of_gap_pos`: if the gap at `j` is positive, the law of `v`
  under the probabilities `w` has, at every `τ`, a potential `∑ i, w i * |v i - τ|` at most the
  mixture `∫ E|V_x - τ| ∂ρ(x)` of the potentials of the power laws, for a probability measure `ρ`
  on `[0, 1]` with `∫ x ^ k ∂ρ = 1 - cum w j` (the probability of the types above `j`).
* `FinPartnership.exists_measure_of_gap_neg`: if the gap at `j` is negative, the same holds for
  `1 - v`, with `∫ x ^ k ∂ρ = cum w j`.

The statements assert that `ρ` is a probability measure on `[0, 1]`.  The proofs use measures
with finitely many atoms: at `0`, at `1` and at one point for each type of the stretch of the
threshold.  The files of the folder `Contraction`: `Block` (the block inequality for the
potential of a power law), `Atoms` and `Flow` (the atoms of a stretch and the bound of one
block), `Atomic` (finitely supported measures), `Stretch` (the mixing measure of a stretch),
`Index` (index bookkeeping), `Positive` and `Negative` (the two statements above).
-/

namespace Auctions

namespace FinPartnership

/-- With one type the only gap is zero, so neither statement applies: its threshold vector is
the indicator itself (`threshold_of_gap_eq_zero`). -/
example {w M : Fin 1 → ℝ} (hw1 : ∑ i, w i = 1) (hM : M ∈ anchors 1) : gap w M 0 = 0 :=
  gap_last (hM.2.trans hw1.symm) (i := (0 : Fin 1)) rfl

end FinPartnership

end Auctions
