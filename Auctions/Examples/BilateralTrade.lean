/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.Mechanism.Value

/-!
# Example: bilateral trade

A seller (agent `0`) owns an object and a buyer (agent `1`) may acquire it.  Both types are
uniform on `[0, 1]`.  The alternatives are `true` (trade) and `false` (no trade).  Values are
net of the status quo: trade is worth `-t` to a seller of type `t` and `t` to a buyer of type
`t`; no trade is worth `0` to both.

This instance shows that the hypotheses of `Auctions.Environment` are satisfiable and that
values and welfare unfold as intended.
-/

open MeasureTheory Set

namespace Auctions

/-- The bilateral trade environment with types uniform on `[0, 1]`. -/
noncomputable def bilateralTrade : Environment (Fin 2) Bool where
  lo _ := 0
  hi _ := 1
  μ _ := volume.restrict (Icc 0 1)
  isProbabilityMeasure_μ _ := ⟨by simp⟩
  μ_Icc _ := by simp
  q i x := if x then (if i = 0 then -1 else 1) else 0
  c _ _ := 0
  measurable_q _ := measurable_of_countable _
  measurable_c _ := measurable_const
  bounded_q _ := ⟨1, fun x => by split_ifs <;> simp⟩
  bounded_c _ := ⟨0, fun _ => by simp⟩

example (t : ℝ) : bilateralTrade.value 0 true t = -t := by
  simp [Environment.value, bilateralTrade]

example (t : ℝ) : bilateralTrade.value 1 true t = t := by
  simp [Environment.value, bilateralTrade]

example (i : Fin 2) (t : ℝ) : bilateralTrade.value i false t = 0 := by
  simp [Environment.value, bilateralTrade]

/-- The welfare of trade is the buyer's type minus the seller's type. -/
example (θ : Fin 2 → ℝ) : bilateralTrade.welfare true θ = θ 1 - θ 0 := by
  simp [Environment.welfare, Environment.value, bilateralTrade, Fin.sum_univ_two]
  ring

/-- Trading exactly when the buyer's type exceeds the seller's is efficient. -/
example : bilateralTrade.IsEfficient fun θ => decide (θ 0 ≤ θ 1) := by
  intro θ _ x
  by_cases h : θ 0 ≤ θ 1 <;> cases x <;>
    simp [Environment.welfare, Environment.value, bilateralTrade, Fin.sum_univ_two, h]
  linarith

end Auctions
