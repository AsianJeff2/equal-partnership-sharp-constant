/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions.PublicGood.General.Limit
import Auctions.PublicGood.MailathPostlewaite

/-!
# The continuous case of the hazard-law setting

For value distributions with continuous positive densities (`ValueDistribution`) the
hazard-law setting of `Auctions.PublicGood.General.Revenue` is the setting of
`Auctions.PublicGood.Basic`: with the hazard laws `(F i).toHazardLaw`, the environment, the
provision probability and the budget constraint are the same by definition
(`General.env_toHazardLaw`, `General.provisionProb_toHazardLaw`,
`General.coversCost_toHazardLaw_iff`), and so is the expected virtual surplus
(`General.virtualSurplus_toHazardLaw`).  In particular the bound of `General.provisionProb_le`
specializes to the bound of `PublicGood.provisionProb_le`
(`General.provisionProb_le_of_valueDistribution`), and the maximum provision probability is
`PublicGood.maxProvisionProb` (`General.maxProvisionProb_toHazardLaw`), so the limit of
`General.tendsto_maxProvisionProb_zero_of_variance_le` applies to it
(`General.tendsto_maxProvisionProb_zero_of_valueDistribution`).
-/

open MeasureTheory
open scoped ProbabilityTheory

namespace Auctions

namespace PublicGood

namespace General

variable {ι : Type*} (F : ι → ValueDistribution)

/-- With the hazard laws of value distributions, the environment is the environment of
`Auctions.PublicGood.Basic`. -/
theorem env_toHazardLaw : env (fun i => (F i).toHazardLaw) = PublicGood.env F :=
  rfl

variable [Fintype ι]

/-- With the hazard laws of value distributions, the provision probability is the one of
`Auctions.PublicGood.Basic`. -/
theorem provisionProb_toHazardLaw (ρ : (ι → ℝ) → unitInterval) :
    provisionProb (fun i => (F i).toHazardLaw) ρ = PublicGood.provisionProb F ρ :=
  rfl

/-- With the hazard laws of value distributions, the expected virtual surplus is the one of
`Auctions.PublicGood.Basic`. -/
theorem virtualSurplus_toHazardLaw (ρ : (ι → ℝ) → unitInterval) :
    virtualSurplus (fun i => (F i).toHazardLaw) ρ = PublicGood.virtualSurplus F ρ := by
  simp only [virtualSurplus_def, PublicGood.virtualSurplus_def,
    ValueDistribution.virtualValue_toHazardLaw]
  rfl

variable [DecidableEq ι]

/-- With the hazard laws of value distributions, the budget constraint is the one of
`Auctions.PublicGood.Basic`. -/
theorem coversCost_toHazardLaw_iff (M : Mechanism (PublicGood.env F)) (C : ℝ) :
    CoversCost (H := fun i => (F i).toHazardLaw) M C ↔ PublicGood.CoversCost M C :=
  Iff.rfl

/-- With the hazard laws of value distributions, the maximum provision probability is the one of
`Auctions.PublicGood.MailathPostlewaite`. -/
theorem maxProvisionProb_toHazardLaw (C : ℝ) :
    maxProvisionProb (fun i => (F i).toHazardLaw) C = PublicGood.maxProvisionProb F C :=
  rfl

variable {F}

/-- The bound of `PublicGood.provisionProb_le`, obtained from `General.provisionProb_le`: for
value distributions with continuous positive densities and a cost `C` above the sum of the
lowest values, every incentive compatible, individually rational mechanism whose expected
payments cover the expected cost provides the good with probability at most
`(∑ i, Var[ψ i]) / (C - ∑ i, (F i).lo) ^ 2`, with `ψ i = (F i).virtualValue 1`. -/
theorem provisionProb_le_of_valueDistribution {M : Mechanism (PublicGood.env F)} {C : ℝ}
    (hBIC : M.IsBIC) (hIR : M.IsIR) (hcost : PublicGood.CoversCost M C)
    (hC : ∑ i, (F i).lo < C) :
    PublicGood.provisionProb F M.alloc ≤
      (∑ i, Var[(F i).virtualValue 1; (F i).law]) / (C - ∑ i, (F i).lo) ^ 2 := by
  have h := provisionProb_le (H := fun i => (F i).toHazardLaw) (M := M) hBIC hIR hcost hC
  simpa only [ValueDistribution.virtualValue_toHazardLaw, ValueDistribution.toHazardLaw_law,
    ValueDistribution.toHazardLaw_lo, provisionProb_toHazardLaw] using h

/-- The limit of `PublicGood.tendsto_maxProvisionProb_zero_of_lt_pdf` with `κ ≤ pdf`, obtained
from `General.tendsto_maxProvisionProb_zero_of_variance_le`: for value distributions with
continuous densities at least `κ > 0` on their intervals and a cost that eventually exceeds the
sum of the lowest values by at least `n * ε`, `ε > 0`, the maximum provision probability
`PublicGood.maxProvisionProb` tends to zero. -/
theorem tendsto_maxProvisionProb_zero_of_valueDistribution
    {G : ∀ n : ℕ, Fin n → ValueDistribution} {C : ℕ → ℝ} {κ ε : ℝ} (hκ : 0 < κ)
    (hpdf : ∀ n i, ∀ v ∈ Set.Icc (G n i).lo (G n i).hi, κ ≤ (G n i).pdf v) (hε : 0 < ε)
    (hgap : ∀ᶠ n : ℕ in Filter.atTop, n * ε ≤ C n - ∑ i, (G n i).lo) :
    Filter.Tendsto (fun n : ℕ => PublicGood.maxProvisionProb (G n) (C n)) Filter.atTop
      (nhds 0) := by
  have h := tendsto_maxProvisionProb_zero_of_variance_le
    (H := fun n i => (G n i).toHazardLaw) (C := C) (V := 1 / κ ^ 2) hε
    (fun n i => by
      simpa only [ValueDistribution.virtualValue_toHazardLaw,
        ValueDistribution.toHazardLaw_law] using
        (G n i).variance_virtualValue_one_le_of_le_pdf hκ (hpdf n i))
    (by simpa only [ValueDistribution.toHazardLaw_lo] using hgap)
  simpa only [maxProvisionProb_toHazardLaw] using h

end General

end PublicGood

end Auctions
