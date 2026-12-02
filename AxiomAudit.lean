/-
Copyright (c) 2026 Michael Park. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Park
-/
import Auctions

/-!
# Axiom audit

This file prints the axioms behind each headline theorem. `scripts/check.sh`
runs it and fails if any axiom other than `propext`, `Classical.choice` and
`Quot.sound` appears.

While a headline theorem still depends on an unproved lemma, its line reports
`sorryAx` and the check fails, as it should.
-/

-- Krishna, Proposition 5.5 (the generalized VCG mechanism maximizes expected payments):
#print axioms Auctions.Environment.generalizedVCG_maximizes_expectedPayment
#print axioms Auctions.Environment.generalizedVCG_maximizes_expectedPayment_of_hasUniqueEfficientValue
#print axioms Auctions.Environment.singleObject_generalizedVCG_maximizes_expectedPayment
-- Krishna, Proposition 5.6 (budget balance if and only if a VCG surplus):
#print axioms Auctions.Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff
#print axioms Auctions.Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus
-- Finite sets of alternatives:
#print axioms Auctions.Environment.exists_mechanism_maximizing_expectedPayment
#print axioms Auctions.Environment.exists_mechanism_maximizing_expectedPayment_of_hasUniqueEfficientValue
#print axioms Auctions.Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_of_finite
-- Cramton, Gibbons and Klemperer, Theorem 1 (dissolving a partnership efficiently):
#print axioms Auctions.Partnership.isDissolvable_iff
#print axioms Auctions.Partnership.exists_tradingMechanism_iff
-- Cramton, Gibbons and Klemperer, Proposition 1 (equal shares) and Proposition 2 (one owner):
#print axioms Auctions.Partnership.isDissolvable_of_share_eq
#print axioms Auctions.Partnership.not_isDissolvable_of_share_eq_one
-- Cramton, Gibbons and Klemperer, Proposition 1 (nonempty, convex, symmetric, equal shares):
#print axioms Auctions.ValueDistribution.dissolvableShares_subset_convex_symmetric
-- Myerson and Satterthwaite, Theorem 1 (implementable trade rules) and the identity behind it:
#print axioms Auctions.BilateralTrade.implementable_iff
#print axioms Auctions.BilateralTrade.virtualSurplus_eq
-- Myerson and Satterthwaite, Theorem 2 (the second-best mechanism: optimality, existence):
#print axioms Auctions.BilateralTrade.gains_le_of_virtualSurplus_eq_zero
#print axioms Auctions.BilateralTrade.gains_le_of_alloc_eq_tradeRule
#print axioms Auctions.BilateralTrade.exists_virtualSurplus_tradeRule_eq_zero
#print axioms Auctions.BilateralTrade.exists_secondBest
#print axioms Auctions.BilateralTrade.exists_secondBest_of_overlap
-- Uniform types: the Chatterjee-Samuelson equilibrium attains the second best, gains 9/64:
#print axioms Auctions.BilateralTrade.Uniform.isBayesNash
#print axioms Auctions.BilateralTrade.Uniform.gains_tradeRule_third
#print axioms Auctions.BilateralTrade.Uniform.gains_le
#print axioms Auctions.BilateralTrade.Uniform.linearMechanism_isSecondBest
-- Mailath and Postlewaite (public goods): expected payments are at most the virtual surplus:
#print axioms Auctions.PublicGood.sum_expectedPayment_le_virtualSurplus
-- The free-rider bound on the provision probability (general cost; per-capita cost, order 1/n):
#print axioms Auctions.PublicGood.provisionProb_le
#print axioms Auctions.PublicGood.provisionProb_le_perCapita
-- The free-rider theorem: the provision probability tends to zero in large economies:
#print axioms Auctions.PublicGood.tendsto_provisionProb_zero
-- The same for different distributions with bounded variances and a general sequence of costs:
#print axioms Auctions.PublicGood.tendsto_provisionProb_zero_of_variance_le
-- Uniform values: the bound 1 / (3 n c ^ 2):
#print axioms Auctions.PublicGood.Uniform.provisionProb_le
-- Mailath and Postlewaite, condition (ii): a density bounded below bounds the variance:
#print axioms Auctions.ValueDistribution.variance_virtualValue_one_le_of_le_pdf
-- Mailath and Postlewaite, Theorem 2 as printed, first part (the supremum tends to zero):
#print axioms Auctions.PublicGood.tendsto_maxProvisionProb_zero_of_lt_pdf
-- Theorem 2, second part (efficient provision, different distributions), general and as printed:
#print axioms Auctions.PublicGood.tendsto_provisionProb_thresholdRule_of_variance_le
#print axioms Auctions.PublicGood.tendsto_measureReal_sum_gt_of_lt_pdf
-- The free-rider bound and theorem for hazard-law values (densities need not be continuous):
#print axioms Auctions.PublicGood.General.provisionProb_le
#print axioms Auctions.PublicGood.General.provisionProb_le_perCapita
#print axioms Auctions.PublicGood.General.tendsto_provisionProb_zero
-- Theorem 2 as printed, first part, for densities bounded below that need not be continuous:
#print axioms Auctions.PublicGood.General.tendsto_maxProvisionProb_zero_of_le_pdf
-- The same for value laws that dominate a multiple of Lebesgue measure (atoms allowed):
#print axioms Auctions.PublicGood.General.tendsto_maxProvisionProb_zero_of_smul_volume_le
-- Mailath and Postlewaite, Corollary to Theorem 2, first part (per-capita subsidies):
#print axioms Auctions.PublicGood.frequently_lt_subsidy_of_not_tendsto
-- Rob (settlement of pollution claims): the bound on the probability of operating, the limit:
#print axioms Auctions.Settlement.buildProb_le_perCapita
#print axioms Auctions.Settlement.tendsto_buildProb_zero
-- Rob, Theorem 2, for a profit per resident between the mean and the highest damage:
#print axioms Auctions.Settlement.tendsto_cond_virtualRule_zero
#print axioms Auctions.Settlement.tendsto_setIntegral_alloc_div_zero
-- Rob, Theorem 3, in the same range, with the explicit bound:
#print axioms Auctions.Settlement.abs_gains_div_potentialGains_le_perCapita
#print axioms Auctions.Settlement.tendsto_gains_div_potentialGains_zero
-- Milgrom and Weber (affiliated signals): reverse hazard rate order, stochastic dominance:
#print axioms Auctions.SignalDensity.IsAffiliated.revHazard_mono
#print axioms Auctions.SignalDensity.IsAffiliated.condCdf_anti
-- The second-price equilibrium (any win set; type deviations; all real bids):
#print axioms Auctions.SymmetricAuction.setIntegral_le_secondPriceDev
#print axioms Auctions.SymmetricAuction.secondPriceDev_le
#print axioms Auctions.SymmetricAuction.isEquilibrium_secondPrice
-- The first-price equilibrium (type deviations; all real bids):
#print axioms Auctions.SymmetricAuction.firstPriceDev_le
#print axioms Auctions.SymmetricAuction.isEquilibrium_firstPrice
-- The revenue ranking (type by type; expected revenue):
#print axioms Auctions.SymmetricAuction.firstPricePayment_le_secondPricePayment
#print axioms Auctions.SymmetricAuction.firstPriceRevenue_le_secondPriceRevenue
-- Independent signals (revenue equivalence) and strict affiliation (strict ranking):
#print axioms Auctions.SymmetricAuction.firstPricePayment_eq_secondPricePayment
#print axioms Auctions.SymmetricAuction.firstPriceRevenue_eq_secondPriceRevenue
#print axioms Auctions.SymmetricAuction.firstPricePayment_lt_secondPricePayment
#print axioms Auctions.SymmetricAuction.firstPriceRevenue_lt_secondPriceRevenue
-- The affiliated example (density 1 + x y on the unit square, private value):
#print axioms Auctions.SymmetricAuction.Example.isEquilibrium_secondPrice
#print axioms Auctions.SymmetricAuction.Example.isEquilibrium_firstPrice
#print axioms Auctions.SymmetricAuction.Example.firstPricePayment_lt_secondPricePayment
#print axioms Auctions.SymmetricAuction.Example.firstPriceRevenue_lt_secondPriceRevenue
-- Krishna, Proposition 5.6 for any number of agents:
#print axioms Auctions.Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_sum_expectedPayment_nonneg
#print axioms Auctions.Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus_nonneg
#print axioms Auctions.Environment.exists_isEfficient_isBIC_isIR_isBudgetBalanced_iff_vcgSurplus_nonneg_of_finite
-- Ties among efficient alternatives: the agent-by-agent payment bound needs its hypothesis:
#print axioms Auctions.Environment.not_exists_forall_expectedPayment_le_of_integral_lt
#print axioms Auctions.Environment.expectedPayment_generalizedVCG_favorite
#print axioms Auctions.Environment.not_exists_forall_expectedPayment_le_favorite
#print axioms Auctions.TiedAuction.exists_expectedPayment_generalizedVCG_lt
#print axioms Auctions.TiedAuction.not_exists_forall_expectedPayment_le
#print axioms Auctions.TiedAuction.exists_expectedPayment_generalizedVCG_lt_favoriteUniform
-- Uniform bilateral trade: first-best gains and the share realized by the second best:
#print axioms Auctions.BilateralTrade.Uniform.gains_tradeRule_zero
#print axioms Auctions.BilateralTrade.Uniform.gains_linearMechanism_div
#print axioms Auctions.BilateralTrade.Uniform.gains_le_mul_firstBest
-- Uniform public good: the probability of efficient provision:
#print axioms Auctions.PublicGood.Uniform.one_sub_le_provisionProb_thresholdRule
#print axioms Auctions.PublicGood.Uniform.provisionProb_thresholdRule_hundred
-- The first-price auction without the normalization of the value at the lowest signals:
#print axioms Auctions.SymmetricAuction.Unnormalized.firstPriceDev_le
#print axioms Auctions.SymmetricAuction.Unnormalized.firstPricePayment_le_secondPricePayment
#print axioms Auctions.SymmetricAuction.Unnormalized.firstPriceRevenue_le_secondPriceRevenue
#print axioms Auctions.SymmetricAuction.Unnormalized.isEquilibrium_firstPrice
-- Cramton, Gibbons and Klemperer, Theorem 1 for an arbitrary law of the valuations:
#print axioms Auctions.LawPartnership.exists_mechanism_iff
#print axioms Auctions.LawPartnership.exists_mechanism_iff_of_rivalCdf_eq
#print axioms Auctions.LawPartnership.rivalCdf_worstOffValue
#print axioms Auctions.Partnership.cdfSurplus_toLawPartnership
-- The tied auction, with the explicit second-price auction as witness:
#print axioms Auctions.TiedAuction.expectedPayment_generalizedVCG_lt_secondPrice
-- Closed forms in the affiliated example:
#print axioms Auctions.SymmetricAuction.Example.firstPriceBid_one
#print axioms Auctions.SymmetricAuction.Example.firstPriceBid_one_lt
#print axioms Auctions.SymmetricAuction.Example.secondPriceRevenue_eq
-- First-best and second-best gains from trade (benchmarks; weak duality with no regularity):
#print axioms Auctions.BilateralTrade.secondBest_le_firstBest
#print axioms Auctions.BilateralTrade.exists_secondBest_eq_gains_tradeRule
#print axioms Auctions.BilateralTrade.firstBest_pos_iff
#print axioms Auctions.BilateralTrade.one_sub_mul_secondBest_le
-- The constant 1/2 is tight within the class of densities:
#print axioms Auctions.BilateralTrade.exists_secondBest_le_mul_firstBest
#print axioms Auctions.BilateralTrade.le_half_of_forall_mul_firstBest_le_secondBest
-- The reduction of the lower bound to the discrete certificate:
#print axioms Auctions.BilateralTrade.half_firstBest_le_secondBest_of_hasCertificate
-- The discrete certificate, and the lower bound for sellers with nondecreasing virtual cost:
#print axioms Auctions.BilateralTrade.Discrete.hasCertificate
#print axioms Auctions.BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn
-- The mirror symmetry, and the lower bound for buyers with nondecreasing virtual value:
#print axioms Auctions.BilateralTrade.secondBest_mirror
#print axioms Auctions.BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn_virtualValue
#print axioms Auctions.BilateralTrade.half_firstBest_le_secondBest_of_monotoneOn_or
-- The conditional reduction of the lower bound for all pairs to the general discrete certificate,
-- and its consistency with the certificate for weakly regular sellers:
#print axioms Auctions.BilateralTrade.half_firstBest_le_secondBest_of_hasGeneralCertificate
#print axioms Auctions.BilateralTrade.Discrete.exists_HFull_nonneg_of_isWeaklyRegular
#print axioms Auctions.BilateralTrade.Discrete.hasGeneralCertificate_iff
-- The discrete certificate without regularity, and the lower bound for all pairs:
#print axioms Auctions.BilateralTrade.Discrete.hasGeneralCertificate
#print axioms Auctions.BilateralTrade.Discrete.hasCertificate_of_nonneg
#print axioms Auctions.BilateralTrade.half_firstBest_le_secondBest
-- Dissolving a two-person partnership with different value distributions, by two lots:
#print axioms Auctions.TwoPartner.firstBest_eq
#print axioms Auctions.TwoPartner.secondBest_le_firstBest
#print axioms Auctions.TwoPartner.secondBest_ge
#print axioms Auctions.TwoPartner.secondBest_one
#print axioms Auctions.TwoPartner.secondBest_zero
#print axioms Auctions.TwoPartner.secondBest_relabel
#print axioms Auctions.TwoPartner.half_firstBest_le_secondBest_of_bilateral
#print axioms Auctions.TwoPartner.half_firstBest_le_secondBest_of_monotoneOn
-- Dissolving a two-person partnership: concavity in the share, an efficient share, a uniform bound:
#print axioms Auctions.TwoPartner.concaveOn_secondBest
#print axioms Auctions.TwoPartner.exists_isEfficient_of_cdf_eq
#print axioms Auctions.TwoPartner.secondBest_eq_firstBest_of_cdf_eq
#print axioms Auctions.TwoPartner.exists_efficientShare
#print axioms Auctions.TwoPartner.lowerRatio_mul_firstBest_le_secondBest
#print axioms Auctions.TwoPartner.sqrt_two_mul_firstBest_le_secondBest
-- Dissolving a two-person partnership: one half for every pair of distributions, and the constant
-- 1 / (2 R) when the larger share R is at least 3 / 4:
#print axioms Auctions.TwoPartner.half_firstBest_le_secondBest
#print axioms Auctions.TwoPartner.firstBest_div_two_mul_max_le_secondBest
-- Dissolving a two-person partnership with arbitrary value laws (atoms allowed):
#print axioms Auctions.LawTwoPartner.secondBest_le_firstBest
#print axioms Auctions.LawTwoPartner.firstBest_mix
#print axioms Auctions.LawTwoPartner.secondBest_toValueLaw
#print axioms Auctions.LawTwoPartner.concaveOn_secondBest
#print axioms Auctions.LawTwoPartner.secondBest_relabel
#print axioms Auctions.LawTwoPartner.exists_isEfficient_of_isCommonQuantile
#print axioms Auctions.LawTwoPartner.secondBest_eq_firstBest_of_isCommonQuantile
#print axioms Auctions.LawTwoPartner.secondBest_eq_firstBest_of_mem_Icc
#print axioms Auctions.LawTwoPartner.lowerRatio_mul_firstBest_le_secondBest
#print axioms Auctions.LawTwoPartner.sqrt_two_mul_firstBest_le_secondBest
-- The worst-case ratio of second-best to first-best gains over all pairs of value laws:
#print axioms Auctions.LawTwoPartner.lowerRatio_le_rho
#print axioms Auctions.LawTwoPartner.sqrt_two_le_rho_half
#print axioms Auctions.LawTwoPartner.rho_le_one
#print axioms Auctions.LawTwoPartner.rho_one_sub
#print axioms Auctions.LawTwoPartner.min_rho_le_rho_mix
-- An upper bound on the worst-case ratio from an explicit family of pairs of laws:
#print axioms Auctions.Extremal.secondBest_le_UB
#print axioms Auctions.Extremal.firstBest_family
#print axioms Auctions.Extremal.rho_le_UB_div_FB
#print axioms Auctions.Extremal.rho_one_sub_le_UB_div_FB
#print axioms Auctions.Extremal.rho_half_le
-- The scalar denominator as an expectation of two independent power laws:
#print axioms Auctions.Extremal.integral_abs_powerMeasure
#print axioms Auctions.Extremal.integral_posPart_same_le
-- The scalar problem behind the constant at equal shares: the diagonal and the boundary regimes:
#print axioms Auctions.Extremal.UB_div_FB_half_eq
#print axioms Auctions.Extremal.Dxy_nonneg
#print axioms Auctions.Extremal.Dxy_le_psi_of_ordered
#print axioms Auctions.Extremal.Dxy_le_psi_of_mass_le_half
#print axioms Auctions.Extremal.one_sub_mul_Dxy_le_psi
#print axioms Auctions.Extremal.Dxy_le_psi_of_half_le
#print axioms Auctions.Extremal.mul_Dxy_le_psi_of_not_box
-- Equal shares, arbitrary laws: the second best is at least 7/8 of the first best:
#print axioms Auctions.Mechanism.exists_isBIC_isIR_isBudgetBalanced_of_sum_expectedPayment_nonneg
#print axioms Auctions.LawTwoPartner.gains_mem_feasibleGains_of_anchored
#print axioms Auctions.LawTwoPartner.gains_splitRule
#print axioms Auctions.LawTwoPartner.splitRule_gains_mem_feasibleGains
#print axioms Auctions.MonotonePair.seven_mul_sub_eight_mul_le
#print axioms Auctions.LawTwoPartner.seven_eighths_mul_firstBest_le_secondBest
#print axioms Auctions.LawTwoPartner.seven_eighths_le_rho_half
-- Arbitrary laws: feasibility of a rule and its budget surplus with the cheapest transfers:
#print axioms Auctions.LawTwoPartner.gains_mem_feasibleGains_of_surplus_nonneg
#print axioms Auctions.LawTwoPartner.exists_surplus_nonneg_of_mem_feasibleGains
#print axioms Auctions.LawTwoPartner.exists_const_sub_le_secondBest
-- Arbitrary laws: from laws with finite support to all value laws:
#print axioms Auctions.LawTwoPartner.mul_firstBest_le_secondBest_of_forall_finiteSupport_of_mem_Ioo
#print axioms Auctions.LawTwoPartner.mul_firstBest_le_secondBest_of_forall_finiteSupport
-- Unconditional ingredients: the buyer-wise decomposition and planar duality:
#print axioms Auctions.BilateralTrade.Discrete.dGains_add_mul_dSurplus_sub
#print axioms Auctions.BilateralTrade.Discrete.dGains_add_mul_dSurplus_sub_eq_sum_HFull
#print axioms Auctions.exists_multiplier_of_convex
-- Finite instances at equal shares: feasibility through the rents at anchor weights, and the
-- passage from Lagrangian values to the second best:
#print axioms Auctions.FinPartnership.Instance.exists_isFeasible_iff
#print axioms Auctions.FinPartnership.Instance.le_secondBest_of_forall_lagrangian
-- Finite instances at equal shares: the Lagrangian identity, the inverse kernel of the virtual
-- map and its thresholds:
#print axioms Auctions.FinPartnership.Instance.lagrangian_eq
#print axioms Auctions.FinPartnership.exists_kernel
#print axioms Auctions.FinPartnership.threshold_of_gap_pos
#print axioms Auctions.FinPartnership.threshold_of_gap_neg
-- Finite instances at equal shares: the law of a threshold vector is dominated, potential by
-- potential, by a mixture of power laws:
#print axioms Auctions.FinPartnership.exists_measure_of_gap_pos
#print axioms Auctions.FinPartnership.exists_measure_of_gap_neg
-- Finite instances at equal shares: the inequality for a dual point with nondecreasing virtual
-- values:
#print axioms Auctions.FinPartnership.Instance.regular_bound
-- Finite instances at equal shares: the inequality for an arbitrary dual point, with the ironed
-- virtual values:
#print axioms Auctions.FinPartnership.Instance.ironed_bound
-- Finite instances at equal shares: from the scalar inequality to the second best:
#print axioms Auctions.FinPartnership.Instance.mul_fb_le_secondBest
-- Ironing of a finite weighted sequence (weighted isotonic regression):
#print axioms Auctions.FinPartnership.iron_monotone
#print axioms Auctions.FinPartnership.iron_of_monotone
#print axioms Auctions.FinPartnership.sum_mul_iron
#print axioms Auctions.FinPartnership.cum_iron_le
#print axioms Auctions.FinPartnership.cum_iron_eq
#print axioms Auctions.FinPartnership.iron_eq_iff
-- Fixed-point interval arithmetic for kernel evaluation: exponential, logarithm, real power:
#print axioms Auctions.FixedPoint.Ivl.exp_sound
#print axioms Auctions.FixedPoint.Ivl.log_sound
#print axioms Auctions.FixedPoint.Ivl.pow_sound
-- The scalar problem at equal shares: series bounds for the incomplete beta integral:
#print axioms Auctions.Extremal.J_lower
#print axioms Auctions.Extremal.J_upper
#print axioms Auctions.Extremal.Hint_eq_of_le_half
#print axioms Auctions.Extremal.Hint_eq_of_half_le
-- The scalar problem at equal shares: reduction to the diagonal along antidiagonals:
#print axioms Auctions.Extremal.psi_sub_mul_DAB_antidiag
-- The scalar problem at equal shares: the derivative of the denominator in k, and series bounds:
#print axioms Auctions.Extremal.hasDerivAt_DAB_k
#print axioms Auctions.Extremal.hasDerivAt_J_k
#print axioms Auctions.Extremal.JK_lower
#print axioms Auctions.Extremal.JK_upper
#print axioms Auctions.Extremal.HintK_eq_of_le_half
#print axioms Auctions.Extremal.HintK_eq_of_half_le
#print axioms Auctions.Scalar.checkLeaf_sound
#print axioms Auctions.Scalar.checkUpper_sound
#print axioms Auctions.Scalar.checkAnti_sound
-- The scalar problem at equal shares: the certified covers:
#print axioms Auctions.Scalar.outer_cover
#print axioms Auctions.Scalar.anti_cover
#print axioms Auctions.Scalar.diag_cover
#print axioms Auctions.Scalar.upper_point
-- The scalar problem at equal shares: the inequality at `B (1 / 2)`, the minimum, twelve digits:
#print axioms Auctions.Extremal.B_half_mul_Dxy_le_psi
#print axioms Auctions.Extremal.B_half_enclosure
#print axioms Auctions.Extremal.B_half_isLeast
-- Finite instances and value laws with finite support at equal shares:
#print axioms Auctions.ValueLaw.exists_instance_of_hasFiniteSupport
#print axioms Auctions.FinPartnership.Instance.secondBest_le_of_law
-- The reduction to finite instances at equal shares:
#print axioms Auctions.LawTwoPartner.le_rho_half_of_forall_instance
-- The worst-case ratio at equal shares: `rho (1 / 2) = B (1 / 2)` and twelve digits:
#print axioms Auctions.LawTwoPartner.rho_half_eq
#print axioms Auctions.LawTwoPartner.rho_half_enclosure
