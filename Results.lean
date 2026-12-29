import MarkovEquilibrium

open MarkovEquilibrium

-- Section 2 and Appendix B.1
#check @PaperCE.equilibrium_iff
#check @Restriction.ce_innerConfiguration
#check @Paper.inner_exists
#check @PaperCE.equilibrium_of_zero_net

-- Lemmas 1–5
#check @FinitePrimitives.finite_demand_from_primitives
#check @FinitePrimitives.finite_clearing_exists
#check @Revision.Boundary.lemma3
#check @Revision.Boundary.lemma3_unique
#check @Revision.lemma3
#check @FinitePrimitives.lemma4_prices
#check @FinitePrimitives.lemma4_unique_price
#check @FinitePrimitives.finite_degree_one
#check @Revision.Boundary.lemma5
#check @Revision.lemma5

-- Theorem 1
#check @Paper.theorem1a
#check @Paper.theorem1b
#check @Revision.Boundary.inner_unique
#check @Revision.Boundary.theorem1c_uniform
#check @Revision.Impatient.theorem1d

-- Theorem 2, Corollary 1, Remark 1
#check @TwoPath.theorem2_uniform
#check @TwoPath.corollary1_i
#check @TwoPath.corollary1_ii
#check @TwoPath.corollary1_iii
#check @TwoPath.corollary1_iv
#check @TwoPath.test_iff_spread
#check @TwoPath.test_iff_common
#check @TwoPath.common_constant
#check @TwoPath.floor_dependent
#check @TwoPath.robustness
#check @Revision.Floor.test_iff_extrema
#check @Revision.Floor.example_two_four
#check @Revision.Floor.uniform
#check @Revision.Floor.theorem2
#check @Revision.Floor.nearby
#check @Revision.Floor.near_constant
#check @Revision.Floor.strict_relaxation

-- Theorem 3
#check @Revision.Seven.theorem3
#check @Revision.Seven.theorem3a
#check @Revision.Seven.theorem3b
#check @Revision.Seven.theorem3c
#check @Revision.Seven.no_policy
#check @Revision.Seven.perturbation

-- Lemmas 6–9 and Corollary 2
#check @StationaryTail.lemma5
#check @Revision.lemma6
#check @Lumping.Layout.corollary2
#check @Revision.Branches.lemma7
#check @Revision.Branches.lemma8
#check @Revision.Branches.lemma9

-- Theorem 4
#check @Revision.ThreeRoots.three_roots
#check @Revision.ThreeRoots.exists_selection
#check @Revision.Branches.theorem4_conditional
#check @Revision.ThreeRoots.Setup.condition_N
#check @Revision.theorem4

-- Theorem 5
#check @Revision.bound_iff
#check @Revision.theorem5a
#check @Revision.theorem5b
#check @Revision.theorem5b_floor
#check @Revision.theorem5b_share
#check @Revision.theorem5c
#check @Revision.theorem5d

-- Lemmas 10–13 and Proposition 3
#check @Revision.lemma10_consistent
#check @Revision.Sweep.Kernel.lemma11
#check @Revision.Patient.Chain.invariant
#check @Revision.Patient.Chain.eq104
#check @Revision.Patient.Chain.quantitative
#check @Revision.proposition3
#check @Revision.Central.lemma12
#check @Revision.Central.lemma13

-- Theorem 6
#check @Revision.theorem6_i
#check @Revision.Hyperbolic.theorem6_ii
#check @Revision.theorem6_iii
#check @Revision.SharpCount.theorem6_sharp

-- Propositions 1 and 2
#check @Revision.OneDirection.proposition1_paper
#check @Revision.Mixed.proposition2

-- Theorem 7 and Lemma 14
#check @Revision.Rich.theorem7a
#check @Revision.Rich.Data.theorem7b
#check @Revision.Rich.Data.base_nonneg_iff
#check @Revision.RichOrder.price_order
#check @Revision.RichOrder.weight_order
#check @Revision.RichOrder.wealth_order
#check @Revision.RichOrder.wealth_strict

-- Examples on pp. 7 and 16
#check @Revision.TwoDates.three_equilibria
#check @Revision.Illustration.examples
#check @Revision.Illustration.floors
#check @Revision.Illustration.positive_probability
#check @Revision.Illustration.count
#check @Revision.Illustration.five
