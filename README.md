# Recursive equilibria with finitely many households

Lean 4 formalization of Felix Kübler, *Existence of recursive equilibria in limited solvency models I. Finitely many agents*, December 29, 2026. The numbering here follows the supplied 91-page PDF. This project builds on the earlier Lean archive and retains the modules used by the current proofs.

## Start here

* [Results.lean](Results.lean) lists the main declarations in paper order. [The printed statements](verification/Results.txt) show the parameters, hypotheses and conclusions without needing Lean installed.
* [Definitions.lean](Definitions.lean) and [its output](verification/Definitions.txt) expand the economic definitions, policy conditions, support bounds and counterexample properties.
* [Audit.lean](Audit.lean) checks the union of the axiom dependencies of every imported project theorem, including private and generated declarations. [The recorded audit](verification/Audit.txt) covers **269 modules and 5,013 theorem declarations**. The only dependencies are `propext`, `Quot.sound` and `Classical.choice`. The count includes auxiliary results. No proof uses `sorry`, `admit`, `native_decide` or an added axiom.
* [MarkovEquilibrium.lean](MarkovEquilibrium.lean) is the library entry point. [Revision.lean](MarkovEquilibrium/Revision.lean) imports the current results. The 160 files under [Revision](MarkovEquilibrium/Revision/) contain the additions to the earlier project, including the general proof of Theorem 4.

The coverage target is every numbered theorem, proposition, lemma, corollary and Remark 1. The examples on pages 7 and 16 are also included. The formal proofs sometimes take different routes. In particular, Theorem 3 and Proposition 2 use alternative rational witnesses. See [Scope of the examples](#scope-of-the-examples) below.

## Reproduce the checks

Use Lean and mathlib **v4.19.0**. With Elan installed, run these commands from the directory containing `lakefile.toml`. The first build needs access to the packages pinned by `lake-manifest.json`.

```sh
lake exe cache get
lake build MarkovEquilibrium
lake env lean Audit.lean
lake env lean Results.lean
lake env lean Definitions.lean
```

On recent macOS versions `lake exe cache get` can stop with a `dyld` error about `__DATA_CONST`. In that case run the same tool through the interpreter:

```sh
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get
```

The recorded run used the Lean 4.19.0 executable directly with the pinned packages and mathlib cache, compiling each project module in dependency order. It also compiled the public import and ran all three inspection files. Lake's fresh dependency download was not exercised in that run. A second run on macOS on December 29, 2026 did use a fresh download and `lake build`. It succeeded, and the three inspection files gave exactly the recorded output. Caches and compiled objects are omitted. [The module list](verification/modules.txt) records the import closure below the public entry point. The audit checks its size to catch missing imports. If you intentionally change that closure, update the count in the audit.

Lean checks the statements as written. The mapping to the PDF is a mathematical interpretation, so the signatures and definitions are included for review. All declaration names below are relative to `MarkovEquilibrium`. In the tables, **R** stands for the `Revision` namespace. For example, use `#check MarkovEquilibrium.Revision.theorem4` after `import MarkovEquilibrium`.

## Results in the main text

| PDF | Lean declarations | What to check |
| --- | --- | --- |
| Theorem 1(a,b), p. 7 | `Paper.theorem1a`, `Paper.theorem1b` | Existence from primitives and finite aggregate present value for every competitive equilibrium. |
| Theorem 1(c) | [R.Boundary.theorem1c_uniform](MarkovEquilibrium/Revision/BoundaryPolicy.lean) | The weak inequality in (10), including equality. One continuous policy represents all equilibria across divisions. |
| Theorem 1(d) | [R.Impatient.theorem1d](MarkovEquilibrium/Revision/Discount.lean) | The positive threshold works across transition matrices and divisions for the same static data. |
| Theorem 2, p. 9 | [R.Floor.theorem2](MarkovEquilibrium/Revision/RemarkOne.lean), `R.Floor.test_iff_extrema` | The integrating-factor test (14) and one continuous policy chosen before the division, initial shock and tree. |
| Corollary 1(i–iv), pp. 9–10 | [TwoPath.corollary1_i through corollary1_iv](MarkovEquilibrium/TwoTheorem.lean), `TwoPath.test_iff_common`, `TwoPath.test_iff_spread` | The sufficient conditions and the converse for the spread test. Pairwise inequalities encode max/min bounds. |
| Remark 1, p. 10 | [R.Floor.uniform, nearby, near_constant](MarkovEquilibrium/Revision/RemarkOne.lean) | The local condition (18) with endpoint signs, openness, and the constant-τ case. The same file checks the (2,4) example and failure of necessity of (14). |
| Theorem 3(a–c), p. 10 | [R.Seven.theorem3](MarkovEquilibrium/Revision/SevenTheorem.lean), [R.Seven.no_policy and perturbation](MarkovEquilibrium/Revision/PaperForms.lean) | A single seven-shock construction. All shock pairs communicate at every length ≥ 6. No Markov equilibrium for any division or initial shock, one equilibrium with six weights, and finite-support Markov equilibria after any sufficiently small nonzero change in one floor. |
| Theorem 4, p. 12 | [R.theorem4](MarkovEquilibrium/Revision/SharpTheorem.lean) | Every real γ > 2, every household count ≥ 3 and every 0 ≤ ι < (1 − 2/γ)². The final theorem takes no branch-market assumptions. |
| Theorem 5(a), p. 14 | [R.theorem5a](MarkovEquilibrium/Revision/TheoremFive.lean) | At most three shocks, with support at most S(S + 1)/2 for S shocks. Jumps are allowed. |
| Theorem 5(b) | [R.theorem5b and theorem5b_floor](MarkovEquilibrium/Revision/Intervals.lean), [R.theorem5b_share](MarkovEquilibrium/Revision/FloorShare.lean) | Bound 2S − 1 under (14), (18) or the explicit condition (20). |
| Theorem 5(c,d) | [R.theorem5c](MarkovEquilibrium/Revision/Common.lean), [R.theorem5d](MarkovEquilibrium/Revision/Patience.lean) | Bound S at a common feasible ratio or above the patience threshold for an irreducible transition matrix. |
| Theorem 6(i–iii), p. 14 | [R.theorem6_i and theorem6_iii](MarkovEquilibrium/Revision/Discount.lean), [R.Hyperbolic.theorem6_ii](MarkovEquilibrium/Revision/HyperbolicPolicy.lean) | Every equilibrium is Markov and has support at most 2S − 1. The square-root test includes equality. |
| Theorem 6, sharpness | [R.SharpCount.theorem6_sharp](MarkovEquilibrium/Revision/SharpCount.lean) | For each positive integer S, a logarithmic economy with exactly 2S − 1 weights in every equilibrium. |
| Proposition 1, p. 15 | [R.OneDirection.proposition1_paper](MarkovEquilibrium/Revision/OneDirection.lean) | Finitely many upward or downward destinations suffice. For two households, a strict rise in the second normalized component is a fall in the first. |
| Proposition 2(a,b), p. 15 | [R.Mixed.proposition2](MarkovEquilibrium/Revision/Mixed.lean) | The same economy, division and tree have a two-weight Markov equilibrium and an injective real family of infinite-support Markov equilibria. No interval system solves (101)–(102) for all inherited ratios. |
| Theorem 7(a,b), p. 16 | [R.Rich.theorem7a](MarkovEquilibrium/Revision/RichInfinite.lean), [R.Rich.Data.theorem7b](MarkovEquilibrium/Revision/Rich.lean) | Below (22) every support is infinite. At or above (22) the construction gives a division and constant consumption for each initial shock. Tastes are state-independent as specified in Section 7.2. |

## Finite markets and appendix results

| PDF | Lean declarations | Content |
| --- | --- | --- |
| Lemma 1 | [FinitePrimitives.finite_demand_from_primitives](MarkovEquilibrium/DemandLemmas.lean) | Positive, jointly continuous, unique demand with a finite selection of block formulas. |
| Lemma 2 | `FinitePrimitives.finite_clearing_exists` | Finite inner-market existence. |
| Lemma 3 | [R.lemma3](MarkovEquilibrium/Revision/PaperForms.lean), [R.Boundary.lemma3 and lemma3_unique](MarkovEquilibrium/Revision/Boundary.lean) | The specified δ and power q, inequality (9) and uniqueness of prices, allocations and multipliers. |
| Lemma 4 | [FinitePrimitives.lemma4_prices and lemma4_unique_price](MarkovEquilibrium/LemmaFour.lean), `FinitePrimitives.finite_degree_one` | Total degree one, the index formula for regular solutions and the sign at a unique regular solution. |
| Lemma 5 | [R.lemma5](MarkovEquilibrium/Revision/PaperForms.lean), `R.Boundary.lemma5` | Boundary estimate with an explicit positive improvement depending only on q and K. |
| Lemma 6 | [R.lemma6](MarkovEquilibrium/Revision/PaperForms.lean) | Absorbing tails in either a competitive equilibrium or an inner solution. The original general argument is called `StationaryTail.lemma5` in the earlier numbering. |
| Corollary 2 | [Lumping.Layout.corollary2](MarkovEquilibrium/Lumping.lean) | Bijection under lumping with preservation of wealth and effective marginals. |
| Lemma 7 | [R.Branches.lemma7](MarkovEquilibrium/Revision/BranchRoot.lean) | Both bounds at the root, with the supremum definition of Γ. |
| Lemma 8 | [R.Branches.lemma8](MarkovEquilibrium/Revision/BranchRead.lean) | Equilibrium restriction to the branch markets and the collision of inherited states. |
| Lemma 9 | [R.Branches.lemma9](MarkovEquilibrium/Revision/BranchLocal.lean) | Unique continuously differentiable branch functions near the reference weights under (N). |
| Lemma 10 | [R.lemma10_consistent](MarkovEquilibrium/Revision/Common.lean) | From interval policy equations to a budget-balanced equilibrium and both support counts. |
| Lemma 11 | [R.Sweep.Kernel.lemma11](MarkovEquilibrium/Revision/Sweep.lean) | The one-sided sweep. [Hitting.lean](MarkovEquilibrium/Revision/Hitting.lean) gives the invariant law, (104) and the quantitative estimate. |
| Proposition 3 | [R.proposition3](MarkovEquilibrium/Revision/TheoremFive.lean) | Consistent nondecreasing policies for the abstract class of problems with at most three shocks. |
| Lemma 12 | [R.Central.lemma12](MarkovEquilibrium/Revision/CentralIndexDegree.lean) | Existence of a central interval in every nonempty problem in that class. |
| Lemma 13 | [R.Central.lemma13](MarkovEquilibrium/Revision/CentralExtension.lean) | Left extension preserving the central rule under the smaller-problem hypothesis. Reflection supplies the right extension. |
| Lemma 14(a,b) | [R.RichOrder.price_order, weight_order, wealth_order and wealth_strict](MarkovEquilibrium/Revision/RichOrder.lean) | Price and weight order and both weak and strict wealth comparisons. Incoming and effective weights are represented by reciprocals. |

## Reading the model

* **Definition 1.** [Model.lean](MarkovEquilibrium/Model.lean) supplies positive-probability event trees. The root is its own parent. `floor` is e, `pledgeable` is f, `slack` is their aggregate pledgeable amount d, and `resources` is ω. [SignedCE.lean](MarkovEquilibrium/SignedCE.lean) uses unordered signed sums for net budgets and subtree floors. The equilibrium definition does not assume aggregate present value is finite. `PaperCE.equilibrium_iff` connects it to the summable formulation.
* **Definition 2.** `Model.reducedState` pairs the current shock with the parent's normalized inverse marginal values. `Statements.Represents` records both consumption and updated weights. For the impossibility statements, even a consumption function alone is excluded. No continuity is required in these impossibility results.
* **Definition 3.** [Support.lean](MarkovEquilibrium/Revision/Support.lean) takes the range of the actual normalized weight vectors over the event tree. `R.bound_iff` equates a finite cover of size at most n with finiteness and a cardinality bound. This avoids interpreting the cardinality of an infinite set as zero.
* **Ratios and pieces.** Two households are represented by `Bool`. Log ratios, positive roots of odds, and either normalized component are used in different arguments. In Proposition 3, `Central.Valid` expresses the finite-piece condition by monotonicity and a finite set of destinations of strict changes. Each destination has an interval as its preimage, with the identity elsewhere.

## Scope of the examples

**Theorem 3.** [SevenData.lean](MarkovEquilibrium/Revision/SevenData.lean) and [SevenRun.lean](MarkovEquilibrium/Revision/SevenRun.lean) give exact rational data. The six cube-root ratios are 1, 1.1898873, 0.921, 0.92, 0.8 and 0.7. Several floors are solved for at these targets. The proof rules out Markov equilibria for *all* divisions and initial shocks. The particular equilibrium and perturbation start at shock a and give the whole pledgeable residual to household two. The changing floor is that of household one at b. The formalization proves the existence statement with this witness. It does not certify the PDF's entire small-ε calibration family or the numerical checks in Appendix B.5.

**Theorem 4.** [SharpSelect.lean](MarkovEquilibrium/Revision/SharpSelect.lean) selects distinct simple roots in the limiting markets. [SharpApproach.lean](MarkovEquilibrium/Revision/SharpApproach.lean) controls every solution in a positive perturbation. [SharpN.lean](MarkovEquilibrium/Revision/SharpN.lean) proves (N), including the regularity of actual excess demand. [SharpFinish.lean](MarkovEquilibrium/Revision/SharpFinish.lean) and [SharpTheorem.lean](MarkovEquilibrium/Revision/SharpTheorem.lean) combine these steps. The construction takes equal pledgeable amounts at the initial and middle branch dates. `Branches.Counterexample` gives uniqueness at the specified price normalization and excludes every Markov representation at every scale. `Stable.Robust` allows all primitive coordinates to move, including transitions that were zero, and supplies a nearby strictly positive transition matrix.

**Proposition 2.** [MixedData.lean](MarkovEquilibrium/Revision/MixedData.lean) uses the transition pattern of Appendix C.5 with rational data chosen to realize a cycle at 1 and 19/20. The formal family is indexed injectively by the real numbers. The impossibility statement is formulated using the stationary interval equations.

**Illustrations.** [TwoDates.lean](MarkovEquilibrium/Revision/TwoDates.lean) derives the household optima and characterizes exactly three equilibria for the example after Lemma 3. Here the second price is normalized to 1 and the first is t⁴. The minimized cost is a positive multiple of negative utility. [Illustration.lean](MarkovEquilibrium/Revision/Illustration.lean) checks the rounded allocations, the floor bounds and the exact count 2^(n+1) − 1 under the myopic update, giving 63 after five transitions. Theorem 7 itself uses the infinite-horizon model.

## Numerical checks

The folder [numerical_checks](numerical_checks/) contains the two Python scripts described in Appendix B.5 of the paper. They are independent of the Lean code, and no proof uses them. Each one runs in about ten seconds and ends with `ALL CHECKS PASSED`.

```sh
cd numerical_checks
python3 verify_seven_shocks.py   # Theorem 3, needs mpmath
python3 verify_sharp.py          # Theorem 4, needs NumPy and SciPy
```

## Provenance

The starting point was the supplied `markov_equilibrium_lemma13_lean(1).zip`. Earlier numbering and references may remain in reused source comments. The tables above and [Results.lean](Results.lean) follow the December 29 PDF. The five files in [FixedPoint](MarkovEquilibrium/FixedPoint/) adapt harfe's [fixed-point-theorems-lean4](https://github.com/harfe/fixed-point-theorems-lean4) at commit `11a9f041246d28374edae384241757f9a0cbd5e4`. The [MIT notice](MarkovEquilibrium/FixedPoint/LICENSE) is included.

