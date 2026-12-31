# FORSEE — Formalized Matrix Arithmetic in Lean 4

**Project page:** [https://piyushsao.org/forsee/](https://piyushsao.org/forsee/) · **Interactive proof explorer:** [https://piyushsao.org/forsee/guide.html](https://piyushsao.org/forsee/guide.html)

FORSEE is a Lean 4.19.0 and Mathlib v4.19.0 formalization of results from four manuscripts on quantized matrix multiplication and floating-point reduction trees by Piyush Sao, Narasinga Miniskar, Pedro Valero-Lara, Keita Teranishi and Sudip Seal:

1. *Product-Preserving Preconditioning for Two-Sided Quantized Matrix Multiplication* (extends [arXiv:2607.18745](https://arxiv.org/abs/2607.18745)) — 452 Lean theorems across 48 modules
2. *A Nuclear-Norm Lower Bound for Dithered Scalar Quantization of Matrix Products* ([arXiv:2609.05641](https://arxiv.org/abs/2609.05641)) — 121 Lean theorems across 3 modules
3. *A Second-Moment Theory for Floating-Point Reduction Trees* ([arXiv:2607.18758](https://arxiv.org/abs/2607.18758)) — 93 Lean theorems across 2 modules
4. *Product-Aware Deterministic Rounding for Quantized Matrix Multiplication* ([arXiv:2609.31641](https://arxiv.org/abs/2609.31641)) — 1,143 Lean theorems across 93 modules

The repository includes 1,809 theorem declarations (2,891 mapped declarations) across 146 Lean modules, with zero `sorry`, `admit`, `native_decide`, or custom axioms. The 95 entries in the proof guide group declarations by mathematical result. One paper theorem can require several Lean proofs.

**Open [index.html](index.html) for the project overview or [guide.html](guide.html) for the interactive proof explorer** in a browser with JavaScript enabled. Choose a paper, open a result and select a Lean name. The source viewer opens the module at that declaration. The equation index locates 127 numbered displays in the four embedded PDFs. A PDF viewer must support page fragments to jump to a page. Original filenames and SHA-256 digests are in [coverage.json](coverage.json). The guide works offline and contains copies of the supplied manuscripts.

## Changes in v5

This release adds 320 theorems in 35 modules. Open **New in v5** in the guide to inspect a field boundary, compare three solver executions and change the requested spectral tolerance. The examples link to the Lean statements.

| Question | Main results | Run after building |
|---|---|---|
| Which verifier model is equivalent to the binary machine? | `machine_iff_stream`, `wire_iff`, `unrestricted_equivalence_false` | [ReplayDemo.lean](ReplayDemo.lean) |
| How many arithmetic gates does the solver execute? | `run_three_gates`, `run_heavy_gates`, `three_guarantee`, `heavy_guarantee` | [ExecutionDemo.lean](ExecutionDemo.lean) |
| When does rational Jacobi meet its tolerance? | `spectral_rate`, `solve_tolerance_spec`, `projectors_converge`, `fixed_precision_stalls` | [JacobiDemo.lean](JacobiDemo.lean) |

The guide also covers the reductions from binary machines to 3-SAT, PARTITION and MAX-CUT, the signed walk in rounding A.1 and the Hanson–Wright bound in preconditioning B.1–B.2. Each theorem is counted once even when two papers use it.

## Coverage

| Manuscript | Lean theorems | Proved | Partial | Gap | Definition or assumption | Author question | Counterexample |
|---|---:|---:|---:|---:|---:|---:|---:|
| Product-preserving preconditioning | 452 | 33 | 0 | 0 | 1 | 0 | 0 |
| Nuclear-norm bound | 121 | 15 | 0 | 0 | 1 | 4 | 0 |
| Reduction trees | 93 | 13 | 0 | 0 | 2 | 0 | 1 |
| Product-aware rounding | 1,143 | 20 | 0 | 0 | 2 | 3 | 0 |
| **Total** | **1,809** | **81** | **0** | **0** | **6** | **7** | **1** |

A proved entry covers the mathematical claim identified in its scope, under the hypotheses and representation shown in Lean. The counts include equations and secondary results. They are unsuitable for estimating the fraction of research effort completed. Partial entries give the exact proved part and identify missing arguments. A gap has no Lean proof here. Questions posed by the authors have their own category. Empirical measurements, training runs, plots and performance claims are outside the proof counts.

**Reduction trees, Proposition 4.4, PDF p. 7.** If a zero-variance leaf must be retained, the strict Huffman entropy upper bound fails for weights (1,0). Every full two-leaf tree has both depths equal to one. Weighted cost and the proposed upper expression are both 1. See `Atlas.Trees.zero_weight_obstruction`. The proof of Huffman optimality permits zero weights. For positive total weight it proves the entropy lower bound. The strict upper bound uses strictly positive weights. See `Atlas.Trees.Code.huffman_entropy`.

## Reading the results

### The concentration proof

[HansonWright](Atlas/HansonWright.lean) takes independent standardized entries. Each is measurable, centered, has second moment at most one and has a finite Orlicz scale with ψ₂ norm at most κ. Zero noise scales are allowed. The spectral cap L is nonnegative, including for an empty output. With S = MᵀM the upper tail of ‖XᵀM‖² above tr S + Cκ(√(‖S‖²_F t) + Lt) is at most exp(−t), for Cκ = 1024(κ+1)⁴. This conservative constant suffices for (47).

1. [HWScalar](Atlas/HWScalar.lean) bounds the exponential moment of a scalar quadratic plus a linear term.
2. [HWMatrix](Atlas/HWMatrix.lean) proves the rank-one update preserves the cap and pays the integration cost from a trace and squared Frobenius bound.
3. [HWIntegral](Atlas/HWIntegral.lean) applies the scalar bound successively using independence. [HWBound](Atlas/HWBound.lean) selects the Chernoff parameter.
4. The block Gram reduction gives the row inequality. Transposition gives the column inequality. [Certificate](Atlas/Certificate.lean) adds deterministic absolute bounds for the product of errors. Independence across the two factors is unnecessary.

### The walk

[WalkPotential](Atlas/WalkPotential.lean) and [WalkSteps](Atlas/WalkSteps.lean) control the two-point step and the Gram–Schmidt residual. [WalkProcess](Atlas/WalkProcess.lean) and [WalkSampler](Atlas/WalkSampler.lean) propagate the estimate to a sampler on a uniform real seed. [WalkProof](Atlas/WalkProof.lean) proves the signed MGF bound with variance proxy 40. [WalkCorollary](Atlas/WalkCorollary.lean) proves (20) and (21) for one ambient sampler. Its expected squared loss is at most 10 R² rank(V).

[WalkRational](Atlas/WalkRational.lean) evaluates a particular rational seed. A fixed grid of seeds may bias the law. Use `runTickets` from [WalkTickets](Atlas/WalkTickets.lean) with a fresh, conditionally uniform integer below each requested denominator for the proved law. There are at most n draws. The walk count uses exact scalar operations and excludes bit complexity, random-bit production and indexing.

### Encodings and complexity

[SourceHardness](Atlas/SourceHardness.lean) contains the classification statements. For a target L, `MachineHard L` means that every binary language recognized in the following machine model has a polynomial many-one reduction to L. All the new classification theorems start at this machine definition. They require no prior assumption of PARTITION, MAX-CUT or 3-SAT hardness.

* [CookMachine](Atlas/CookMachine.lean) defines a finite-state machine with a finite alphabet, a semi-infinite tape and one binary choice per step. A left move at zero leaves the head at zero. Each yes input has an accepting branch by a polynomial clock p. No branch accepts a no input at any time. Rejecting branches may continue. With T = 2p + 1, an acceptance signal has time to reach cell zero.
* [CookGates](Atlas/CookGates.lean), [CookTableau](Atlas/CookTableau.lean) and [CookUniform](Atlas/CookUniform.lean) turn this computation into 3-CNF. One choice bit is shared across all cells at a time step. An update implication takes three clauses. Positive facts forced inside the backward cone suffice for soundness. Completeness uses the actual trajectory. For an alphabet enumeration of length s with u rejected symbols there are T + 1 + 6s³T(T + 1) + u clauses. The enumeration and transition table are fixed per machine.
* [Complexity](Atlas/Complexity.lean) and [ComplexityCosts](Atlas/ComplexityCosts.lean) define the target encodings and the uniform program language. `MachineHard.binary_bound` controls the cost and output length together by a polynomial in the original input bit count. These reductions use the stipulated binary traffic cost of `Runs`. The separate Boolean gate counts below concern scalar solver operations.

#### Which equivalence holds?

On binary strings, `machine_iff_stream` in [VerifierEquivalence](Atlas/VerifierEquivalence.lean) proves **MachineNP L ↔ StreamNP L**. The verifier consumes the certificate from the right. Its state consists of a finite control, the tape left of the head in reverse order and a list starting at the current cell. Missing cells read as blanks. [ReplayTape](Atlas/ReplayTape.lean) proves equality with machine execution and [ReplayCost](Atlas/ReplayCost.lean) proves the typed cost bound. In the reverse direction, `assemble` compiles the transition table into a one-tape machine. Each yes input has a short witness. Soundness applies at every witness length. `hardness_iff_stream` transports the source class in the reductions.

For a typed input, `MachineOnCodes L` asks for a binary language agreeing with L on every valid code. [EncodedVerifier](Atlas/EncodedVerifier.lean) proves `wire_iff` for a `Fast` encoder. The corresponding `WireVerifier` runs on encoded bits and requires short witnesses for all accepted strings, including accepted strings outside the code range. Fast encoding is closed under products and lists and holds for bits. Both verifier forms embed in the original typed `InNP`.

**Why the unrestricted equivalence fails.** The original `Wire` requires prefix separation. It permits a noncomputable field boundary. [WireDiagonal](Atlas/WireDiagonal.lean) numbers finite machines and constructs a predicate that disagrees with each machine on its own probe. [WireBoundary](Atlas/WireBoundary.lean) uses that predicate to decide whether a key's code ends with two extra bits, 10. After the ordinary code for n, the remaining bits are always 100. Either 10 belongs to the key and 0 denotes an empty list, or 100 denotes a singleton list. Every probe is valid, and each codebook gives a unique parse.

A typed program can project the second field and test its length. This predicate is in typed P. No machine can recognize the same answers on every valid probe. See `valid_probe`, `no_general_compiler` and `unrestricted_equivalence_false`. This refutes the equivalence quantified over arbitrary encodings. The converse from every unrestricted `InNP` verifier on the standard `List Bool` type to `MachineNP` is a separate question left unproved here. Earlier transfer statements using the typed `Hard` retain their explicit `Complete` hypotheses.

#### The two reductions

1. [PartitionGadget](Atlas/PartitionGadget.lean), [PartitionWitness](Atlas/PartitionWitness.lean) and [PartitionCost](Atlas/PartitionCost.lean) reduce 3-SAT to positive binary PARTITION. A base-16 column enforces a complementary pair. A clause column has three literal occurrences, two slack items worth 1 and 2, and an anchor worth 2. Its total is 8. On the side without the anchor, a balanced sum of 4 exists exactly when at least one occurrence is true. A spare pair makes the empty formula legal. [ReductionSizes](Atlas/ReductionSizes.lean) gives at most 2 + 14m items, each using at most 4 + 16m bits for m clauses.
2. [CutHardGadget](Atlas/CutHardGadget.lean) and [CutHard](Atlas/CutHard.lean) produce a simple graph with 1 + 11m vertices, 13m edges and target 11m. An occurrence rank selects a complementary pair, even when variable identifiers are large or repeated. Five vertices belong to each clause. Four links and two triangles can supply eight crossing edges precisely for a satisfied clause when the complement vertices encode the assignment. The proof recovers a satisfying assignment from any winning cut.

[ComplexityBalanced](Atlas/ComplexityBalanced.lean) and [ComplexityRank](Atlas/ComplexityRank.lean) supply the padding, rank-one maps and pseudopolynomial algorithms. The rank-one input is the generating column. [ComplexityGraph](Atlas/ComplexityGraph.lean), [ComplexityReduction](Atlas/ComplexityReduction.lean) and [ComplexityObjectives](Atlas/ComplexityObjectives.lean) cover the graph, incidence, signed-matrix and Gram-factor versions. `MachineStrong` includes the bounded-magnitude condition in the reduction. The explicit PSD matrix version retains a domain promise. The Gram-factor version has an ordinary verifier.

### Bounded folds and calibration

The Lean planner stores B by columns. Provide positive rational endpoints, grid ratio ρ ≥ 1 and s steps reaching the upper endpoint. [FoldLP](Atlas/FoldLP.lean) checks the sign of the active-set slope over 2ᴷ subsets. [FoldOptimal](Atlas/FoldOptimal.lean) proves that a passing test certifies global identity optimality. If the identity is infeasible or fails the test, [FoldSolver](Atlas/FoldSolver.lean) finds the grid minimum among (s+1)ᴷ tuples. Each coordinate rounds down within a factor ρ. Only the inverse side can grow, so the resulting leading or full score is at most ρ² times that of any feasible real fold. This is an approximation to the continuous problem, suited to small K.

[FoldPipeline](Atlas/FoldPipeline.lean) accepts a finite dictionary of row assignments with rational transform pairs. A pattern may have unused domains. It verifies inverses, includes the unmodified reference, fits a fold per domain and scores each candidate. Set e = 0 for the leading objective and e = Kc² for the full score. Parameter q gives codes from −(q+1) through q+1, so INT8 uses q = 126. Ties round toward positive infinity. Copy counts use distinct transformed B codes and step metadata. The planner filters by copy budget and predicted cutoff, then minimizes total squared held-out loss, breaking ties by copies. An empty calibration batch selects by prediction. All calibration matrices share B. The approximation bound concerns predicted fold loss, with no implied approximation guarantee for RTN or optimization over arbitrary transform families.

#### Generate a dictionary in Lean

[Structured](Atlas/Structured.lean) takes matrices directly. `Rows m k` encodes m vectors of length k+1. Store A by row and B by column. The third argument d requests d+1 domains. For example, in [StructuredDemo.lean](StructuredDemo.lean) the following line requests two row domains with a two-slice hierarchy.

~~~lean
#eval (proposals A0 B0 1 {slices := some [2]}).map fun s =>
  (List.ofFn s.partition.labels, s.partition.priceQ, s.patterns.length)
~~~

The result has labels [0, 1, 1, 1], cost 427 and 13 patterns. The hierarchy-to-flat ratio is 241/943. The same demo runs `runStructured` with calibration, checks tied profiles, zero energy and invalid settings, and exercises a nondiagonal Gram matrix.

* [StructuredProfiles](Atlas/StructuredProfiles.lean) uses exact ratios of offset magnitudes to compare log distances. Farthest-first centers give a factor-two radius guarantee in log distance. A center owns its index even in a tie. The generator chooses a minimum-cost partition over the supplied offsets.
* [StructuredRotations](Atlas/StructuredRotations.lean), [StructuredHead](Atlas/StructuredHead.lean) and [StructuredMetrics](Atlas/StructuredMetrics.lean) generate rational orthogonal transforms, partial Householder alignment, coherence scores and equal contiguous slice statistics. For a Sylvester order with irrational normalization, the sign matrix still gives coherence scores. The rational dictionary omits that normalized transform and uses a butterfly target for the head.
* [StructuredJacobi](Atlas/StructuredJacobi.lean) and [StructuredSpectrum](Atlas/StructuredSpectrum.lean) sort the diagonal of a rationally rotated weighted Gram matrix. The reported off-diagonal squared mass equals the sum of squared frame residuals and bounds each ordered eigenvalue error squared, including ties. Zero residual implies exact diagonalization. Arbitrary fixed budgets can miss a prescribed tolerance. The solver below chooses budgets from the input.
* [StructuredBound](Atlas/StructuredBound.lean) proves the head and tail estimate for the computed energies under a rational Sylvester target. The spectral report for (27) requires zero residual. `structured_planner` proves that a returned plan preserves the unquantized product and minimizes the selected score over feasible generated candidates, with ties resolved by storage.

[structured.py](structured.py) remains an optional comparison. Its numerical spectral routine can propose different rotations. The Lean path requires no Python, SymPy export or external eigensolver.

#### Certified Jacobi convergence

For a symmetric rational K × K matrix M let G be its squared Frobenius norm and s the sum of squares of its off-diagonal entries. With b bisections per plane and F planes, [JacobiRate](Atlas/JacobiRate.lean) proves

~~~text
‖M U − U diag(d)‖²_F ≤ max(2 K² (16 (G + 1) / 2^b)², (1 − 1/K²)^F s).
~~~

[JacobiBisection](Atlas/JacobiBisection.lean) bounds the remaining pivot after a rational rotation. [JacobiEnergy](Atlas/JacobiEnergy.lean) tracks the decrease in off-diagonal energy. [JacobiConvergence](Atlas/JacobiConvergence.lean) gives convergence of the residual and ordered eigenvalues as b and F both tend to infinity. For a set of ranks separated from its complement by γ > 0, [JacobiProjector](Atlas/JacobiProjector.lean) bounds the squared Frobenius error of the projector by 4K²/γ² times the squared residual. This covers unions of entire eigenspaces. A tied eigenspace need not determine individual eigenvectors.

[JacobiStagnation](Atlas/JacobiStagnation.lean) supplies a Gram matrix for each fixed b. Its diagonal is 2 and 2 + 32(2^(b+1))², with off-diagonal entries 2. Its squared residual remains 8 for every plane budget.

Let D(x) be one plus the natural-number base-two logarithm of the ceiling of x, with D(0) = 1. [JacobiBudget](Atlas/JacobiBudget.lean) chooses b = D(32K(G + 1)/ε) and a cap F = K²D(s/ε²). [JacobiSolve](Atlas/JacobiSolve.lean) computes the first successful prefix and replays it. `solveTolerance M t ε` succeeds exactly for symmetric M and positive ε. The residual norm and each ordered eigenvalue error are at most ε. The plane bound excludes numerator and denominator growth.

For M = [[5,2],[2,2]] and ε = 10⁻⁸ the first plane succeeds with b = 38 and a cap of 228. The three-dimensional planner example takes 7 of 396 planes at ε = 10⁻⁵. See [JacobiPlanner](Atlas/JacobiPlanner.lean) for `proposalsAt`, `runStructuredAt` and `tuned_planner`. An exact spectral identity that requires zero residual retains that hypothesis.

### Affine rounding and heavy-row enumeration

Use `Data.rows = V` and `Data.bias = g_fix − Vᵀθ`. [SolverSearch](Atlas/SolverSearch.lean) uses rational ellipsoids, a gradient or box cut, a dual-gap certificate, an integer square root and downward snapping. The bound allows a real comparator on the boundary and singular data. With n rows and precision parameter b the iteration ceiling is 8192 n²(n + 2b + 3). Early stopping matters in practice. [SolverRound](Atlas/SolverRound.lean) computes the rank, null directions and binary completion. With row norms bounded by R its additive term is rR²/4 + η.

[SolverPipeline](Atlas/SolverPipeline.lean) solves each heavy face and selects the least-loss binary result. For positive energy and rank, ε and η, the guarantee is OPT + ε‖V‖²_F/12 + η. The traversal visits 2^|H| leaves, at most 2^⌈3r/ε⌉. [SolverRates](Atlas/SolverRates.lean) proves the scalar work bound as a polynomial per leaf. [SolverIteration](Atlas/SolverIteration.lean), [SolverPivot](Atlas/SolverPivot.lean), [SolverWall](Atlas/SolverWall.lean) and [SolverComplete](Atlas/SolverComplete.lean) bound operand sizes throughout the computation. The pivot proof uses ratios of minors. A common denominator prevents repeated wall moves from multiplying the whole state width at every step.

#### Primitive bit costs

[BitCostCells](Atlas/BitCostCells.lean) charges one gate for each AND, OR, XOR and NOT. Constant bits, fan-out and routing are free. Inputs use fixed-width unsigned magnitudes and separate sign bits. [BitCostWords](Atlas/BitCostWords.lean), [BitCostEuclid](Atlas/BitCostEuclid.lean) and [BitCostRoots](Atlas/BitCostRoots.lean) implement word arithmetic, division, gcd, integer square root and binary logarithm. Two Euclidean steps per bit suffice. [BitCostRational](Atlas/BitCostRational.lean) and the rounding modules implement canonical rational arithmetic, comparisons, signed rounding, grid snapping and the solver's rational root approximation. Natural division requires a positive divisor. Rational division by zero follows Lean's total convention.

[BitCostScalar](Atlas/BitCostScalar.lean) proves the output and exact gate count for all 24 opcodes. With input width w the following are examples.

| Operation | Boolean gates |
|---|---:|
| Natural addition | 5w |
| Natural multiplication | w(14w + 5) |
| Natural quotient and remainder | w(11w + 12) |
| Greatest common divisor | 2w(w(11w + 12) + 15w) |
| Upper bound for any one opcode | 3140w³ + 10861w² + 11836w + 4153 |

[BitCostTransfer](Atlas/BitCostTransfer.lean) sums these costs over a legal trace. [BitCostProfile](Atlas/BitCostProfile.lean) gives a polynomial word width from the setup, iteration and elimination budgets. [BitCostApplication](Atlas/BitCostApplication.lean) instantiates the networks on the precision calculation, the root and two snapped entries of an ellipsoid update, a pivot entry and a heavy-row comparison.

#### Gate counts from solver execution

[ExecGates](Atlas/ExecGates.lean) runs each arithmetic network on the operands emitted by the solver. [ExecBoxSearch](Atlas/ExecBoxSearch.lean) handles the oracle, cuts, grids and early exit. [ExecPost](Atlas/ExecPost.lean) covers rank, elimination, wall moves and final comparisons. [ExecHeavySetup](Atlas/ExecHeavySetup.lean) computes the energetic threshold and pinning data. [ExecEnumeration](Atlas/ExecEnumeration.lean) accounts for both descendants and the leaf counter. [ExecSolvers](Atlas/ExecSolvers.lean) proves that the instrumented solvers return the original results.

[ExecEndToEnd](Atlas/ExecEndToEnd.lean) derives the following for η > 0. Each executed network gives the reference output and the sum of its gate counts is exactly `work`. No externally supplied trace or bound on intermediate operands is required.

| Execution | Result | Upper bound on work |
|---|---|---|
| `runThree D η` | `algorithmThree D η` | `threePolynomial (sizeThree D η)` |
| `runHeavy D ε η` | `heavySolve D ε η`, including the count of leaves | `2^card(H) × heavyPolynomial (sizeHeavy D ε η)` |

The size is the sum of both dimensions plus the payload of every row entry, bias entry, η and, for the heavy solver, ε. Each payload counts one sign bit and the bit lengths of the numerator magnitude and denominator. [ExecPolynomial](Atlas/ExecPolynomial.lean) proves the two functions polynomial. `three_guarantee` and `heavy_guarantee` combine costs with the approximation bounds. The gate model excludes control flow, indexing, sorting indices, allocation, memory traffic and host runtime.

[ExecutionDemo.lean](ExecutionDemo.lean) replays every network on the one-row input V = [1], bias −1/2 and η = 1. All three runs return [0], with a peak width of 14 bits.

| Solver | Scalar calls | Boolean gates |
|---|---:|---:|
| Algorithm 3 | 53 | 153,841 |
| Heavy, ε = 1, two leaves | 134 | 358,632 |
| Heavy, ε = 4, one leaf | 67 | 201,394 |

The loop below runs all ten demos. [ExecBoxDemo.lean](ExecBoxDemo.lean) and [PostDemo.lean](PostDemo.lean) isolate the search and rounding stages.

## Build and verify

Install Elan, Git and Python 3.10 or later. In this directory run

~~~sh
lake update
lake exe cache get
lake build
python3 tools/check.py
for file in *Demo.lean; do lake env lean "$file" || exit 1; done
~~~

The toolchain and Mathlib release are both pinned to v4.19.0. Initial dependency setup requires network access. Local builds can reuse the Mathlib binary cache. The archive omits binaries, caches and machine-specific paths.

[Audit.lean](Audit.lean) queries the dependencies of each theorem. [verification.txt](verification.txt) is the recorded Lean output. The check script regenerates the index, rebuilds, runs the queries and checks every name against the standard foundations propext, Classical.choice and Quot.sound. It rejects custom axioms and placeholder dependencies. The kernel checks the formal statement. Checking that a statement captures a paper result is a separate mathematical review.

To inspect the recorded output without Lean, run

~~~sh
python3 tools/check.py --recorded
~~~

This checks names and dependencies against the saved log. After a source edit, rerun the live check. The included verification used Lean 4.19.0 under `lake env`, locally staged dependency sources and matching Mathlib compiled objects. Each module was built from source in a separate directory. All 2,891 indexed names were checked against the combined import. The same axiom queries as Audit.lean ran in four batches, then their output was restored to declaration order. The Git installation route above was not exercised in this environment.

## Proof paths

### Two-sided products

[Moments](Atlas/Moments.lean), [Weighted](Atlas/Weighted.lean) and [Preconditioning](Atlas/Preconditioning.lean) contain the covariance algebra, gauge identities, hierarchy and leading bounds. The moment interface takes the diagonal moments as inputs. [Supplement](Atlas/Supplement.lean) and [DitherGrid](Atlas/DitherGrid.lean) cover the scalar dither law, including saturation of the index and boundary ties. [Quantizers](Atlas/Quantizers.lean) evaluates the INT8 example.

[Ranges](Atlas/Ranges.lean) proves epigraph tightness and the clipping optimum. [Directions](Atlas/Directions.lean) proves the identity criterion with ties. [Allocation](Atlas/Allocation.lean) derives storage stationarity and the continuous density optimum. [Fourier](Atlas/Fourier.lean) treats harmonic tails and the residue diagnostic. [Occupancy](Atlas/Occupancy.lean), [Scaling](Atlas/Scaling.lean), [Partitions](Atlas/Partitions.lean) and [Search](Atlas/Search.lean) cover random ties, output-axis scaling, covering and finite search.

[Frames](Atlas/Frames.lean) constructs a reflector list sending the selected source directions to the targets. [SignTail](Atlas/SignTail.lean) and [RandomFrames](Atlas/RandomFrames.lean) share the coordinate estimates with the nuclear-norm development. [Concentration](Atlas/Concentration.lean) provides the block interface instantiated by the Hanson–Wright proof above.

### Gauge bounds

[Nuclear](Atlas/Nuclear.lean) reduces the noise bound to the product of energies. [NuclearExtensions](Atlas/NuclearExtensions.lean) constructs the thin SVD, a path through invertible gauges, regularized optima, DCT-II rotations and a sign scan with its arithmetic cost. [NuclearProbability](Atlas/NuclearProbability.lean) derives simultaneous estimates under measure-preserving rotations or coordinate flips. These assumptions specify the law needed in the proofs.

### Reduction trees

[Trees](Atlas/Trees.lean) uses incidence matrices and recursive trees for cost and variance identities. [TreeLimits](Atlas/TreeLimits.lean) proves the conditional recurrence, blocking exponents, independent-entry RMS bounds, Huffman optimality and the qualified entropy inequalities.

### Rounding decisions

[Discrepancy](Atlas/Discrepancy.lean) treats the box relaxation and rank reduction. [RoundingExtensions](Atlas/RoundingExtensions.lean) covers product measures, elimination, cached decisions, descent and the discrete reductions. [WalkNet](Atlas/WalkNet.lean) constructs the half-net by a volume argument and derives the rank-sensitive guarantee under the signed-walk hypothesis. The exact-real operation counts exclude bit complexity and floating-point rounding.

## Experiments

[MatrixLab.ipynb](MatrixLab.ipynb) includes 35 executed Python cells. The assertions use SymPy. Examples cover complete enumeration with clipping and weights, symbolic dither moments, a quantizer ranking reversal, bit allocation, slice overlap, the nuclear floor, sign selection, tree kernels, the entropy counterexample, null-space rounding and bias correction. Six additional experiments explore coupled storage, clipping thresholds, nonuniform density, random ties, entropy bounds and the balanced-subset table. Sections 5–7 add the pivot budget, exact walk law, threshold checks, rational ellipsoid trace, fold grid and an editable Lean generator call followed by a SymPy comparison. Sections 8–9 cover the local 3-CNF gate, 4,161 formulas, graph gadgets, Boolean price formulas and a rational Jacobi step. Sections 10–12 compare tape executions, decode field boundaries, replay solver gates, test the Jacobi tolerance and construct examples that stall at fixed precision. Run the setup cell first. For live Lean calls, launch Jupyter from the built project directory or set ATLAS_LEAN_PROJECT to it. The other notebook experiments run standalone.

~~~sh
python3 -m pip install -r requirements.txt
python3 -m jupyter lab MatrixLab.ipynb
~~~

Run the same assertions without starting a notebook server with

~~~sh
python3 tools/replay.py
python3 structured.py
~~~

## Extend the formalization

1. Pick a result from [claims.csv](claims.csv). Inspect its assumptions in the module and compare with the corresponding PDF page.
2. Add a declaration to the relevant namespace. Record its local name, status and exact remaining obligations in [coverage.json](coverage.json). Each declaration appears in [declarations.csv](declarations.csv).
3. Run the live check. It refreshes both CSV files and the audit. The source index is a lightweight parser for the declaration layout used here.
4. Run the notebook again if examples change. Rebuild the guide with the command below. It reads the PDF bytes from the existing guide and verifies their hashes. Pass a directory containing the originals as an argument to build from those copies instead.

~~~sh
python3 tools/guide.py
~~~
