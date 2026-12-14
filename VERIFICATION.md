# What has been checked

## Environment

Use Git, Python 3.10 or later, and Lean **4.22.0** with `lake` on `PATH`. Prepare a separate, clean [Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/79e94a093aff4a60fb1b1f92d9681e407124c2ca). If you do not already have one, run the following **outside** this repository:

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib
cd mathlib
git checkout --detach 79e94a093aff4a60fb1b1f92d9681e407124c2ca
lake exe cache get
lake env lean --version
```

From this repository's root, replace `/path/to/mathlib` with that checkout. Each command writes its report beside the sources.

## Orbit closures and closed invariant sets

```sh
python -B -X utf8 operator-powers/verify_orbit_theorem.py /path/to/mathlib --jobs 5
```

The [runner](operator-powers/verify_orbit_theorem.py) follows the local imports of [OrbitTheorem](operator-powers/OrbitTheorem.lean) and compiles them into an empty directory, with warnings treated as errors. Its search path contains the fresh project directory and the Mathlib and package libraries. It checks the exact source and dependency-object hashes, exit codes, public axiom reports in source order and four private lemmas in a separate copy with appended reports. A separate Lean file checks the realization signature and prints `@OrbitSeq.explicit`. `--jobs` controls parallelism; omit it to use three workers.

The [report](operator-powers/orbit-theorem-lean.json) covers **341 modules, 1,274 public theorems and 4 private lemmas**, including supporting results. Inspect `modules.OrbitTheorem.stdout`, `privateChecks` and `signatureCheck`. `OrbitSeq.explicit` and `OrbitSeq.realization` use only `propext`, `Classical.choice` and `Quot.sound`. The runner rejects proof placeholders and nonstandard axioms. The source hashes are for the LF bytes in Git; object hashes bind inputs within a run and can vary with the environment.

For the deposited run, after the full clean build, two modules were recompiled to remove whitespace in `OrbitEnergyBridge.lean` and `OrbitGrowthGeometry.lean`. The resulting object bytes, input hashes, Lean output and axiom lists were identical. `buildProvenance` records both pairs of source hashes. The final source and object closure, private lemmas and theorem signature were rechecked. Running the command above on the published sources performs a single clean build and does not need the earlier files.

The [path construction](operator-powers/OrbitTowerBuild.lean) and [limit](operator-powers/OrbitTowerLimit.lean) supply the premises of the earlier conditional reductions. [The space model](operator-powers/OrbitSeqSpace.lean) and [finite-exponent isometry](operator-powers/OrbitMatrixActionSpace.lean) identify the actual sequence spaces. [The matrix series](operator-powers/OrbitMatrixAction.lean) is checked on arbitrary vectors. The [statement audit](operator-powers/orbit-statement.md) follows the quantifiers through [unique orbit ideals and generators](operator-powers/OrbitExplicit.lean) and the [closed-set correspondence](operator-powers/OrbitClosed.lean). The stronger quotient assertion only requires the lower subspace to be closed.

To check the formulation directly in terms of arbitrary sets, run the following **after** the main build with the same Mathlib checkout:

```sh
python -B -X utf8 operator-powers/verify_orbit_statement.py /path/to/mathlib
```

The [separate corollary](operator-powers/OrbitStatementCheck.lean) uses the actual coordinates, iterates, inclusions and set unions. It proves that a set is closed and forward invariant if and only if it has a unique representation by a closed lower family. The [second runner](operator-powers/verify_orbit_statement.py) matches all local objects to the preceding report before checking the corollary. Its [record](operator-powers/orbit-statement-lean.json) is separate from the 341 modules above. This checks the formulation, not an independent proof of existence.

To typeset the [paper](output/pdf/orbit-realization.pdf), run `pdflatex -halt-on-error orbit-realization.tex` twice from `operator-powers/`. Keep both included TeX files beside the main document. The finite diamond count is a consequence of the general theorem, not a separate Lean enumeration. Sections 10–14 of the earlier [orbit notes](operator-powers/orbit-join.md) are outside this verification.

## Finite lattices, the reciprocal-weight shift and the two C*-algebra theorems

```sh
python -B -X utf8 operator-powers/verify_join_limit.py --cycle /path/to/mathlib
python -B -X utf8 operator-powers/verify_nilpotent_rates.py /path/to/mathlib
python -B -X utf8 operator-powers/verify_cstar_approx.py /path/to/mathlib
python -B -X utf8 operator-powers/verify_cstar_lift.py /path/to/mathlib
```

The [finite-lattice runner](operator-powers/verify_join_limit.py) checks the Mathlib revision and cleanliness, creates a fresh directory for project objects, compiles in dependency order with warnings as errors and checks the axiom reports against the source declarations. Without `--cycle` it checks only a **conditional reduction**; `--interpolation` checks only the interpolation module. Neither suffices for the existence theorem.

The [complete record](operator-powers/join-cycle-lean.json) contains **50 modules and 285 public theorem declarations**. The local import closure of [JoinTheorem](operator-powers/JoinTheorem.lean), including itself, contains 49 modules. [JoinDiamondStep](operator-powers/JoinDiamondStep.lean) is a separate finite example. The declaration count includes supporting lemmas. In `modules.JoinTheorem.stdout` inspect the axiom reports, the actual types and the expanded definitions. The field `unconditionalRealization` is a label, not a proof.

- `explicit` has only the finite nontrivial lattice assumptions. It quantifies over an operator on complex ℓ² and uses an order isomorphism onto the subtype of **all** closed invariant submodules. Strict intervals use actual quotients.
- [JoinAdvance.path](operator-powers/JoinAdvance.lean) supplies the infinite recursion; [JoinRealize.assemble](operator-powers/JoinRealize.lean) constructs the geometry, operators and tests on ℓ². `data` feeds these to [JoinLimit.local_reduction](operator-powers/JoinLimit.lean). No sequence of layers or exclusion criterion is assumed in the final theorem.
- `five` enumerates the diamond and `exact_scope` handles the one-element exception. See the [paper](output/pdf/finite-lattice-realization.pdf) and [statement audit](operator-powers/join-limit-audit.md).

The current finite-lattice run reports exit code zero and only subsets of `propext`, `Classical.choice`, `Quot.sound`. Its deposited record uses placeholders for machine-specific paths; source SHA-256 values, Lean output and exit codes are preserved. Hash the LF source bytes, not the objects. Fresh directory names and path separators may differ on reruns. Each verification scope is stated separately; these checks concern Lean declarations, not priority or the handwritten prose.

## Distance to nilpotents in a C*-algebra

The [runner](operator-powers/verify_cstar_approx.py) rebuilds only the six project modules needed by [CStarApprox](operator-powers/CStarApprox.lean) in a fresh directory. The [record](operator-powers/cstar-approx-lean.json) covers 27 theorem declarations. Inspect `modules.CStarApprox.stdout` for the exact types of `distance_nilpotents` and `quasinilpotent_closure`. Their only algebra assumption is `NonUnitalCStarAlgebra A`. The spectral radius uses the forced unitization, whereas `Metric.infDist` and `closure` are in the original algebra.

[CStarUnit](operator-powers/CStarUnit.lean) identifies `positivePower b n` with the product of `n+1` copies of `b` and pulls nilpotents back from the unitization. [CStarWeight](operator-powers/CStarWeight.lean) constructs the finite weight. [CStarCut](operator-powers/CStarCut.lean) proves the order and error bound for the explicit triangular sum, using [CStarRamp](operator-powers/CStarRamp.lean) and [CStarRow](operator-powers/CStarRow.lean). The [paper](output/pdf/cstar-approximation.pdf) discusses sharpness and continuity separately. The build does not assume or prove a quotient lifting theorem.

## Norm-preserving quasinilpotent lifts

The [combined runner](operator-powers/verify_cstar_lift.py) follows the imports of [CStarLift](operator-powers/CStarLift.lean), [CStarApprox](operator-powers/CStarApprox.lean) and [CStarPerturbation](operator-powers/CStarPerturbation.lean) recursively. It compiles with warnings treated as errors and no previous project objects on `LEAN_PATH`. The [record](operator-powers/cstar-lifts-lean.json) covers 35 modules and 106 public declarations, including the 27 in the independent distance check. The lifting import closure alone contains 33 modules including its entry point. See `modules.CStarLift.stdout` for the full type and axiom report of `Recut.quasinilpotent_lift`.

`modules.CStarPerturbation.stdout` gives the type and axiom report for `Recut.kernel_perturbation`. The correction is chosen before the tolerance. Both strict approximation inequalities use the same nilpotent element and its image. The nilpotent element need not map exactly to the target.

- The map is an arbitrary surjective complex nonunital star algebra homomorphism. The spectral radii are in the forced unitizations. The preimage, quotient equality and norm equality are in the original algebras.
- [CStarStable](operator-powers/CStarStable.lean) and [CStarCompress](operator-powers/CStarCompress.lean) use high powers and an ordinary approximate unit of the kernel. [CStarWalk](operator-powers/CStarWalk.lean) proves `FiniteLift`; it is **not** an assumption of the final theorem.
- [CStarRecutStage](operator-powers/CStarRecutStage.lean) constructs a nilpotent and a short path starting at its image. [CStarAdvance](operator-powers/CStarAdvance.lean) preserves a growing list of strict tests, [CStarRecutLimit](operator-powers/CStarRecutLimit.lean) controls a single limit, and [CStarSimilarity](operator-powers/CStarSimilarity.lean) attains the exact norm.

The [paper](output/pdf/cstar-lifting.pdf) does not rely on the conditional fixed-order path argument present in some supporting modules. The formal theorem does not assert simultaneous preservation of prescribed higher power norms, or an extension theorem for continuous families.

## v0.6.0 · Matrix size and compact perturbations

[CubicGapArithmetic.lean](operator-powers/CubicGapArithmetic.lean) checks a Hilbert space column estimate, scalar propagation and conversion of error bounds, two numerical comparisons and a lower-limit implication **assuming** the block bounds. The [run record](operator-powers/cubic-gap-lean.json) has exit code 0; its seven declarations use only `propext`, `Classical.choice` and `Quot.sound`. With Lean **4.22.0** in a built [Mathlib checkout at 79e94a0](https://github.com/leanprover-community/mathlib4/tree/79e94a093aff4a60fb1b1f92d9681e407124c2ca), use:

```sh
lake env lean /absolute/path/to/operator-powers/CubicGapArithmetic.lean
```

Separately, run [the graph diagnostic](operator-powers/check_cubic_rigidity.py) in the repository root with assertions enabled and NumPy installed (recorded version **2.4.6**):

```sh
python operator-powers/check_cubic_rigidity.py
```

It prints JSON to standard output. The [recorded run](operator-powers/cubic-rigidity-checks.json) covers 63 graphs, 819 vertices, 378 coefficient compressions and 100 square-zero comparisons. The lifting and similarity arguments, dilation, free group norm estimate, strong asymptotic freeness and the passage to the Calkin algebra are not formally verified. The [finite-dimensional algebra theorem](operator-powers/finite-algebra-lifts.md) is a handwritten argument.

## v0.5.0 · A metric obstruction to lifting

[OlsenPairs.lean](operator-powers/OlsenPairs.lean) proves `limit_of_approximate_pairs`: in a complete metric space, a pairwise bound with vanishing errors yields a Lipschitz lift on the embedded limit set under the stated subsequence hypotheses. The contrapositive `unbounded_pairs` **assumes** there is no such lift and produces a violating pair in each tail. The [recorded run](operator-powers/olsen-pairs-lean.json) exited with code 0 and reported only `propext`, `Classical.choice` and `Quot.sound`.

From a built [Mathlib checkout at 79e94a0](https://github.com/leanprover-community/mathlib4/tree/79e94a093aff4a60fb1b1f92d9681e407124c2ca) with Lean **4.22.0**, substitute the absolute source path:

```sh
lake env lean /absolute/path/to/operator-powers/OlsenPairs.lean
```

The [manuscript](operator-powers/olsen-pairs.md) supplies the graph operator, quotient computations, passage to a linear section and non-liftability input. These arguments, the common similarity, finite blocks and approximation-property claims are outside the formalization.

## Reciprocal-weight shift (extended since v0.4.0)

[NilpotentRates.lean](operator-powers/NilpotentRates.lean) defines a bounded operator on complex Hilbert space with weights $1/(i+1)$, indexed from $i=0$. The theorem `quasi` gives spectral radius zero. For $N^m=0$ and $m>0$, `explicit_lower` gives $\|W-N\|\ge 1/[4(m+1)(m+2)]$, and `root_bound` gives $\|W-N\|^{1/m}\ge1/24$. The statement `liminf_bound` applies to any sequence of positive orders, without a growth assumption. `apostol_salinas` packages the counterexample as an existence statement.

Use Lean **4.22.0** and a built [Mathlib checkout at 79e94a0](https://github.com/leanprover-community/mathlib4/tree/79e94a093aff4a60fb1b1f92d9681e407124c2ca). From the **Mathlib checkout**, substitute the absolute path to the source in this repository:

```sh
lake env lean /absolute/path/to/operator-powers/NilpotentRates.lean
```

The [current record](operator-powers/nilpotent-rates-lean.json) covers **32 public declarations**, up from eight in the historical v0.4.0 tag. The [runner](operator-powers/verify_nilpotent_rates.py) also checks the source and the axiom reports. The [paper](output/pdf/nilpotent-shift.pdf) and [source](operator-powers/nilpotent-shift.tex) cover compactness, spectrum, non-nilpotence and two-sided estimates for this shift. `distance_root_limit` gives limit one for the roots of the distances, `growing_orders` gives a liminf of at least one for orders tending to infinity, and `problem_one` negates the original assertion using least orders.

General weights, prescribed decay, the universal envelope criterion, tree model and sharp exponents in the [rates manuscript](operator-powers/nilpotent-rates.md) remain outside this formalization. No part of the [C*-algebra approximation and lifting manuscript](operator-powers/quasinilpotent-lifts.md) is certified by this file.

## Earlier Lean files (standard library)

Use Lean **4.22.0** from the repository root. These files import only `Std`. Each prints its theorems' axiom dependencies. The recorded runs exited with code 0; the only dependencies reported were subsets of `propext`, `Classical.choice` and `Quot.sound`. No proof placeholders or project axioms occur in these files.

```sh
lean --version
lean operator-powers/FiniteJoin.lean
lean operator-powers/CountableJoin.lean
lean operator-powers/HermitePowers.lean
lean operator-powers/SlopeSeparation.lean
lean operator-powers/PairedTest.lean
lean operator-powers/SequenceBranches.lean
lean operator-powers/AtomicJoin.lean
lean operator-powers/OrbitJoin.lean
lean operator-powers/IrrationalStrip.lean
```

| Source | Lemmas and run record | Scope |
|---|---:|---|
| [FiniteJoin](operator-powers/FiniteJoin.lean) | [8](operator-powers/finite-join-lean.json) | Finite order arguments, corrections, index bounds and an error budget. `classify` **assumes** the separation implication. |
| [CountableJoin](operator-powers/CountableJoin.lean) | [6](operator-powers/countable-join-lean.json) | The first missing column, recovery, telescoping and finite witness implications. The geometric hypotheses must still be supplied. |
| [HermitePowers](operator-powers/HermitePowers.lean) | [8](operator-powers/hermite-powers-lean.json) | Congruences, degree and block indices, and counting. No analytic functional calculus. |
| [SlopeSeparation](operator-powers/SlopeSeparation.lean) | [5](operator-powers/slope-separation-lean.json) | Isolation of an extremal pair of indices under a support hypothesis. |
| [PairedTest](operator-powers/PairedTest.lean) | [5](operator-powers/paired-test-lean.json) | Logical and counting steps, iteration of inclusions and recursion along matching paths. `samePath` **assumes** the one-step pairing identity. |
| [SequenceBranches](operator-powers/SequenceBranches.lean) | [4](operator-powers/sequence-branches-lean.json) | Integer identities for head coordinates and a correction along a distant path. No assertion about cyclicity of infinite sequences. |
| [AtomicJoin](operator-powers/AtomicJoin.lean) | [5](operator-powers/atomic-join-lean.json) | Interpolation coefficients, telescoping and a nilpotence threshold. |
| [OrbitJoin](operator-powers/OrbitJoin.lean) | [5](operator-powers/orbit-join-lean.json) | Closed-set correspondences and finite covers under explicit hypotheses. |
| [IrrationalStrip](operator-powers/IrrationalStrip.lean) | [10](operator-powers/irrational-strip-lean.json) | Chain compression, coefficient extraction, a finite natural-number budget, intertwining of powers and polynomials and a two-step entry identity. The matrix hypotheses, norm bounds, tail decay, tower limit and sign selection are not formalized. |

## Earlier finite diagnostics (through v0.5.0)

Run the following commands from the repository root with Python 3.10 or later, assertions enabled, and `lean` on `PATH`. The scripts use the Python standard library and local helpers, including [matrix routines](operator-powers/check_distributive.py) and the [Lean runner](operator-powers/check_positive_kernel.py). Run in a writable checkout: these commands regenerate the JSON records next to the scripts. Nine also run the corresponding Lean files.

```sh
python -B -X utf8 operator-powers/check_finite_join.py
python -B -X utf8 operator-powers/check_countable_join.py
python -B -X utf8 operator-powers/check_join_analytic.py
python -B -X utf8 operator-powers/check_hermite_powers.py
python -B -X utf8 operator-powers/check_slope_separation.py
python -B -X utf8 operator-powers/check_lp_branches.py
python -B -X utf8 operator-powers/check_paired_test.py
python -B -X utf8 operator-powers/check_sequence_branches.py
python -B -X utf8 operator-powers/check_atomic_join.py
python -B -X utf8 operator-powers/check_orbit_join.py
python -B -X utf8 operator-powers/check_irrational_strip.py
```

| Script | Selected observations from the recorded run |
|---|---|
| [Finite joins](operator-powers/check_finite_join.py) | [50 naturally ordered tables of sizes 2–6 and 4,239 relations](operator-powers/finite-join-checks.json). Isomorphic tables can recur. |
| [Countable joins](operator-powers/check_countable_join.py) | [504 selection patterns and 48 color subsets across three finite models](operator-powers/countable-join-checks.json). In the Boolean example, adding one ternary relation changes the squared distance from 1 to 165888/97844889601. |
| [Analytic germs](operator-powers/check_join_analytic.py) | [2,688 endpoint coefficients in 30 cases and 12 two-chain models](operator-powers/join-analytic-checks.json). These are isolated finite layers. |
| [Hermite powers](operator-powers/check_hermite_powers.py) | [44 confluent systems and 1,752 jet coefficients](operator-powers/hermite-powers-checks.json). |
| [Slope separation](operator-powers/check_slope_separation.py) | [371,396 pairs of supports meeting the witness condition](operator-powers/slope-separation-checks.json) on the listed grids. |
| [Weighted branches](operator-powers/check_lp_branches.py) | [1,746 scalar variance and fixed-slot tests](operator-powers/lp-branches-checks.json), including cases detecting a missing factor of two. |
| [Paired tests](operator-powers/check_paired_test.py) | [24 models with different endpoint slots](operator-powers/paired-test-checks.json); swapping the outer paths fails in all 20 cases with a nonempty outer path. |
| [Sequence branches](operator-powers/check_sequence_branches.py) | [54 exact polynomial orbit hits](operator-powers/sequence-branches-checks.json) in dimensions 9, 27 and 81. These tests do not control tails of arbitrary vectors. |
| [Sequence-space joins](operator-powers/check_atomic_join.py) | [Seven interpolation cases and 196 constant matrix rank comparisons](operator-powers/atomic-join-checks.json). |
| [Orbit closures](operator-powers/check_orbit_join.py) | [816 affine and 370 polynomial model columns](operator-powers/orbit-join-checks.json), plus dual blocks and weight checks. |
| [Open strips](operator-powers/check_irrational_strip.py) | [Seven models, 912 columns each for the power identity and four intertwining relations, 577 slot compressions and 21,412 endpoint entries](operator-powers/irrational-strip-checks.json). The controls detect swapped factors, changed cyclic vectors and deliberately incorrect intertwining coefficients. |

Compare the `counts`, stated hypotheses and `scope` fields, and the Lean theorem names and axiom reports. Executable paths, interpreter versions and platform strings can differ across machines. Source hashes are byte-sensitive, including line endings. A failed negative control means that a deliberately modified formula was detected. The diagnostics do not establish novelty or imply the assertions for all dimensions.
