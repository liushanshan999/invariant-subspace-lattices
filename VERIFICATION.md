# What has been checked

The twelve Lean files have **73 declarations listed in axiom reports**: seven estimates and implications in v0.6.0, two metric lemmas in v0.5.0, eight declarations for the reciprocal-weight shift in v0.4.0 and 56 local lemmas from v0.3.0. These counts refer to the selected declarations, not to independent results. No file proves that a bounded operator with the proposed invariant-subspace lattice exists. The geometry, choice of parameters, convergence, separation of arbitrary vectors and resulting classifications for those constructions remain mathematical arguments in the manuscripts.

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

## v0.4.0 · Reciprocal-weight shift (Lean with Mathlib)

[NilpotentRates.lean](operator-powers/NilpotentRates.lean) defines a bounded operator on complex Hilbert space with weights $1/(i+1)$, indexed from $i=0$. The theorem `quasi` gives spectral radius zero. For $N^m=0$ and $m>0$, `explicit_lower` gives $\|W-N\|\ge 1/[4(m+1)(m+2)]$, and `root_bound` gives $\|W-N\|^{1/m}\ge1/24$. The statement `liminf_bound` applies to any sequence of positive orders, without a growth assumption. `apostol_salinas` packages the counterexample as an existence statement.

Use Lean **4.22.0** and a built [Mathlib checkout at 79e94a0](https://github.com/leanprover-community/mathlib4/tree/79e94a093aff4a60fb1b1f92d9681e407124c2ca). From the **Mathlib checkout**, substitute the absolute path to the source in this repository:

```sh
lake env lean /absolute/path/to/operator-powers/NilpotentRates.lean
```

The [recorded run](operator-powers/nilpotent-rates-lean.json) used the built dependency paths directly, exited with code 0 and reported only `propext`, `Classical.choice` and `Quot.sound` for the eight listed declarations. Check the source SHA-256 and the eight `#print axioms` lines against the record.

The compactness argument, stronger constants, prescribed decay, universal envelope criterion, tree model and sharp exponents in the [rates manuscript](operator-powers/nilpotent-rates.md) are not formalized. No part of the [C*-algebra approximation and lifting manuscript](operator-powers/quasinilpotent-lifts.md) is certified by this file.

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
