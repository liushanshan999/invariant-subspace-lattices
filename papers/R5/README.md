# Manuscripts and formal supplements

Each of the four directories is self-contained apart from the external toolchain and Mathlib. Open the PDF in `paper/`. Its matching TeX source has the same basename. To typeset it, run `pdflatex -halt-on-error <name>.tex` in that directory until cross-references settle (two or three passes). Keep the three additional TeX files alongside the main file for the orbit paper.

| Directory | Main source in `paper/` | Project modules | Public declarations checked |
|---|---|---:|---:|
| `orbit` | `orbit-classification.tex` | 350 | 1,308 |
| `finite` | `finite.tex` | 50 | 285 |
| `cstar` | `cstar-merged.tex` | 35 | 106 |
| `shift` | `shift.tex` | 1 | 32 |

Counts refer to the separate developments. `JoinInterpolation` and `JoinPrice` occur in both the orbit and finite developments, with identical source bytes. Keep the directories separate. The orbit project has four additional private lemmas checked separately; its reader's checks in `probes/` are outside the 350 modules.

## Rebuilding

Extract the archive. Use Python 3.10 or later, Git, Lean and Lake 4.22.0 on `PATH` and a clean, built Mathlib checkout at `79e94a093aff4a60fb1b1f92d9681e407124c2ca`. Build Mathlib and its dependencies first or populate their compiled cache. The checkout's `.lake` directory must be writable. Replace `/path/to/mathlib` with its absolute path. Run the indicated commands from the indicated **working directory**, not from the archive root.

| Working directory | Command |
|---|---|
| `orbit/lean` | `python -B -u -X utf8 rebuild.py /path/to/mathlib --jobs 3` |
| `orbit/lean` | After success, without moving the checkout or the generated objects: `python -B -X utf8 check_paper.py` |
| `finite/lean` | `python -B -X utf8 operator-powers/verify_join_limit.py --cycle /path/to/mathlib` |
| `cstar/lean` | `python -B -X utf8 operator-powers/verify_cstar_lift.py /path/to/mathlib` |
| `shift/lean` | `python -B -X utf8 operator-powers/verify_nilpotent_rates.py /path/to/mathlib` |

The orbit driver checks all 350 modules, including the classification and direct statement. Running only `verify_orbit_theorem.py` covers a smaller graph. The C*-algebra driver imports utilities from `verify_join_limit.py`; the latter is not a separate build step for that paper. No compiled project objects are supplied. The drivers write their own reports; they do not use `verification.json` as proof input.

`lean/verification.json` gives the source SHA-256 and the axiom dependencies of each reported declaration. For this editorial revision, the source hashes for all four developments were compared with recorded successful builds and the recorded axiom dependencies were checked. Lean was not rerun for this revision. The permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. These records concern the formal statements, not priority or the accuracy of every passage in the manuscripts.

## Finding the statements

Paths below are relative to each paper's `lean/operator-powers/` unless otherwise stated.

| Manuscript claim | Where to start |
|---|---|
| Orbit: common matrix, approximation, orbit closures of powers, invariant subspaces and closed forward-invariant sets | `OrbitTheorem.lean`: `OrbitSeq.explicit`. `OrbitStatementCheck.lean`: `OrbitStatementCheck.all_sets`. For a joint restatement with absolute convergence, all tails, strict gaps, and uniqueness see `../probes/PaperStatement.lean`: `paperStatement`. |
| Orbit: order obstruction and classification, countable chains and lower sets | `ThinNecessity.lean`: `Thin.dichotomy`; `ThinTheorem.lean`: `Thin.classification`; `ThinLinear.lean`: `Thin.countable_chain`; `ThinPrime.lean`: `Thin.lower_classification`. For transport of the full conclusion to the new labels see `paperReindex`, `paperChain`, `paperLower` in the probe. The examples and historical comparisons are outside these statements. |
| Finite: realization of every nontrivial finite lattice, strict contraction, quasinilpotence and infinite-dimensional gaps | `JoinTheorem.lean`: `JoinTheorem.explicit`, `finite_lattice`, `five`, `exact_scope` in the same namespace. Construction: `JoinAdvance.path`, `JoinRealize.assemble`. The reflexivity observation following the diamond example is a separate paper argument. |
| C*-algebras: distance and norm closure | `CStarApprox.lean`: `CStarRamp.distance_nilpotents`, `CStarRamp.quasinilpotent_closure`. Read `positivePower b n` as the product of `n+1` copies. The remarks on sharpness and continuity are separate. |
| C*-algebras: lifting and kernel perturbation | `CStarWalk.lean`: `Recut.ordinary`; `CStarSimilarity.lean`: `Recut.norm_lift`; `CStarLift.lean`: `Recut.quasinilpotent_lift`; `CStarPerturbation.lean`: `Recut.kernel_perturbation`. The finite-list norm conclusion (Corollary 12) is a paper deduction for each fixed length, not a Lean theorem or a simultaneous assertion for all lengths. |
| Shift: compact example, approximation, distance bounds, limits and the converse | `NilpotentRates.lean`, namespace `NilpotentRates`: `main_result`, `gap_bound`, `distance_bounds`, `distance_root_limit`, `liminf_bound`, `growing_orders`, `problem_one`. The general lower bound covers arbitrary annihilating exponents; the converse uses the least one. The estimates do not determine the sharp finite-order rate. |

To check the unmodified files, compare them with `SHA256SUMS` in the archive root, for example with `sha256sum -c SHA256SUMS` where available. The list excludes itself.
