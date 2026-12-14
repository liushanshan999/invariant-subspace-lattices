# Sources and priority scope

The manuscripts were developed with substantial AI assistance and have not undergone external peer review. See the [verification guide](VERIFICATION.md) for the scope of the Lean proofs. Public availability and formal verification do not establish priority.

## Orbit closures and all closed invariant sets

The [sequence-space theorem](operator-powers/OrbitTheorem.lean) prescribes the ideals of a countable nontrivial join-semilattice with bottom. See the [paper](output/pdf/orbit-realization.pdf) and [statement audit](operator-powers/orbit-statement.md). The norm topology, forward invariance, one common complex matrix and all positive powers are essential parts of the statement.

- Grivaux and Roginskaya constructed examples with linear orbit closures on Hilbert space in [On Read's Type Operators on Hilbert Spaces](https://doi.org/10.1093/imrn/rnn083). See also their [Proc. London Math. Soc. 109 (2014), 596–652](https://doi.org/10.1112/plms/pdu012), Theorems 1.1 and 1.3, for earlier examples and the distinction between invariant subspaces and invariant sets.
- Lua Viana Reis, [statement](https://github.com/lua-vr/invariant-subsets/blob/54766ebf8904ebf1fa25c4604edca0488a7c9313/lean/Statement.lean) and [proof entry](https://github.com/lua-vr/invariant-subsets/blob/54766ebf8904ebf1fa25c4604edca0488a7c9313/lean/Hyp/Main.lean). The two-element case on complex ℓ², the row constructions and the orbit criterion are prior work. The [Palomar record](https://delphi.science/r/palomar/PALOMAR-2026-12-05-000022) points to `878d080`; the source consulted here is `54766eb`. These are not two independent results.
- The construction also draws on [Anthropic's finite extensions](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex), [CoolRmal's interpolation](https://github.com/CoolRmal/transitive-operators/blob/370686330be62860af62527c9f4aa1683fb56afe/TransitiveOperators/SeqSpace/Interpolation.lean) and [Komorebi's auxiliary coordinates and grouping](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/blob/6ca2fd64d19f9ea38201be93db2a2b0adf555c44/manuscript/Komorebi_Invariant_Subspaces_Complete.tex#L902-L1318). It does not import these projects' existence theorems.
- [Tomar, Questions 8.4 and 8.7](https://aixiv.online/pdf/2612.04107#page=17) motivate the finite-lattice special case and the sequence-space setting. The new construction does not settle every Banach-space analogue or classify the particular operator of Read. The transpose, arbitrary observation schedules, real variants and weak-star arguments in the earlier notes are outside the formal theorem.

## The finite-lattice theorem

[Tomar, Question 8.4](https://aixiv.online/pdf/2612.04107#page=17) asks about the diamond and then all finite lattices. The definition on page 1 uses every closed invariant subspace of a single operator. [aiXiv 2612.04107](https://aixiv.online/abs/2612.04107), [Zenodo](https://doi.org/10.5281/zenodo.25136334) and [Hexagon 2612.01490v1](https://hexagonmath.org/2612.01490v1) are records of the same work. The [theorem proved here](operator-powers/JoinTheorem.lean) addresses that definition on complex ℓ² and spells out the one-element exception. A common invariant lattice of a family, or an embedding as a sublattice, would not suffice.

The finite chain extension and endpoint averaging draw on [Claude (Anthropic), *A counterexample to the invariant subspace problem on ℓ²*](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex). The present proof develops simultaneous interpolation for multiple colours, adds the required joins, and retains the separation tests through the limit. The Lean construction does not import the earlier project's main theorem.

[Bračič, version 2, p. 26](https://arxiv.org/pdf/2402.08279v2#page=26) describes the state of the reflexive double-triangle question at the time of that survey. This does not establish its present status. [Froelich's distributive construction](https://jot.theta.ro/jot/archive/1992-028-001/1992-028-001-008.pdf) concerns operator algebras. The full texts of [Zhao (1998)](https://api.zbmath.org/v1/document/1598739) and [Yadav (1977)](https://api.zbmath.org/v1/document/3738339) have not been checked. Earlier and concurrent results cannot be excluded. See the [literature notes](operator-powers/gap-literature.md).

## Compact perturbations and matrix size · v0.6.0

- Marcel Scherer, [*A Three-Dimensional Operator System without the Smith–Ward Property*](https://arxiv.org/pdf/2607.04274v2), Lemma 2.1, Theorem 3.2, Proposition 4.1 and Theorem 4.2. The general counterexample and the propagation argument for unique extension are prior work. The [cube-zero note](operator-powers/cubic-rigidity.md) studies a nilpotent restriction; it does not claim the general counterexample.
- B. Collins and C. Male, [*The strong asymptotic freeness of Haar and deterministic matrices*](https://arxiv.org/pdf/1105.4345#page=3), Theorem 1.5. The [gap construction](operator-powers/cubic-gap.md) uses norm convergence of each fixed scalar noncommutative polynomial to embed the reduced free group algebra in the Calkin algebra. The tests of increasing size are chosen separately.
- A. S. Kavruk, [*Nuclearity Related Properties in Operator Systems*](https://arxiv.org/pdf/1107.2133v4#page=38), Theorem 9.11. This supplies a unital positive lift up to each prescribed matrix level for a finite-dimensional operator system. It need not preserve multiplication or be positive at all levels simultaneously.
- C. L. Olsen, *A structure theorem for polynomially compact operators*, American Journal of Mathematics 93 (1971), 686–698, as recalled by [Olsen (1977), p. 210](https://msp.org/pjm/1977/68-1/pjm-v68-n1-p22-s.pdf#page=3). If a specified polynomial of an operator is compact, a compact perturbation makes that polynomial vanish. This supplies the starting homomorphism in the polynomial application of [the finite-dimensional algebra note](operator-powers/finite-algebra-lifts.md).

The proposed separation by a single sequence of affine tests, as well as the Gram matrix argument for similarities, require further independent review. The square-zero argument also uses Loring and Shulman's Theorem 2.2, listed below.

## Olsen's simultaneous question · v0.5.0

- C. L. Olsen, [*Norms of Compact Perturbations of Operators*](https://msp.org/pjm/1977/68-1/pjm-v68-n1-p22-s.pdf#page=2), *Pacific Journal of Mathematics* 68 (1977), 209–228, p. 209. Olsen asks separately whether a compact perturbation can be chosen for one prescribed polynomial and whether one perturbation works for every polynomial.
- Terry A. Loring and Tatiana Shulman, [*A Generalized Spectral Radius Formula and Olsen's Question*](https://arxiv.org/abs/1007.4655v2), introduction and Theorems 1, 6 and 10. Their finite-family conclusion applies on a dense open set depending on the prescribed family; it does not assert the conclusion for every operator.
- Yafei Zhao, Zhe Dong and Jicheng Tao, [*Maximal operator spaces need not be locally reflexive*](https://arxiv.org/pdf/2612.04769v2#page=9), construction (2.8) and Corollaries 2.7–2.8. Corollary 2.8 supplies a separable subalgebra of the Calkin algebra whose inclusion has no bounded linear lift and which fails the bounded approximation property.
- G. Godefroy and N. J. Kalton, [*Lipschitz-free Banach spaces*](https://doi.org/10.4064/sm159-1-6), *Studia Mathematica* 159 (2003), Corollary 3.2: a Lipschitz right inverse for a quotient onto a separable Banach space implies a bounded linear right inverse.
- R. R. Smith and J. D. Ward, [*A note on polynomial operator approximation*](https://doi.org/10.1090/S0002-9939-1983-0699420-X), *Proceedings of the American Mathematical Society* (1983), 491–494. Its accessible abstract reports a related finite-family versus infinite-family result for a block-diagonal operator with perturbations in a specified ideal. The original full text has not been independently checked here, so the exact comparison and priority remain unresolved.

The [Olsen manuscript](operator-powers/olsen-pairs.md) addresses only the simultaneous question. Its main construction and operator-algebra arguments are candidate handwritten proofs; the Lean file covers only the metric limit implication. No priority claim is made.

## Nilpotent approximation and lifting · v0.4.0

The [lifting paper](output/pdf/cstar-lifting.pdf) uses an ordinary approximate unit and repeated finite cutoffs. Norm attainment once a quasinilpotent lift exists is an instance of Terry A. Loring and Tatiana Shulman, [*A generalized spectral radius formula and Olsen's question*](https://arxiv.org/pdf/1007.4655v2#page=2), Theorem 1, for a nonzero quotient element. The paper and [Lean proof](operator-powers/CStarSimilarity.lean) give the special case needed here directly. This last similarity is not claimed as a new result.

- Constantin Apostol and Norberto Salinas, [*Nilpotent approximations and quasinilpotent operators*](https://msp.org/pjm/1975/61-2/pjm-v61-n2-p03-s.pdf#page=9), *Pacific Journal of Mathematics* 61 (1975), 327–337. Proposition 4.1 and Problem 1 concern the roots of approximation errors. Problems 2 and 3 concern distance to nilpotents and pseudonilpotence. The example in Remark 4.5 concerns roots of **power norms**; these are different quantities.
- L. W. Marcoux, [*Five Hilbert Space Problems in Operator Algebras*](https://doi.org/10.1007/s11785-022-01296-7), *Complex Analysis and Operator Theory* 16 (2022), 116, Problem 1.1, on approximation within a C*-algebra.
- Terry A. Loring and Tatiana Shulman, [*Noncommutative semialgebraic sets in nilpotent variables*](https://arxiv.org/pdf/1101.2269#page=4), Theorem 2.2. Exact simultaneous preservation of any finite initial list of power norms through a C*-quotient is their theorem. It gives nilpotent lifts when the corresponding power vanishes.
- [Somerset's lifting question and Loring's response](https://mathoverflow.net/questions/419802/lifting-quasi-nilpotent-elements-in-c-algebras) (2022), on choosing compatible lifts when the nilpotency order varies.

The [rates manuscript](operator-powers/nilpotent-rates.md) studies approximation by all operators killed by a prescribed power. The [lifting manuscript](operator-powers/quasinilpotent-lifts.md) uses an internal cutoff, a path of approximants and a sequence quotient to try to preserve quasinilpotence as well as a finite list of power norms. We have not established priority for either argument.

## Primary problem and construction

- Tejasvi Singh Tomar, [*Finite attainable lattices after a counterexample to the invariant subspace problem*, version 1](https://hexagonmath.org/2612.01490v1), 13 December 2026, especially Questions 8.4–8.7.
- Anthropic, [`formal-math`, commit 6bb031d](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces), finite-dimensional nilpotent extension construction, 3 December 2026 (UTC+8).
- Komorebi P., [Lean formalization for invariant-subspace counterexamples](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces), repository created 8 December 2026.
- [Transitive operators on classical Banach spaces](https://github.com/CoolRmal/transitive-operators), public Lean project created 5 December 2026. Its sequence-space work is prior context for the boundary notes here; no priority claim is made for the three-slot sequence experiment.

## Orbits and real companion towers

- Sophie Grivaux and Maria Roginskaya, [arXiv:1301.6143v2](https://arxiv.org/abs/1301.6143v2), Theorems 1.1 and 1.3, for earlier results on invariant subsets and orbit closures.
- Lua Viana Reis, [row constructions and orbit criterion](https://github.com/lua-vr/invariant-subsets/tree/54766ebf8904ebf1fa25c4604edca0488a7c9313/lean/Hyp). The orbit manuscript uses these ideas. The upstream project has not been independently compiled here.
- Catalin Badea, [*Quasinilpotent and quasidiagonal operators without invariant subspaces on real and complex Hilbert spaces*](https://arxiv.org/abs/2612.11974v1), Lemma 2.4 and Propositions 3.2–3.3, for the real companion step.
- Catalin Badea, Francisco Calderaro, Waleed Noor and Lua Viana Reis, [*Invariant convex sets for operators without non-trivial invariant subspaces*](https://arxiv.org/abs/2612.15738v1), Definition 5.1, Theorem C and the question following Proposition 6.4.
- Keith Ball, [*The plank problem for symmetric bodies*](https://arxiv.org/abs/math/9201218v1), Lemma 3 (Bang), for the finite sign-selection argument.

The [v0.3.0 argument](operator-powers/companion-intertwiner.md) uses the explicit step from Badea, §3, and the tower schedule from BCNR, §5. Its proposed contributions are the slot map, its two-step estimate, the deduction of eventual (T5) for these steps and the resulting power growth and strip obstruction. The underlying tower construction and the positive half-space result under (T6) are from the cited papers.

## Related function-space result

- Mathur and Gupta, [arXiv:2612.12033](https://arxiv.org/abs/2612.12033), submitted 7 December 2026. Their abstract concerns nonatomic complex $L^p$ spaces for $1<p<\infty$; this differs from scalar sequence spaces and from the proposed classification of lattice ideals.

## Historical background

- Janko Bračič, [*Reflexive subspace lattices in Banach spaces*, arXiv:2402.08279](https://arxiv.org/abs/2402.08279), survey, version 2, especially p. 26.
- M. S. Lambrou and W. E. Longstaff, [“Finite rank operators leaving double triangles invariant”](https://doi.org/10.1112/jlms/s2-45.1.153), *Journal of the London Mathematical Society* 45 (1992), 153–168.

See also the [Chinese source notes](operator-powers/gap-literature.md). These references are starting points, not a comprehensive literature review. Search coverage and priority remain unresolved.
