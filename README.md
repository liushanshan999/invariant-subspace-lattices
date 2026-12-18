# Invariant-subspace and nilpotent-approximation preprints

## Orbit closures and closed invariant sets for one matrix on sequence spaces

**Hantao Liu, Qing Guo and Ke Deng · 18 December 2026 · R6**

[PDF, 30 pages](papers/R6/orbit/paper/orbit-classification.pdf) · [LaTeX](papers/R6/orbit/paper) · [Source archive with Lean proofs and verification scripts](papers/R6/orbit/orbit-upload.zip) · [Reproduction guide](papers/R5/README.md)

Hantao Liu and Qing Guo contributed equally and share first authorship. Ke Deng assisted with drafting and reviewing the manuscript. This revision adds Ke Deng to the byline and describes the research process and AI assistance in the Introduction. The mathematical results, proofs and Lean supplement are unchanged from R5.

## Four-paper archive · R5 · 17 December 2026

**Hantao Liu and Qing Guo**

**C*-algebras:** [arXiv:2612.28857](https://arxiv.org/abs/2612.28857) (math.OA) · [v1 PDF](https://arxiv.org/pdf/2612.28857v1) · [BibTeX](papers/2612.28857.bib)

[Download the four author-approved papers with LaTeX and Lean supplements](papers/Hantao-Liu-Qing-Guo-Four-Papers-Author-R5.zip) · [SHA-256](papers/Hantao-Liu-Qing-Guo-Four-Papers-Author-R5.zip.sha256) · [Reproduction guide](papers/R5/README.md)

Both authors contributed equally and share first authorship on all four manuscripts.

| Preprint | Pages | PDF | LaTeX and Lean sources |
|---|---:|---|---|
| Orbit closures and closed invariant sets for one matrix on sequence spaces | 30 | [PDF](papers/R5/orbit/paper/orbit-classification.pdf) | [sources](papers/R5/orbit) |
| Finite lattices of invariant subspaces of a single quasinilpotent operator | 12 | [PDF](papers/R5/finite/paper/finite.pdf) | [sources](papers/R5/finite) |
| Nilpotent approximation and quasinilpotent lifting in C*-algebras | 9 | [PDF](papers/R5/cstar/paper/cstar-merged.pdf) | [sources](papers/R5/cstar) · [arXiv upload ZIP](papers/R5/arXiv-cstar-upload.zip) · [arXiv:2612.28857](https://arxiv.org/abs/2612.28857) |
| Nilpotent approximation of a compact weighted shift | 3 | [PDF](papers/R5/shift/paper/shift.pdf) | [sources](papers/R5/shift) |

R5 adds the second author’s email and labels both addresses. The [C*-algebra source archive](papers/R5/arXiv-cstar-upload.zip) matches all 41 author-supplied files in [arXiv v1](https://arxiv.org/src/2612.28857v1) byte for byte. The arXiv archive also includes its generated 00README.json. The identifier applies only to the C*-algebra paper. [Previous version: R4](papers/R4).

The Lean sources are unchanged; verification records are from the original builds.

These are AI-assisted preprints. Formal verification applies to the recorded Lean statements; it does not establish publication priority or external peer review. See the [previous R3 version](https://github.com/liushanshan999/invariant-subspace-lattices/tree/00f4fceee76e05bce6d76c043e1057c9dbe4d5f8/papers/R3).

---

## Earlier repository notes

# Invariant subspaces and nilpotent approximation

**Hantao Liu · Four preprints · 17 December 2026 · R3**

[Download all four papers with LaTeX, Lean proofs and verification scripts](papers/Hantao-Liu-Four-Papers-Author-R3.zip) · [SHA-256](papers/Hantao-Liu-Four-Papers-Author-R3.zip.sha256) · [Reproduction guide and theorem index](papers/R3/README.md)

| Preprint | Pages | Sources | Formal supplement |
|---|---:|---|---|
| [Orbit closures and closed invariant sets for one matrix on sequence spaces](papers/R3/orbit/paper/orbit-classification.pdf) | 30 | [LaTeX](papers/R3/orbit/paper) | [Lean](papers/R3/orbit/lean) |
| [Finite lattices of invariant subspaces of a single quasinilpotent operator](papers/R3/finite/paper/finite.pdf) | 12 | [LaTeX](papers/R3/finite/paper) | [Lean](papers/R3/finite/lean) |
| [Nilpotent approximation and quasinilpotent lifting in C*-algebras](papers/R3/cstar/paper/cstar-merged.pdf) | 9 | [LaTeX](papers/R3/cstar/paper) | [Lean](papers/R3/cstar/lean) |
| [Nilpotent approximation of a compact weighted shift](papers/R3/shift/paper/shift.pdf) | 3 | [LaTeX](papers/R3/shift/paper) | [Lean](papers/R3/shift/lean) |

The first two papers realize prescribed lattices with different dynamics. In the orbit construction, a subsequence of powers converges strongly to the identity. In the finite-lattice construction, the powers converge to zero in norm. The third paper brings the approximation and lifting arguments together. The fourth studies how the order of nilpotence constrains approximation of a compact shift.

The [R3 directory](papers/R3) contains the current manuscripts and their matching supplements. The orbit paper now includes the order-theoretic converses in Section 8. The C*-algebra paper supersedes the two separate drafts. For the earlier versions, see the [archived snapshot](https://github.com/liushanshan999/invariant-subspace-lattices/tree/3e18114d8d5091d58bd8a8c5a93e1d38b5d295ae).

These are AI-assisted preprints. Each paper includes a disclosure and describes the scope of its formalization. For R3 the Lean sources were matched by SHA-256 to earlier successful builds; Lean was not rerun for this editorial revision. The records concern the formal statements and do not establish priority or external peer review.

## Earlier manuscripts and research notes

The material below describes previous versions. Use the table above for the current papers and reproduction instructions.

<details>
<summary>Previous repository overview</summary>

# Orbit closures and closed invariant sets for one matrix on sequence spaces

**15 December 2026 · Complex sequence spaces · Lean 4.22.0**

[Paper (23 pages)](output/pdf/orbit-realization.pdf) · [TeX](operator-powers/orbit-realization.tex) · [Expanded theorem](operator-powers/OrbitTheorem.lean) · [Direct set-classification check](operator-powers/OrbitStatementCheck.lean) · [中文命题核对](operator-powers/orbit-statement.md) · [Build record](operator-powers/orbit-theorem-lean.json) · [Reproduce](VERIFICATION.md#orbit-closures-and-closed-invariant-sets)

For every countable nontrivial join-semilattice $P$ with a least element and every $\varepsilon>0$, **one complex matrix** has absolute row and column sums bounded by the same $K<1+\varepsilon$. It acts on every complex $\ell^p$, $1\le p<\infty$, and on $c_0$. On each space, for every positive integer $q$:

- The orbit closures of $T^q$ are exactly its closed invariant linear subspaces. They are indexed, in order, by the ideals of $P$. Removing any finite prefix leaves an orbit's closure unchanged.
- In each subspace the vectors generating it form a dense $G_\delta$ common to every positive power.
- All norm-closed forward-invariant sets are unions of these spaces over **closed lower families of ideals**. This correspondence is bijective and includes the empty set.

For the five-element diamond this gives five orbit closures and ten closed invariant sets. The union of two different middle subspaces is one of the nonlinear examples. This matrix is distinct from the quasinilpotent strict contraction in the finite-lattice theorem below.

The [finite extension](operator-powers/orbit-finite.tex) and [infinite construction](operator-powers/orbit-infinite.tex) give the proof. The final theorem takes no auxiliary tower or pre-existing operator as input. Its historical sources and the scope of related drafts are listed in [references](references.md). The manuscript is AI-assisted, has not undergone external peer review and makes no priority claim.

## Prescribing the entire invariant-subspace lattice of a single operator

**14 December 2026 · Finite lattices · Lean 4.22.0**

[Paper (PDF)](output/pdf/finite-lattice-realization.pdf) · [TeX](operator-powers/finite-lattice-realization.tex) · [中文证明](operator-powers/finite-join.md) · [Lean theorem](operator-powers/JoinTheorem.lean) · [Reproduce the proof](VERIFICATION.md) · [假设审计](operator-powers/join-limit-audit.md)

Can a single bounded operator on complex $\ell^2$ have exactly five closed invariant subspaces: zero, the whole space, and three mutually incomparable subspaces? **Yes.** The diamond $M_3$ in [Tejasvi Singh Tomar, Question 8.4, p. 17](https://aixiv.online/pdf/2612.04107#page=17) is a special case of the following theorem.

For every finite lattice $L$ with at least two elements there is a **single** operator $T$ on complex $\ell^2$ such that

$$
\|T\|<1,\qquad r(T)=0,\qquad L\cong\operatorname{Lat}(T).
$$

Here $\operatorname{Lat}(T)$ includes **all** closed invariant linear subspaces, ordered by inclusion. Every strict inclusion has infinite-dimensional quotient. The one-element lattice is impossible because zero and the whole space are distinct. The proof constructs the infinite sequence of extensions, realizes its limit on the fixed Hilbert space, then excludes every extra subspace.

In [JoinTheorem.lean](operator-powers/JoinTheorem.lean), `explicit` spells out the operator, order isomorphism and quotients, `five` lists the five spaces and `exact_scope` proves the equivalence. The [full build record](operator-powers/join-cycle-lean.json) covers 50 project modules and 285 theorem declarations, including a separate example. The construction adapts [Anthropic's finite extension method](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex); no transitivity theorem is assumed.

In a separate [paper on distance to nilpotents](output/pdf/cstar-approximation.pdf), we prove that in **every complex C\*-algebra**, including nonunital ones, the distance from an element to the nilpotents is at most its spectral radius. In particular every quasinilpotent is a norm limit of nilpotents in the same algebra. See the [TeX](operator-powers/cstar-approximation.tex), [Lean statements](operator-powers/CStarApprox.lean) and [six-module verification record](operator-powers/cstar-approx-lean.json). This deals with Apostol and Salinas, Problem 2, and Marcoux, Problem 1.1.

**Norm-preserving quasinilpotent lifts.** For every surjective complex C\*-homomorphism $\pi:A\to B$ and $b\in B$ with $r(b)=0$, there exists $a\in A$ with $\pi a=b$, $r(a)=0$ and $\|a\|=\|b\|$. No unit or separability is required. The [lifting paper](output/pdf/cstar-lifting.pdf) proves a uniform estimate for moving a lift subject to strict norm constraints, then uses repeated finite cutoffs. See the [TeX](operator-powers/cstar-lifting.tex), [final Lean statement](operator-powers/CStarLift.lean), [combined build record](operator-powers/cstar-lifts-lean.json) and [verification guide](VERIFICATION.md#norm-preserving-quasinilpotent-lifts).

**Ideal perturbations.** The [kernel corollary](operator-powers/CStarPerturbation.lean) addresses the zero-radius case of the [1978 question of Murphy, Smyth and West](https://www.mathnet.ru/eng/znsl2996). Given $x$ with $r(\pi x)=0$, a single correction $y\in\ker\pi$ attains the quotient spectral radius and norm. One can then approximate $x+y$ by nilpotents whose images approximate $\pi x$. The correction is independent of the tolerance.

The [reciprocal-weight shift paper](output/pdf/nilpotent-shift.pdf) and its [Lean proof](operator-powers/NilpotentRates.lean) give a counterexample to Apostol and Salinas, Problem 1. The other drafts below have separate verification scopes. The earlier orbit notes have been superseded for the norm-closed forward-invariant classification by the theorem at the top of this page; their observation-schedule and weak-star extensions remain outside that theorem.

The manuscripts and proofs were developed with substantial AI assistance. Formal checking covers the Lean statements. The papers have not been externally peer reviewed and priority is unresolved. See [sources and scope](references.md).

## v0.6.0 · Compact perturbations and the size of matrix coefficients

Can one compact perturbation work for matrix polynomials of every size? Three related drafts propose a sharp distinction.

- [Finite-dimensional algebra lifts](operator-powers/finite-algebra-lifts.md): for any polynomially compact operator, one perturbation works for all degrees up to any **fixed matrix size**. The perturbation may depend on the size bound. The proof uses a Hilbert space quotient to retain multiplication.
- [A cube-zero generator](operator-powers/cubic-rigidity.md): a single perturbation works at **all sizes** if the image in the Calkin algebra squares to zero. A proposed obstruction already occurs for $T^3=0$ and matrix polynomials of degree one.
- [A uniform affine gap](operator-powers/cubic-gap.md): for a direct sum of cube-zero matrices, one sequence of matrix pencils chosen **before** the perturbation has essential norm one and a limiting lower bound strictly greater than one after every compact perturbation.

[Scherer's general counterexample](https://arxiv.org/pdf/2607.04274v2) precedes this work. See the [release notes](notes/v0.6.0.md), [sources](references.md) and [verification guide](VERIFICATION.md). The Lean checks concern estimates and a limiting implication; the operator arguments are handwritten.

## v0.5.0 · [Olsen's simultaneous compact-perturbation question](https://github.com/liushanshan999/invariant-subspace-lattices/tree/v0.5.0)

Can one compact perturbation make **every** polynomial attain its essential norm? [A two-term obstruction](operator-powers/olsen-pairs.md) proposes a quasinilpotent operator for which every compact perturbation gives unbounded norm ratios even on a specified family of binomials of arbitrarily high degrees. In contrast, the original operator attains all essential norms for polynomials with nonnegative coefficients. For each fixed degree bound and matrix size, the draft gives a common similarity by a positive invertible operator differing from the identity by a compact.

The question allowing a different perturbation for each polynomial is separate. The [Lean proof](operator-powers/OlsenPairs.lean) covers a metric implication, not the operator construction. See the [release notes](notes/v0.5.0.md), [verification guide](VERIFICATION.md) and [historical scope](references.md), including the related 1983 paper by Smith and Ward.

## v0.4.0 · Nilpotent approximation and lifting

Two independent manuscripts concern questions about quasinilpotents. They do not assume the proposed invariant-subspace constructions.

- [How fast must nilpotent approximants converge?](operator-powers/nilpotent-rates.md) The shift with weights $1,1/2,1/3,\ldots$ has spectral radius zero, yet for every positive integer $m$ and every $N$ with $N^m=0$ the error satisfies $\|W-N\|^{1/m}\ge 1/24$. This gives a negative answer to [Apostol and Salinas, Problem 1](https://msp.org/pjm/1975/61-2/pjm-v61-n2-p03-s.pdf#page=9). The [Lean proof](operator-powers/NilpotentRates.lean) covers this example, including arbitrary sequences of positive orders. The manuscript also proposes a logarithmic criterion for distance bounds to force spectral radius zero, a binary tree model for power norms, and sharp exponential coefficients for spectral-radius bounds.
- [Nilpotent approximation and norm-preserving quasinilpotent lifts](operator-powers/quasinilpotent-lifts.md) is the earlier joint draft. The two papers above give independent formal proofs of the distance bound and norm-preserving lifting. The draft's relative endpoint argument, simultaneous higher-power equalities and boundary-data extension are outside those formal claims.

See the [reproduction instructions](VERIFICATION.md) and [sources and scope](references.md).

## v0.3.0 · [Real companion towers](https://github.com/liushanshan999/invariant-subspace-lattices/releases/tag/v0.3.0)

The [companion intertwiner](operator-powers/companion-intertwiner.md) addresses the two-half-space question after [BCNR, Proposition 6.4](https://arxiv.org/pdf/2612.15738v1#page=25). It proposes that **every** tower satisfying (T1)–(T4) and eventually using [Badea's explicit real companion step](https://arxiv.org/pdf/2612.11974v1#page=11) with $\kappa_j=\tau_j/2$ satisfies (T5) at all sufficiently late levels. No special ordering of the legal factors, cyclic vectors or extra restriction on the admissible weights is needed.

For each nonconstant analytic germ $f$ with $|f(0)|=1$, the proposed bound is $\|f(T)^n\|/(n+1)^r\to\infty$ for every $r>0$. Two sign selections then give one nonzero orbit missing an open strip, so $(R_2)$ fails. The proof uses specific matrices and does not settle the question for arbitrary abstract towers. The [diagonal selection proof](operator-powers/epsilon-selection.md) gives a separate route for a subclass with specially chosen weights. See the [verification notes](VERIFICATION.md) for what was checked.

## v0.2.0 · [Sequence spaces, orbits and strips](https://github.com/liushanshan999/invariant-subspace-lattices/releases/tag/v0.2.0)

The [sequence-space draft](operator-powers/atomic-join.md) proposes one quasinilpotent matrix realizing the prescribed ideal lattice on all complex $\ell^p$ spaces for $1\le p<\infty$ and on $c_0$, including an extension to analytic Jordan blocks. It uses a different construction from the three-slot experiment below.

The [historical orbit draft](operator-powers/orbit-join.md) records earlier arguments for a **different matrix**. Its norm-topology classification is superseded by the main theorem above. Section 11's preassigned observation schedules and its weak-star extensions remain outside the verified scope.

The [open-strip draft](operator-powers/irrational-strip.md) concerns a question of [Badea, Calderaro, Noor and Reis, §6.a](https://arxiv.org/pdf/2612.15738v1#page=25). It proposes real companion towers for which, for each fixed irrational rotation $\lambda$ and nonzero real $w$, an orbit of $\lambda(I+wT)$ avoids a nonempty open strip. This would give examples with $(R_1)$ but without $(R_2)$. It does not decide the question for every real tower. The two constructions use endpoint positivity and exact polynomial compression, respectively.

## Related geometry and a proposed countable extension

For the diamond, `five` gives zero intersection and dense sum for each pair of distinct middle spaces. The [geometric argument](operator-powers/finite-geometry.md) discusses nonclosed sums separately.

The [countable extension](operator-powers/countable-join.md) replaces $L$ by $\operatorname{Id} P$, where $P$ is an at most countable join-semilattice with zero and at least two elements. Ideals contain zero, are downward closed and closed under finite joins, and may equal $P$. The ideal lattice can be uncountable. This formulation includes algebraic lattices with at most countably many compact elements, except the one-element lattice. The proposed map from ideals to orthogonal projections is a homeomorphism from the topology of pointwise membership onto its image in the strong operator topology.

## Analytic functions and Jordan blocks

With a modified choice of parameters, the [analytic manuscript](operator-powers/join-analytic.md) proposes **one operator for each $P$**, chosen before the function and the block size. For every nonconstant complex analytic germ $f$ at zero and every positive integer $m$, the target is

$$
\operatorname{Lat} J_m(f(S)) =
\left\{M_{I_1}\oplus\cdots\oplus M_{I_m}:
I_1\supseteq\cdots\supseteq I_m,\quad I_j\in\operatorname{Id}P\right\}.
$$

Here $J_m(B)$ has $B$ on the diagonal, the identity on the first superdiagonal, and zero elsewhere. The direct sums use these fixed coordinates. For $m=1$ this says, in particular, that all positive powers have exactly the same invariant subspaces. For $m>1$ the argument must also rule out subspaces that mix the coordinates. The formula concerns $J_m(f(S))$, which need not equal $f(J_m(S))$.

## A separate candidate about powers

The [single-colour powers manuscript](operator-powers/vanishing-powers.md) proposes a transitive, quasi-nilpotent contraction on complex $\ell^2$ whose normalized powers and adjoints converge strongly to zero, while selected two-term polynomials recover nonzero strong-star limits. It also proposes the expected invariant-subspace classification for finite Jordan blocks. This is a separate candidate concerning Question 8.6, not a consequence of the lattice construction. Its full transitivity, limiting argument, and priority have not been independently established.

The [family version](operator-powers/reflexive-finite.md) uses several operators instead of a single one. The [three-slot sequence experiment](operator-powers/sequence-branches.md) only obtains cyclicity for nonzero finitely supported vectors and leaves arbitrary tails unresolved.

## Reading the related arguments

1. **Encode joins in the completion.** [Finite case](operator-powers/finite-join.md). Differences of new columns approximate old vectors. A bounded retraction for each cut prevents unintended inclusions.
2. **Realize the tests by one operator.** [Construction and audit](operator-powers/join-limit-audit.md). Interpolate the desired endpoint operators and fix the polynomial coefficients before choosing later perturbations. The limit preserves a positive pairing against an annihilator, ruling out extra invariant subspaces.
3. **Handle infinitely many ideals.** [Countable case, §§4–5](operator-powers/countable-join.md). The argument selects finitely many witnesses for a fixed vector before choosing a functional. Uniform control of the projection errors over all ideals is essential.
4. **Separate the Jordan coordinates.** [Analytic case, §§2–6](operator-powers/join-analytic.md). Confluent interpolation prescribes several derivatives of one polynomial. The chain argument isolates a single nonzero pairing on an allowed superdiagonal.

## Function spaces and limits of the claims

The [weighted interval construction, §7](operator-powers/lp-join.md) and [endpoint argument](operator-powers/interpolation-join.md) study compatible actions on the same nonatomic unit interval. For $L^p(0,1)$ with $1\le p<\infty$, the proposed classification concerns norm-closed subspaces. For $L^\infty(0,1)$ it concerns **weak-star closed** subspaces only. The general function-lattice hypotheses and the topology used there are in §1 of the endpoint argument. This is a different construction from a prescribed operator on the scalar sequence space $\ell^1$.

The [supplementary derivations](notes/) are AI-assisted cross-checks, not external reviews. See [references and scope](references.md) for related work and [verification notes](VERIFICATION.md) for the checks. The separate finite-lattice theorem does not imply the countable, analytic or function-space extensions. The orbit classification has its own theorem and verification section above.

</details>
