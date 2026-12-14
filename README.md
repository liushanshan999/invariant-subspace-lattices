# Prescribing the entire invariant-subspace lattice of a single operator

**Research drafts · 14 December 2026 (UTC+8) · Candidate proofs, not peer reviewed.** These notes were developed with substantial AI assistance in mathematical reasoning, writing, and verification. Most earlier manuscripts are in Chinese. The recent manuscripts and this guide are in English. Neither correctness of the full arguments nor priority is established.

Can a single bounded operator on complex $\ell^2$ have exactly five closed invariant subspaces: zero, the whole space, and three mutually incomparable subspaces? This is the diamond $M_3$ in [Tejasvi Singh Tomar, Question 8.4, p. 17](https://hexagonmath.org/2612.01490v1). The proposed construction targets **every finite lattice with at least two elements**, including nondistributive ones. The main challenge is to exclude any further closed invariant subspaces.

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
- [Nilpotent approximation and norm-preserving quasinilpotent lifts](operator-powers/quasinilpotent-lifts.md) proposes that the distance to nilpotents within any C*-algebra is at most the spectral radius. It then constructs a candidate quasinilpotent lift through any C*-quotient preserving the norms of the first $K$ powers for each prescribed finite $K$. The paper also treats continuous families with boundary data. These are analytic arguments, outside the Lean proof.

See the [reproduction instructions](VERIFICATION.md) and [sources and scope](references.md).

## v0.3.0 · [Real companion towers](https://github.com/liushanshan999/invariant-subspace-lattices/releases/tag/v0.3.0)

The [companion intertwiner](operator-powers/companion-intertwiner.md) addresses the two-half-space question after [BCNR, Proposition 6.4](https://arxiv.org/pdf/2612.15738v1#page=25). It proposes that **every** tower satisfying (T1)–(T4) and eventually using [Badea's explicit real companion step](https://arxiv.org/pdf/2612.11974v1#page=11) with $\kappa_j=\tau_j/2$ satisfies (T5) at all sufficiently late levels. No special ordering of the legal factors, cyclic vectors or extra restriction on the admissible weights is needed.

For each nonconstant analytic germ $f$ with $|f(0)|=1$, the proposed bound is $\|f(T)^n\|/(n+1)^r\to\infty$ for every $r>0$. Two sign selections then give one nonzero orbit missing an open strip, so $(R_2)$ fails. The proof uses specific matrices and does not settle the question for arbitrary abstract towers. The [diagonal selection proof](operator-powers/epsilon-selection.md) gives a separate route for a subclass with specially chosen weights. See the [verification notes](VERIFICATION.md) for what was checked.

## v0.2.0 · [Sequence spaces, orbits and strips](https://github.com/liushanshan999/invariant-subspace-lattices/releases/tag/v0.2.0)

The [sequence-space draft](operator-powers/atomic-join.md) proposes one quasinilpotent matrix realizing the prescribed ideal lattice on all complex $\ell^p$ spaces for $1\le p<\infty$ and on $c_0$, including an extension to analytic Jordan blocks. It uses a different construction from the three-slot experiment below.

The [orbit draft](operator-powers/orbit-join.md) uses a **different matrix** to prescribe every orbit closure and classify closed invariant sets. Section 11 allows a countable collection of infinite observation schedules fixed before construction. For the diamond, the proposed classification yields five distinct orbit closures and ten closed invariant sets, including the empty set.

The [open-strip draft](operator-powers/irrational-strip.md) concerns a question of [Badea, Calderaro, Noor and Reis, §6.a](https://arxiv.org/pdf/2612.15738v1#page=25). It proposes real companion towers for which, for each fixed irrational rotation $\lambda$ and nonzero real $w$, an orbit of $\lambda(I+wT)$ avoids a nonempty open strip. This would give examples with $(R_1)$ but without $(R_2)$. It does not decide the question for every real tower. The two constructions use endpoint positivity and exact polynomial compression, respectively.

## Proposed Hilbert space result

Write $\operatorname{Lat} S$ for the **entire** lattice of closed linear subspaces invariant under $S$, ordered by inclusion. For each finite lattice $L$ with at least two elements, the [finite lattice manuscript](operator-powers/finite-join.md) proposes an operator $S$ on complex $\ell^2$ with

$$
\|S\|<1,\qquad r(S)=0,\qquad
\operatorname{Lat} S=\{M_a:a\in L\},\qquad
M_a\subseteq M_b\ \Longleftrightarrow\ a\le b.
$$

Every strict inclusion would have infinite-dimensional quotient. In the diamond example, each pair of distinct intermediate spaces would intersect trivially and have dense, nonclosed algebraic sum. The [geometric argument](operator-powers/finite-geometry.md) examines these sums and intersections separately.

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

## How to check the argument

1. **Encode joins in the completion.** [Finite case, §§1–2](operator-powers/finite-join.md) and [countable case, §§1–2](operator-powers/countable-join.md). Sums of new columns approximate the required old vectors. Extending annihilating functionals is the separate step intended to prevent unintended inclusions.
2. **Realize the tests by one operator.** [Finite case, §§3–7](operator-powers/finite-join.md). The chain extension and endpoint averaging build on [Anthropic's Hilbert space construction](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex). The draft interpolates different targets on the finite blocks, fixes the actual polynomial representatives, and only then chooses later perturbations. A polynomial pairing against an annihilator is intended to contradict the existence of an extra invariant subspace.
3. **Handle infinitely many ideals.** [Countable case, §§4–5](operator-powers/countable-join.md). The argument selects finitely many witnesses for a fixed vector before choosing a functional. Uniform control of the projection errors over all ideals is essential.
4. **Separate the Jordan coordinates.** [Analytic case, §§2–6](operator-powers/join-analytic.md). Confluent interpolation prescribes several derivatives of one polynomial. The chain argument isolates a single nonzero pairing on an allowed superdiagonal.

## Function spaces and limits of the claims

The [weighted interval construction, §7](operator-powers/lp-join.md) and [endpoint argument](operator-powers/interpolation-join.md) study compatible actions on the same nonatomic unit interval. For $L^p(0,1)$ with $1\le p<\infty$, the proposed classification concerns norm-closed subspaces. For $L^\infty(0,1)$ it concerns **weak-star closed** subspaces only. The general function-lattice hypotheses and the topology used there are in §1 of the endpoint argument. This is a different construction from a prescribed operator on the scalar sequence space $\ell^1$.

The [supplementary derivations](notes/) are AI-assisted cross-checks, not external reviews. See [references and scope](references.md) for related work and [verification notes](VERIFICATION.md) for the checks. For the lattice and orbit manuscripts, Lean covers selected local lemmas under their stated assumptions. The finite computations test examples and failure cases. Neither verifies the full infinite-dimensional construction, the limiting estimates, or the classification of all invariant subspaces.
