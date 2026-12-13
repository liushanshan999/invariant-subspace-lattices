# Sources and priority scope

This repository contains unpublished research drafts. Public availability here does not establish priority, novelty, or correctness. The manuscripts were developed with substantial AI assistance and have not undergone external peer review.

## Primary problem and construction

- Tejasvi Singh Tomar, [*Finite attainable lattices after a counterexample to the invariant subspace problem*, version 1](https://hexagonmath.org/2612.01490v1), 13 December 2026, especially Questions 8.4–8.7.
- Anthropic, [`formal-math`, commit 6bb031d](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces), finite-dimensional nilpotent extension construction, 3 December 2026 (UTC+8). The manuscripts cite this as an input, not as our result.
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
