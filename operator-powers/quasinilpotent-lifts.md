# Nilpotent approximation and norm-preserving quasinilpotent lifts in C*-algebras

14 December 2026 (UTC+8) · AI-assisted research draft. Candidate proofs; not peer reviewed. No assertion of priority.

**Abstract.** For a possibly nonunital C*-algebra $A$, we propose that the distance from $a\in A$ to the nilpotents of $A$ is at most its spectral radius. A shifted Cauchy kernel applied to a similarity of $a$ gives a nilpotent approximant *in the algebra*. For $r(a)=0$ the approximants form a continuous path with locally bounded nilpotency order. Combining this path with a relative endpoint construction and the finite-power lifting theorem of Loring and Shulman gives a proposed norm-preserving quasinilpotent lift through any C*-quotient. Any prescribed finite initial list of power norms can be preserved exactly. The construction controls every power by a uniform envelope whose root tends to zero; norm convergence of nilpotents alone would not suffice.

**Questions.** See [Apostol and Salinas (1975), Problems 2 and 3, pp. 334–336](https://msp.org/pjm/1975/61-2/pjm-v61-n2-p03-s.pdf#page=9), [Marcoux (2022), Problem 1.1](https://dspacemainprd01.lib.uwaterloo.ca/server/api/core/bitstreams/84f1d63c-e454-4c0e-9aa4-d849761fdcd6/content#page=5) and [Somerset's 2022 question and Loring's comment on incompatible nilpotency orders](https://mathoverflow.net/questions/419802/lifting-quasi-nilpotent-elements-in-c-algebras). Fixed-order lifting is an input, not a claim of this note. The [separate rate paper](nilpotent-rates.md) concerns Problem 1 of Apostol and Salinas.

## 1. An internal cutoff

Write $r(a)$ for spectral radius and use the minimal unitization when necessary. Let $h>0$ be invertible in the unitization, $X=\log h$, $S=hah^{-1}$, and $\delta>0$. Define in $A$
```math
 E_\delta=e^\delta\int_{\mathbb R} e^{-it\delta}e^{-itX} S e^{itX}
                 \,\frac{dt}{\pi(1+t^2)},\qquad N_\delta=a-E_\delta.
\tag{1}
```
The integral converges in norm: the factors acting on $S$ are unitary up to a scalar of modulus one, the integrand is norm continuous, and the measure has mass one. In particular
```math
 \|a-N_\delta\|\le e^\delta\|hah^{-1}\|.
\tag{2}
```

**Cutoff lemma.** For every positive integer $m$ with $m\delta\ge\operatorname{diam}\sigma(X)$, one has $N_\delta^m=0$.

Represent the unitization faithfully on a Hilbert space. First suppose $X=\sum x_iP_i$ has finite spectrum. For the $(i,j)$ corner write $s=x_j-x_i$. The Cauchy characteristic function $\int e^{itu}\,dt/[\pi(1+t^2)]=e^{-|u|}$ gives
```math
 P_i E_\delta P_j=e^{\delta-|s-\delta|-s}P_i a P_j .
```
In particular this coefficient is **one** for all $s\le\delta$. A nonzero corner of $N_\delta$ requires $x_j-x_i>\delta$. A nonzero summand in a product of $m$ corners therefore requires a total drop strictly larger than $m\delta$, which is impossible.

For general $X$, approximate it in norm by self-adjoint finite-spectrum step functions of $X$ in the representation, using values between the extreme spectral values of $X$. Use $h_l=e^{X_l}$ and $S_l=h_l a h_l^{-1}$ in the same formula. The integrands converge in norm for each fixed $t$, with a common integrable bound since $\sup_l\|S_l\|<\infty$. The same $m$ works throughout, so the norm limit is annihilated by the $m$-th power. The step functions need not belong to the original algebra: (1) itself does. $\square$

**Theorem A.** In every C*-algebra,
```math
 \operatorname{dist}(a,\operatorname{Nil}(A))\le r(a).
\tag{3}
```
For $s>r(a)$ put
```math
 h_s=\left(\sum_{k\ge0}s^{-2k}(a^k)^*a^k\right)^{1/2}.
\tag{4}
```
The series converges locally uniformly by the spectral-radius formula. It gives $h_s\ge1$ and $a^* h_s^2 a=s^2(h_s^2-1)$, hence $\|h_s a h_s^{-1}\|\le s$. Apply the cutoff lemma and (2), then send $\delta\downarrow0$ and $s\downarrow r(a)$. The constant one cannot be reduced even for the scalars. $\square$

**Continuous approximation.** If $r(b)=0$, use (1) and (4) with $a=b,\delta=1$ and parameter $s>0$. The resulting $N(s)$ is norm continuous for $s>0$ by dominated convergence and continuous functional calculus. On each compact subinterval of $(0,\infty)$, the cutoff lemma gives one common nilpotency order because $\|\log h_s\|$ is bounded there. Also $\|N(s)-b\|\le es$. Write $M=\|b\|>0$ and put
```math
 p(s)=\frac{M}{\max(M,\|N(s)\|)}N(s),\quad p(0)=b .
\tag{5}
```
Then $\|p(s)\|\le M$, $\|p(s)-b\|\le2es$, and $p$ retains both continuity and the common-order property away from zero.

**The Hilbert-space triangular variant.** Suppose $A=B(H)$ and $r(a)=0$. Use $h_s$ from (4), and its spectral projections $P_i$ on $[2^i,2^{i+1})$, $i\ge0$. There are finitely many nonzero projections and they sum to $I$. For $i\ge j$,
```math
 \|P_i a P_j\|\le 2^{1+j-i}s .
```
For fixed $i-j=k$, both the source and the target spaces of the summands are pairwise orthogonal, so the norm of that block diagonal is at most $2^{1-k}s$. Summing the diagonals gives $\|\sum_{i\ge j}P_i aP_j\|\le4s$. This is the pseudonilpotence condition of Apostol and Salinas, with projections numbered in increasing order. It does not require estimating the norm of triangular truncation on arbitrary matrices.

## 2. Following a path through a quotient

We use the stronger fixed-order lifting result of [Loring and Shulman, Theorem 2.2](https://arxiv.org/pdf/1101.2269): through any C*-quotient, one can lift an element while preserving the norms of its first finitely many powers exactly. If the quotient element is nilpotent of order at most $d$, the lift can be chosen nilpotent of order at most $d$, with the same norms for powers below $d$. This theorem is an input, not a claim of this note.

**Endpoint lemma.** Let $\pi:A\to B$ be a surjective *-homomorphism, and $p:[0,1]\to B$ a continuous path with $p(t)^d=0,\ \|p(t)\|\le M$. Suppose $a^d=0,\ \|a\|\le M,\ \pi a=p(0)$. For any $\eta>0$, there exists $a'$ with
```math
\begin{gathered}
 \pi a'=p(1),\quad (a')^d=0,\quad\|a'\|\le M,\\
 \|a'-a\|\le\sup_t\|p(t)-p(0)\|+\eta,\\
 \|(a')^k\|\le\max\{\|a^k\|,\sup_t\|p(t)^k\|\}\quad(k\ge1).
\end{gathered}
\tag{6}
```

**Proof.** For a compact Hausdorff space $X$, the induced map $C(X,A)\to C(X,B)$ is onto: its image contains the finite sums of scalar continuous functions times constant elements of $B$, which are dense by partitions of unity, and the image of a C*-homomorphism is closed. Take a continuous lift of $p$ and let $A_0\subseteq A$ be the separable subalgebra generated by its range and $a$. Put $B_0=\pi(A_0)$ and $I=A_0\cap\ker\pi$. Choose a quasicentral positive contractive approximate unit $e_l$ for $I$ in $A_0$; separability allows a sequence by diagonal selection. Let $E=\ell^\infty(A_0)$ and $J=c_0(I)$, the ideal of norm-null sequences with every coordinate in $I$.

In the unitization of $E/J$, set $u=1-[(e_l)]$. Quasicentrality makes $u$ commute with the constant copy of $A_0$, and the approximate-unit property gives $ui=0$ for every constant $i\in I$. The commuting representations give a *-homomorphism $f\otimes x\mapsto f(u)x$ on the maximal tensor product. Since $C([0,1])$ is nuclear, this is a map on $C([0,1],A_0)$. Its values lie in $E/J$ because of the factor $x$. For $f(0)=0$ we have $f(u)i=0$ by polynomial approximation, so the map annihilates $C_0((0,1],I)$.

The map $P\mapsto(P(0),\pi P)$ identifies $C([0,1],A_0)/C_0((0,1],I)$ with the pullback $\{(x,q):x\in A_0,\ q\in C([0,1],B_0),\ \pi x=q(0)\}$. Surjectivity follows by taking a continuous lift of $q$ and correcting its initial value by a constant element of $I$. The induced *-homomorphism is contractive for the pullback norm
```math
 \|(x,q)\|=\max\{\|x\|,\sup_t\|q(t)\|\}.
\tag{7}
```
Choose $P$ with $P(0)=a$ and $\pi P=p$, and let $z\in E/J$ be its image. Then $z^d=0$, $\|z\|\le M$,
```math
 \|z-\underline a\|\le\sup_t\|p(t)-p(0)\|,
 \qquad \|z^k\|\le\max\{\|a^k\|,\sup_t\|p(t)^k\|\}
 \quad(k\ge1),
```
where $\underline a$ is the constant sequence. The coordinatewise map $E/J\to\ell^\infty(B_0)$ sends $z$ to the constant sequence $p(1)$, since $\pi(e_l)=0$.

Lift $z$ through $E\to E/J$ by Loring–Shulman with order $d$. The lift $x'=(x'_l)$ satisfies $\|(x')^k\|=\|z^k\|$ for $1\le k\le d$, so $(x')^d=0$. Thus every coordinate satisfies $\pi x'_l=p(1)$, $\|x'_l\|\le M$, and the power bounds for all $k$. Every sequence in $J$ tends to zero in norm. Hence $\limsup_l\|x'_l-a\|\le\|z-\underline a\|$, by taking the infimum over representatives of the difference. Choose $a'=x'_l$ for one sufficiently large $l$ to obtain the distance estimate with $\eta$. $\square$

## 3. The lift

**Theorem B.** If $\pi:A\to B$ is a C*-quotient and $b\in B$ has $r(b)=0$, there is $a\in A$ with
```math
 \pi a=b,\qquad r(a)=0,\qquad\|a\|=\|b\|.
```

**Proof.** The case $b=0$ is immediate. Apply (5) to obtain $p:[0,1]\to B$ with $p(0)=b$, each $p(s)$ nilpotent for $s>0$, and $\|p(s)\|\le M=\|b\|$. For $k\ge1$, set $c_k=\sup_{0\le s\le1}\|p(s)^k\|$. Then
```math
 c_k^{1/k}\longrightarrow0.
\tag{8}
```
Indeed, at each $s$, quasinilpotence gives an exponent $l_s$ with $\|p(s)^{l_s}\|<(\rho/2)^{l_s}$, for any fixed $\rho>0$. Continuity and compactness give finitely many such neighborhoods; taking a common multiple $L$ yields $\|p(t)^L\|\le(\rho/2)^L$ uniformly in $t$. Submultiplicativity handles the remaining fewer than $L$ factors and gives (8).

Lift $p(1/2)$ using Loring–Shulman, obtaining a nilpotent $a_1$ with $\pi a_1=p(1/2)$, $\|a_1\|\le M$, and $\|a_1^k\|\le c_k$ for every $k$. Inductively let $s_j=2^{-j}$. The path segment $p([s_{j+1},s_j])$ has a common nilpotency order, by compactness and the locally bounded-order property after (4). Choose a common order $d_j$ for that segment and $a_j$, then apply the endpoint lemma with $\eta_j=2^{-j}$. It gives a nilpotent lift $a_{j+1}$ of $p(s_{j+1})$, of norm at most $M$, such that
```math
 \|a_{j+1}-a_j\|\le4e\,2^{-j}+2^{-j},
 \qquad \|a_{j+1}^k\|\le\max\{\|a_j^k\|,c_k\}=c_k
 \quad(k\ge1).
```
Thus $a_j$ converges in norm to $a$ with $\pi a=b$, $\|a\|\le M$, and $\|a^k\|\le c_k$ for every $k$. Contractivity of the quotient gives $\|a\|\ge\|b\|=M$, hence equality. By (8), $r(a)=0$. $\square$

**Preserving finitely many powers.** For each prescribed integer $K\ge1$, the lift in Theorem B can be chosen with
```math
 \|a^k\|=\|b^k\|\qquad (1\le k\le K).
```
If $b^d=0$, apply Loring–Shulman directly with order $d$. Otherwise, replace the scalar in (5) by
```math
 \alpha(s)=\min_{1\le k\le K}
 \left(\frac{\|b^k\|}{\max\{\|b^k\|,\|N(s)^k\|\}}\right)^{1/k}.
```
All numerators are positive. The scalar is continuous for $s>0$, and $0\le1-\alpha(s)=O_{b,K}(s)$ at zero: telescope each difference of powers, use $\|N(s)-b\|\le es$, and take the maximum over finitely many indices. Thus $p(s)=\alpha(s)N(s)$, $p(0)=b$, is continuous, retains the common orders on compact intervals away from zero, and has $\|p(s)-b\|=O_{b,K}(s)$. The dyadic increments in the proof remain summable. Now $c_k=\|b^k\|$ for $1\le k\le K$, and contractivity of the quotient gives the opposite inequalities for the lift.

**Relative extension of families.** Let $X$ be compact Hausdorff and $Y\subseteq X$ closed. Let $f\in C(X,B)$ and $c\in C(Y,A)$ be pointwise quasinilpotent with $\pi c=f|_Y$. For each fixed $K\ge1$ there exists a pointwise quasinilpotent $g\in C(X,A)$ with
```math
 g|_Y=c,\quad \pi g=f,\quad
 \|g^k\|_\infty=\max\{\|c^k\|_\infty,\|f^k\|_\infty\}
 \qquad(1\le k\le K).
```
These are supremum norms, not pointwise norm equalities. Indeed, the map
```math
 C(X,A)\longrightarrow
 \{(c,f)\in C(Y,A)\oplus C(X,B):\pi c=f|_Y\},
 \qquad G\longmapsto(G|_Y,\pi G)
```
is onto. First lift $f$ continuously as in the endpoint lemma. The discrepancy on $Y$ takes values in $\ker\pi$ and extends over $X$: the restriction map for ideal-valued functions has closed image and contains all finite scalar sums times constant ideal elements by the Tietze extension theorem. Correct the lift by that extension. The compactness argument for (8) applies separately on $X$ and $Y$, so the compatible pair is quasinilpotent in the pullback with its maximum norm. Apply the finite-power version of Theorem B to this quotient and evaluate at each point. $\square$

## Verification boundary

These are analytic arguments. The separate Lean theorem about a weighted shift does not verify any of them. In particular (1), the sequence quotient argument, and the use of the fixed-order power-preserving lifting theorem are indispensable here. The constructed lift also satisfies $\|a^k\|\le\sup_{0\le s\le1}\|p(s)^k\|$ for every $k$, an envelope determined by $b$ and the path (5), not generally equal to $\|b^k\|$. The argument does not give exact preservation of all power norms by one lift in the general case.
