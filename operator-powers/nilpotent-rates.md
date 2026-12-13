# How fast must nilpotent approximants converge?

14 December 2026 (UTC+8) · Research draft with AI assistance. Not peer reviewed; priority unconfirmed.

**Abstract.** Let $d_n(A)$ be the operator-norm distance to operators annihilated by the monomial of degree $n$. On a Hilbert space, even a compact quasinilpotent weighted shift can have arbitrarily slow prescribed decay of $d_n$, up to an absolute factor. In particular the converse in Apostol and Salinas, Problem 1 (1975), is false. In the other direction, for a prescribed decreasing sequence of upper bounds on $d_n$, we give a necessary and sufficient logarithmic series test for those bounds to force quasinilpotence. A binary tree model compares the largest possible norms of individual powers and gives spectral-radius bounds with sharp exponential coefficients. The upper estimates apply to arbitrary complex unital Banach algebras.

## 1. The converse question

Write
```math
d_n(A)=\inf\{\|A-N\|: N^n=0\},\qquad n\ge1.
```
In particular $d_1(A)=\|A\|$. In a concrete operator algebra, distances are taken in the stated algebra; for a Hilbert space $H$ our default is the full $B(H)$. We never require an approximant to respect a shift, a basis, or a decomposition.

[Apostol and Salinas, *Pacific J. Math.* 61 (1975), 327–337, p. 334, Proposition 4.1 and Problem 1](https://msp.org/pjm/1975/61-2/pjm-v61-n2-p03-s.pdf#page=9) show that the existence of $N_j^{m_j}=0$ with $\liminf_j\|A-N_j\|^{1/m_j}=0$ implies quasinilpotence, and ask for the converse. The reciprocal-weight example below makes the liminf at least **one** for every sequence with $m_j\to\infty$.

The compact shift in [Remark 4.5, p. 336](https://msp.org/pjm/1975/61-2/pjm-v61-n2-p03-s.pdf#page=11), credited to D. A. Herrero on p. 327, is explicitly pseudonilpotent. That example concerns slow decay of the roots of power norms. Here the lower bound is for the distance to **all** operators annihilated by a prescribed power. No claim of historical priority is intended.

**Theorem 1 (prescribing the errors).** For every positive nonincreasing sequence $b_n\to0$, there is a compact quasinilpotent unilateral weighted shift $W$ on complex $\ell^2$ such that
```math
 b_n/4\le d_n(W)<2b_n\qquad(n\ge1).
\tag{1}
```
No monotonicity of the errors of a chosen sequence of approximants is required.

**Cut lemma.** Let $We_i=w_i e_{i+1}$, with bounded positive nonincreasing weights indexed from 1. For $L\ge n\ge1$,
```math
 \frac{w_L-w_{L+1}}2\le d_n(W)\le w_n.
\tag{2}
```
The upper bound follows by retaining just the weights with $i<n$. To prove the lower bound suppose $a=w_L>b=w_{L+1}$, $N^n=0$, and $\delta=\|N-W\|<(a-b)/2$. Let $P$ project onto the first $L$ coordinates and put $Q=I-P$. There is a nonzero $x\in PH$ such that
```math
 (N^k x)_L=0\qquad (0\le k<n-1).
\tag{3}
```
Indeed these are at most $n-1$ complex homogeneous linear equations in $L$ variables. For $n=1$ there are no conditions.

If $v_L=0$, the shift sends the head and the tail of $v$ into the corresponding head and tail, so
```math
 \|PWv\|\ge a\|Pv\|,\qquad \|QWv\|\le b\|Qv\|.
```
Take $v\ne0$ with $v_L=0$ in the cone $\|Qv\|\le\|Pv\|$. By orthogonality,
```math
\begin{aligned}
\|PNv\|-\|QNv\|
&\ge (a-b)\|Pv\|-\sqrt2\,\delta\|v\|\\
&\ge (a-b-2\delta)\|Pv\|>0.
\end{aligned}
```
Here the first inequality uses $\|P(N-W)v\|+\|Q(N-W)v\|\le\sqrt2\delta\|v\|$. By (3), induction puts $N^{n-1}x$ in the cone and keeps it nonzero. On the last step there is no condition on coordinate $L$: for any nonzero $v$ in the cone,
```math
 \|Nv\|\ge\|Wv\|-\delta\|v\|
 \ge(a-\sqrt2\delta)\|Pv\|>0.
```
This contradicts $N^n=0$. The argument imposes constraints only on the initial vector, and allows completely arbitrary mixing by $N$. This proves (2).

**Proof of Theorem 1.** Round each $b_i$ upwards to the least integral power of two $w_i\ge b_i$. Then $b_i\le w_i<2b_i$. Given $n$, take $L$ to be the last index with $w_L=w_n$. It exists since $w_i\to0$, and $w_{L+1}\le w_n/2$. Formula (2) yields (1). Truncations converge in norm, so $W$ is compact. Moreover $\|W^k\|=\prod_{i=1}^k w_i$; for any $\varepsilon>0$ all but finitely many factors are at most $\varepsilon$, so $r(W)=0$. All weights are positive, so $W$ is not nilpotent. $\square$

**A single explicit answer to Problem 1.** Rounding is not needed: take $w_i=1/i$. Then $\|W^n\|=1/n!$, while (2) with $L=n$ gives
```math
 \frac{1}{2n(n+1)}\le d_n(W)\le\frac1n.
\tag{4}
```
Thus $d_n(W)^{1/n}\to1$. These roots also have strictly positive infimum over all $n\ge1$, which rules out sequences of bounded or irregular orders as well. This conclusion concerns **all** nilpotents on the Hilbert space, not just truncations. The example even belongs to every Schatten class $S_p$, $p>1$, since the singular values are $1/i$. Replacing the weights by $i^{-2}$ gives a trace-class example by the same gap estimate.

**Formal statement.** In [NilpotentRates.lean](NilpotentRates.lean), `NilpotentRates.apostol_salinas` proves that on complex $\ell^2(\mathbb N)$ there exists a bounded operator of spectral radius zero for which **every** sequence of positive orders and every corresponding sequence of nilpotents gives strictly positive liminf of the roots. Orders need not be minimal. The formal argument uses $L=n+1$ and imposes one additional homogeneous equation; the triangle inequality in place of orthogonality gives $1/[4(n+1)(n+2)]$, hence the uniform root bound $1/24$. The lemma `liminf_bound` states the numerical liminf bound itself, in the extended nonnegative reals, so unbounded error sequences are allowed. [Checked declarations and environment](nilpotent-rates-lean.json). The proof of compactness, the sharper constants, and the results below are not part of the formal statement.

## 2. Which upper bounds force spectral radius zero?

Let $b_1\ge b_2\ge\cdots>0$. Unlike in Theorem 1, it is not necessary to assume $b_n\to0$.

**Theorem 2 (universal threshold).** The following are equivalent:

1. In every complex unital Banach algebra, $d_n(A)\le b_n$ for all $n$ implies $r(A)=0$.
2. The same implication holds in $B(\ell^2)$.
3. The series
   ```math
   \sum_{n\ge1} \frac{\log(b_1/b_n)}{n(n+1)}
   \tag{5}
   ```
   diverges.

This is a test on a proposed **envelope**, not a characterization of individual quasinilpotents by their distances. By Theorem 1 arbitrarily slow convergence of the distances can occur even for compact quasinilpotents.

**Proof, divergent case.** Since $d_n(\lambda A)=|\lambda|d_n(A)$, scale to $b_1=1$, and put $c_n=\log(1/b_n)$. Monotonicity and summing $1/[n(n+1)]$ on each dyadic interval show that (5) diverges precisely when $\sum_{j\ge0}2^{-j}c_{2^j}=\infty$.
Choose $Q_j^{2^j}=0$ with $\|Q_j-A\|\le2b_{2^j}$; $Q_0=0$. Let $B_j$ be the supremum of $\|X^{2^j}\|$ for $X=A$ or $X=Q_\ell,\ \ell\ge j$. All are finite. If some $B_j=0$ we are done. Otherwise,
```math
 B_j\le 4\cdot 2^j b_{2^j}\prod_{i<j} B_i.
\tag{6}
```
Indeed, expand $X^{2^j}-Q_j^{2^j}$ by telescoping. The term with $X^k$ on the left has $Q_j^{2^j-1-k}$ on the right. These two exponents have complementary binary digits below $j$. Every power $2^i$, $i<j$, is used exactly once on one side or the other. The middle factor has norm at most $4b_{2^j}$. No commutation between $X$ and $Q_j$ is used. An empty power is omitted throughout.

Set $s_j=-\sum_{i<j}\log B_i$. Then
```math
 2^{-j-1}s_{j+1}\ge 2^{-j}s_j+
 \frac{c_{2^j}-(j+2)\log2}{2^{j+1}}.
```
Consequently $2^{-j}s_j\to\infty$. If $r(A)>0$, then $B_i\ge r(A)^{2^i}$, whence $s_j\le-(2^j-1)\log r(A)$, a contradiction. This proves $3\Rightarrow1$; $1\Rightarrow2$ is immediate.

**Proof, convergent case.** Use the classical dyadic pattern of a Kakutani weighted shift, with weights chosen to fit the whole envelope. For $k\ge1$ let $v_2(k)$ be the exponent of 2 in $k$, and set
```math
 w_k=b_{2^{v_2(k)+1}-1},\qquad We_k=w_k e_{k+1}.
```
If $2^j\le n<2^{j+1}$, delete every weight whose index is divisible by $2^j$. The resulting shift is annihilated by the power $2^j$, and the error is at most $b_{2^{j+1}-1}\le b_n$. Among $1,\ldots,2^m-1$ exactly $2^{m-1-j}$ indices have valuation $j$ for $0\le j<m$. Thus, still with $b_1=1$,
```math
 \frac{-\log\|W^{2^m-1}e_1\|}{2^m-1}
 =\frac{2^m}{2^m-1}\sum_{j<m}2^{-j-1}c_{2^{j+1}-1}.
```
This is bounded when (5) converges. The spectral-radius formula, applied along these lengths, gives $r(W)>0$. This proves $2\Rightarrow3$. $\square$

**Example.** For $b_n=\exp(-n/\log^\alpha(e+n))$ with $0<\alpha\le 1$, the bounds force spectral radius zero although $b_n^{1/n}\to1$. For $\alpha>1$ the shift construction gives positive spectral radius. One may use the nonincreasing minorant $\min_{k\le n} b_k$ if the displayed expression is not monotone initially; the tail is unchanged.

## 3. A finite-scale version by binary trees

Fix the envelope and put $R_0=1$ and
```math
 R_n=b_n\max_{i+j=n-1} R_i R_j .
\tag{7}
```
Equivalently, label every vertex of an ordered binary tree by $b_s$, where $s$ is the number of vertices in the subtree rooted at that vertex. Then $R_n$ is the maximum product of labels over trees with $n$ vertices, with left and right children optional.

**Theorem 3.** There is one operator $S$ on a separable Hilbert space with $d_n(S)\le b_n$ and $\|S^n\|=R_n$ for every $n\ge1$. Every element of a complex unital Banach algebra satisfying the same distance bounds obeys
```math
 \|A^n\|\le K^n R_n \quad (n\ge1),\qquad K=3+2\sqrt 2.
\tag{8}
```

**The model.** For each finite nonempty tree use its labels in inorder (left subtree, root, right subtree) as the successive weights of a finite shift, with one more basis vector than weights. Take the orthogonal direct sum over all these trees. This is a countable sum, bounded in norm by $b_1$; the norm of a power is the supremum of its consecutive weight products since the nonzero columns are orthogonal. Any consecutive interval of $n$ labels is the inorder list of a tree of $n$ vertices with labels no smaller than the original ones: descend to the first root belonging to the interval and recursively restrict its left and right subtrees. Each retained subtree has only shrunk. In particular at least one original label is at most $b_n$, and the product is at most $R_n$. Deleting all weights at most $b_n$ therefore kills every path of length $n$ and costs at most $b_n$. A maximizing tree of size $n$ supplies equality in the norm assertion.

**The comparison.** Define $C_0=1$ and for $n\ge1$ set
```math
 C_n=\sum_{k=1}^n\ \sum_{i_0+\cdots+i_k=n-k}\prod_{j=0}^k C_{i_j},
```
where all indices are nonnegative. We claim $\|A^n\|\le C_nR_n$. Given $\eta>0$, choose $Q=A+E$ with $Q^n=0$ and $\|E\|\le(1+\eta)b_n$. In the noncommutative expansion of $(A+E)^n=0$, isolate $A^n$. Each remaining word has the form $A^{i_0}E A^{i_1}\cdots E A^{i_k}$, with indices as in the sum; a zero exponent means we omit that factor. By (7),
```math
 b_n^k R_{i_0}\cdots R_{i_k}\le R_n .
```
Indeed, join maximizing trees of the indicated sizes (allowing empty trees) successively in pairs under new roots. There are $k$ new roots, each with a subtree of size at most $n$, hence a label at least $b_n$. Applying induction to all the nonempty runs of $A$ and letting $\eta\downarrow0$ proves the claim.

Set $t=3-2\sqrt2=1/K$ and $H=1+1/\sqrt2$. If $U_m=\sum_{n=0}^m C_n t^n$, the recurrence and nonnegativity give, inductively,
```math
 U_0=1,\qquad U_m\le1+\sum_{k\ge1}t^k U_{m-1}^{k+1}
 \le 1+\frac{tH^2}{1-tH}=H .
```
Thus $C_nt^n\le H-1<1$ for $n\ge1$, proving (8). $\square$

The model captures the supremum of possible spectral radii, and the supremum of each power norm after taking its corresponding root, within the factor $K$. We do not claim that this factor is optimal.

## 4. Sharp exponential rates for the spectral envelope

**Theorem 4.** Retain the assumptions of Theorem 3 and let $\rho(b)$ denote the supremum of the spectral radii over the admissible bounded operators on $\ell^2$, or over all admissible elements of complex unital Banach algebras. All logarithms are natural unless a base is displayed. Write
```math
 c_s=\log(b_1/b_s),\qquad q_s=c_s-c_{s-1}\quad(s\ge2),\qquad
 D=\sum_{s\ge2}\frac{q_s}{s}=\sum_{n\ge1}\frac{c_n}{n(n+1)}.
```
The equality follows by exchanging nonnegative sums. For both choices of $\rho$,
```math
 b_1 e^{-D/\log 2}
 \ \le\ b_1\exp\!\left(-\sum_{s\ge2}q_s\log_2(1+1/s)\right)
 \ \le\ \rho(b)\ \le\ b_1\min\{1,Ke^{-D}\}.
```
The coefficients $1/\log 2$ and $1$ in the two bounds involving $D$ are optimal, even if arbitrary universal multiplicative constants are allowed.

**Proof.** For any tree $T$ with $n$ vertices, let $s_v$ be the subtree size at $v$, and $L_s(T)$ the number of vertices with $s_v\ge s$. The cost
```math
 C(T)=\sum_v c_{s_v}=\sum_{s\ge2} q_s L_s(T)
```
has minimum $F(n)=n\log b_1-\log R_n$, with $F(0)=0$. By Theorem 3 and the spectral radius formula,
```math
 \lim_{n\to\infty}F(n)/n=\log(b_1/r(S)),\qquad
 r(S)\le\rho(b)\le \min\{b_1,Kr(S)\},
```
where the limit may be infinite. The vertices counted by $L_s$ form an ancestor-closed set. Removing them leaves at most $L_s+1$ trees each of size at most $s-1$, so $L_s\ge\lfloor n/s\rfloor$. Taking any finite number of terms before passing to the limit yields $\log(b_1/r(S))\ge D$.

For the reverse estimate add an external leaf at every vacant child position. A subtree of size $s_v$ then has $s_v+1$ external leaves. For each integer $N\ge1$, form a tree with $N$ external leaves by splitting leaf counts at every internal vertex as evenly as possible. Denote its cost by $B(N)$. At depth $h$, the counts of leaves below vertices are either $\lfloor N/2^h\rfloor$ or $\lceil N/2^h\rceil$, including zeros for vacant positions after all smaller branches have ended. This follows by induction, allowing $1$ to split artificially into $1,0$ and $0$ into $0,0$, which does not affect any count of at least $s+1$ leaves. Hence the number contributing to $L_s$ at depth $h$ is
```math
 \min\{2^h,(N-s\,2^h)_+\}.
```
Extend $B$ to the real half-line $[1,\infty)$ by linear interpolation. The displayed expression is piecewise linear in $N$ with integer breakpoints, so for all real $x\ge1$,
```math
 \frac{B(x)}x=\sum_{s\ge2}q_s\sum_{h\ge0} f_s(2^h/x),
 \qquad f_s(y)=\min\{y,(1-sy)_+\}.
```
Average over $x\in[2^k,2^{k+1}]$ with probability measure $dx/(x\log 2)$. For each $s$ the changes of variable $y=2^h/x$ give intervals with disjoint interiors. The average of $B(x)/x$ is therefore at most
```math
 \sum_{s\ge2}\frac{q_s}{\log 2}\int_0^\infty f_s(y)\frac{dy}{y}
 =\sum_{s\ge2}q_s\log_2(1+1/s).
```
For the equality split the integral at $1/(s+1)$ and $1/s$. Since $B(N)\ge F(N-1)$, interpolation shows that the liminf of these averages is at least $\log(b_1/r(S))$. Finally $\log(1+1/s)\le1/s$. This proves the bounds, with the convention $e^{-\infty}=0$.

**Optimality.** For the upper bound take $b_n=1$ for $n<m$, $b_n=e^{-am}$ for $n\ge m$, where $m\ge2$, $a>0$. Then $D=a$. A shift whose weights are $e^{-am}$ at multiples of $m$ and $1$ elsewhere has spectral radius $e^{-a}$, since its $m$-th power is $e^{-am}$ times an isometry. It is admissible: use zero below $m$, and delete the small weights for all $n\ge m$. Let $a\to\infty$.

For the lower bound take $c_s=\min(s-1,m-1)$, $b_s=e^{-c_s}$, $m\ge2$. Then $D=\sum_{s=2}^m1/s=\log m+O(1)$. Put $g(x)=x\log_2\min(x,m)$ for $x\ge1$. For positive integers $a+b=N$,
```math
 g(N)-g(a)-g(b)\le\min(N,m).
```
If $N\le m$ this is the binary entropy bound. If $N>m$ and both children have at most $m$ leaves, convexity of $x\log_2 x$ bounds the difference by $N\log_2(2m/N)\le m$, since this last function decreases on $[m,2m]$. If one child has at least $m$ leaves, the difference is either zero or $t\log_2(m/t)\le m$ for the other child of size $t<m$.

At a vertex with $N\ge2$ leaves below it the local cost is $\min(N-2,m-1)\ge\min(N,m)-2$. Summing the preceding inequality over the internal vertices cancels all intermediate terms, and $g(1)=0$. Thus every tree with $n$ internal vertices costs at least $g(n+1)-2n$. Consequently $\rho(b)\le K e^2m^{-1/\log 2}$. Letting $m\to\infty$ proves the optimality assertion. $\square$
