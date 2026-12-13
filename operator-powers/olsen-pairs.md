# A two-term obstruction to Olsen's simultaneous compact-perturbation question

**Status.** Candidate theorem, 14 December 2026 (UTC+8). The metric
implication is checked in `OlsenPairs.lean`; the graph construction and the
operator-algebra input are written proofs and have not been independently
refereed. This note does not claim priority.

## 1. The question and the statement proved here

Let $H$ be a separable infinite-dimensional Hilbert space,
$Q(H)=B(H)/K(H)$, and write $\|a\|_e$ for the norm of the image of
$a\in B(H)$ in the Calkin algebra. Olsen asked whether, for every $T$,
there is one compact $K$ such that
```math
        \|p(T+K)\|=\|p(T)\|_e
        \qquad\text{for every complex polynomial }p.
```
She also asked the weaker, different question in which $K$ may depend on
$p$. The two quantifiers must not be interchanged. Loring and Shulman
recorded both questions. For each prescribed finite family of nonconstant
polynomials they obtained a common compact perturbation on a dense open
set of operators depending on that family (Theorems 6 and 10). Their
account left the simultaneous question open.

We construct a quasinilpotent $T$ for which the simultaneous assertion
fails in a quantitative way. In fact, for every compact $K$, every
$C<\infty$, and every $N$, there are $N\le m<n$ for which
```math
\left\|2^{n^3-m^3}(T+K)^n-(T+K)^m\right\|
   > C\left\|2^{n^3-m^3}T^n-T^m\right\|_e.                 \tag{1}
```
Here and below $C\ge0$ and the indices start at two. The essential norm
on the right is strictly positive for **every** pair: on a branch of
length $n+2$ compress from its first internal vertex to its $(m+1)$-st.
Only the $m$-th power contributes, giving a lower bound of
$2^{-m(n+2)^2}$ for the essential norm. Thus no fixed compact perturbation even
gives a uniform constant-factor bound for these two-term polynomials.

In contrast, all polynomials with nonnegative coefficients already attain
their essential norms. For each fixed degree **and** matrix size, one
compact similarity works for all complex matrix coefficients of that size.
The degree and size can be arbitrarily large, but must be chosen before
the similarity. The example can be a direct sum of finite nilpotent matrices.

## 2. The non-liftable Calkin subalgebra

We use the following input. Zhao, Dong and Tao construct a separable unital
$C^*$-subalgebra $X\subset Q(H)$ for which the inclusion
$X\hookrightarrow Q(H)$ has no bounded linear lifting to $B(H)$. Their
Corollary 2.8 also states that $X$ fails the bounded approximation property.
Only the first assertion is needed for the obstruction below.

Choose a sequence $(x_n)_{n\ge2}$ in the closed unit ball of $X$ such that
every tail is dense in that ball. Repetitions may be inserted in arbitrarily
long constant blocks. For each $n$, choose a norm-preserving lift
$B_n\in B(H)$, so
```math
q(B_n)=x_n,\qquad \|B_n\|\le1.
```
Indeed, if $b$ lifts $x_n$, replace $b$ by $b f(|b|)$, where
$f(t)=\min(1,\|x_n\|/t)$ for $t>0$ and $f(0)=1$ when $x_n\ne0$;
use the zero lift for zero. Functional calculus gives the assertion.

## 3. The graph operator

Put $G=H\oplus H$, and let $\mathcal H$ be the orthogonal sum of one
source copy $G_s$, one terminal copy $G_t$, and, for every $n\ge2$,
copies $G_{n,1},\ldots,G_{n,n-1}$. Let
```math
        \lambda_n=2^{-n^2},\qquad D_n=B_n\oplus I_H .
```
On the $n$-th branch define a weighted directed shift $T_n$ with edges
```math
 G_s\to G_{n,1}\to\cdots\to G_{n,n-1}\to G_t .
```
Every edge has scalar weight $\lambda_n$; on the first edge the operator
factor is $D_n$, and on all other edges it is $I_G$. Set
```math
        T=\sum_{n\ge2}T_n .
```
The sum converges in norm because $\|T_n\|=\lambda_n$. Distinct branches
have zero products: the only possible common output-input vertex would
have to be a sink of one and a source of the other; none is.
Consequently
```math
        T^k=\sum_{n\ge\max(2,k)}T_n^k,\qquad
        \|T^k\|\le\sum_{n\ge\max(2,k)}\lambda_n^k,
```
and $r(T)=0$, since the $k$-th root is bounded by the tail
$\sum_{n\ge k}\lambda_n$ for $k\ge2$.

The second $H$-coordinate is the same scalar graph with $D_n$ replaced by
the identity. The first coordinate is contractively dominated by it. For a
polynomial $p(z)=\sum_{j\ge0}a_jz^j$ with $a_j\ge0$, the matrix entries of
$p(T)$ are therefore dominated, branch by branch, by the corresponding
entries of the scalar graph $W$: the vector of vertex norms of the
output is bounded coordinatewise by $p(W)$ applied to the vector of
input norms. This follows first for finite partial sums by expanding paths,
then by norm convergence. On the second coordinate we have $p(W)\otimes I_H$.
Tensor a fixed unit vector with an orthonormal sequence in $H$; every
compact sends that sequence to zero in norm. Taking the supremum over
the first vector shows that this summand alone has essential norm
$\|p(W)\|$. It follows that
```math
        \|p(T)\|=\|p(T)\|_e
        \qquad (a_j\ge0).                                  \tag{2}
```
In particular, all powers already attain their essential norms.

## 4. Encoding the non-liftable ball in the powers

Let $q_{\mathcal H}:B(\mathcal H)\to Q(\mathcal H)$ be the quotient map.
Let $\widehat J:X\to Q(\mathcal H)$ be the affine corner map that places
$x$ in the first $H$-coordinate of the source-to-terminal corner and
places the identity in the second coordinate. Equivalently, for the vertex
inclusions $i_s,i_t$ and a lift $b$ of $x$, it is the class of
$i_t(b\oplus I)i_s^*$. Changing lifts changes this operator by a compact.
Compression and extension by zero are contractive and preserve compactness.
Its difference map
```math
        J_0(x):=\widehat J(x)-\widehat J(0)
```
is a linear isometric corner embedding: $\|J_0(x)-J_0(y)\|=\|x-y\|$.

Define
```math
        U_n=2^{n^3}q_{\mathcal H}(T)^n .
```
The length-$n$ branch contributes exactly $\widehat J(x_n)$. All longer branches
contribute a tail, and hence
```math
\|U_n-\widehat J(x_n)\|
\le
\sum_{k>n}2^{-n(k^2-n^2)}
\le
\frac{2^{-n(2n+1)}}{1-2^{-n(2n+1)}}=: \varepsilon_n.          \tag{3}
```
Thus $\varepsilon_n\downarrow0$, and every tail of $(U_n)$ has closure
containing $\widehat J(B_X)$.

## 5. The metric obstruction

More generally, choose **any** lifts $A_n$ of $q_{\mathcal H}(T)^n$,
independently, and any sequence $e_n\ge0$ tending to zero. Put
```math
 V_n=2^{n^3}A_n .
```
Then $q_{\mathcal H}(V_n)=U_n$. Suppose that on some tail all pairs satisfy
```math
\|V_m-V_n\|
\le C\bigl(\|U_m-U_n\|+e_m+e_n\bigr).                       \tag{4}
```

For every $x\in B_X$, choose an increasing subsequence
$s_x(k)$ with $U_{s_x(k)}\to \widehat J(x)$. Equation (4), completeness of
$B(\mathcal H)$, and the vanishing errors imply that
$V_{s_x(k)}$ is Cauchy. Its limit $L_0(x)$ satisfies
```math
q_{\mathcal H}(L_0(x))=\widehat J(x),
\qquad
\|L_0(x)-L_0(y)\|\le C\|J_0(x)-J_0(y)\|.
```
Let $i_{s,1},i_{t,1}:H\to\mathcal H$ include the first coordinates.
Put $F(x)=i_{t,1}^*(L_0(x)-L_0(0))i_{s,1}$.
Then $qF(x)=x$, $F(0)=0$ and ${\rm Lip}(F)\le C$. Extend to $X$ by
```math
 L(0)=0,\qquad L(x)=\|x\| F(x/\|x\|)\quad(x\ne0).
```
For $r=\|x\|\ge s=\|y\|>0$,
$\|L(x)-L(y)\|\le C(r-s)+Cs\|x/r-y/s\|\le3C\|x-y\|$;
the zero case is immediate. Thus $L$ is a Lipschitz right inverse for
$q:q^{-1}(X)\to X$, a Banach quotient with separable range. Apply
Godefroy–Kalton, Corollary 3.2, over the reals. If $R$ is the resulting
bounded real-linear section then $(R(x)-iR(ix))/2$ is a bounded complex-linear
section, contradicting Corollary 2.8. Therefore (4) fails on every tail.
For any compact $K$, $q_{\mathcal H}((T+K)^n)=q_{\mathcal H}(T)^n$.
Taking $e_n=0,\ A_n=(T+K)^n$ and dividing the violated inequality
by $2^{m^3}$ proves (1).

The abstract implication “(4) for every pair implies a Lipschitz lifting” is
formalized in `OlsenPairs.lean`. The file allows arbitrary nonnegative errors
$\varepsilon_n\to0$, and its two declarations compile without added axioms:
only `propext`, `Classical.choice`, and `Quot.sound` are reported.

## 6. Exact equality on each bounded range of degrees and matrix sizes

For a nonconstant scalar polynomial $p$, compressing to two internal
vertices at a distance with nonzero coefficient gives a strict inequality
$\|p(T)\|_e>|p(0)|=r(p(T))$, by testing the first column of the
triangular compression. Thus Loring–Shulman, Theorem 1, applies to each
finite list of nonconstant polynomials. Constants require no change.
Here is an argument for an entire finite-dimensional space at once.

**Proposition.** Fix positive integers $d,h$. For the graph above there is
a positive invertible $S=I+\text{compact}$ with
```math
 \|P(STS^{-1})\|=\|P(T)\|_e,\qquad
 P(z)=A+\sum_{j=1}^d B_jz^j,\quad A,B_j\in M_h(\mathbb C).       \tag{5}
```
The essential norm here is on $\mathbb C^h\otimes\mathcal H$.
Zero padding includes smaller sizes. The proof uses $r(T)=0$
and the compression estimates below. The estimates pass to compact
perturbations; quasinilpotence must be checked separately.

Write $P=P(T)$, $\alpha=\|P\|_e$, $D=\alpha^2 I_h-A^*A$.
On the length $d+2$ branch use the second coordinates at positions
$1,1+j$. The compression, with infinite multiplicity, gives
```math
 \left\|\begin{pmatrix}A&0\\\lambda^j B_j&A\end{pmatrix}\right\|
 \le\alpha,\qquad \lambda=2^{-(d+2)^2}.
```
For $r_j=\lambda^{-j}$, positivity of the defect of this matrix gives
```math
 B_j^*B_j\le r_j^2D,\qquad
 |\langle Au,B_jv\rangle|\le r_j\|D^{1/2}u\|\|D^{1/2}v\| .
```
Indeed its diagonal defects are $D-\lambda^{2j}B_j^*B_j$ and $D$;
apply Cauchy–Schwarz to the positive block matrix. Put $E=\operatorname{supp}D$
and let $F$ be $D^{-1/2}$ on its support, zero elsewhere.
Then $B_j=B_jE,\ A^*B_j=EA^*B_jE$, and
$C_j=FA^*B_jF,\ L_j=B_jF$ have norm at most $r_j$.
This also handles singular $D$, including $D=0$.

For $Y\ge0$, let $\Delta_Y=P^*(I_h\otimes Y)P-\alpha^2(I_h\otimes Y)$.
Expansion gives $\Delta_Y=(D^{1/2}\otimes I)H_Y(D^{1/2}\otimes I)$, with
```math
 H_Y=-E\otimes Y+2\operatorname{Re}\sum_j C_j\otimes YT^j+
 \sum_{i,j} L_i^*L_j\otimes T^{*i}YT^j.
```
In particular $H_I=(F\otimes I)\Delta_I(F\otimes I)$ is nonpositive
modulo compacts. As the coefficients vary, these $H_I$ form a bounded
subset of a fixed finite-dimensional real space. Hence the operators
$J=((H_I)_+)^{1/2}$ form a norm relatively compact set of compact
operators, by continuous functional calculus.

**A common bound.** Let $M=\sup\|J\|$. By finite nets, choose increasing
finite-rank projections $p_n\uparrow I$ on $\mathcal H$, $p_0=0$,
so $\sup_J\|(I_h\otimes(I-p_n))J\|\le2^{-n}$ for $n\ge1$.
Set $f_n=p_n-p_{n-1}$ and $K_*=\sum_{n\ge1}2^{-n}f_n$. Then
```math
 J=(I_h\otimes K_*^{1/2})W_J,\qquad
 W_J=\sum_{n\ge1}2^{n/2}(I_h\otimes f_n)J.
```
By orthogonality the series converges in norm and
$\|W_J\|^2\le2M^2+\sum_{n\ge2}2^n 2^{-2(n-1)}=2M^2+2$.
Consequently $H_I\le JJ^*\le I_h\otimes K_0$, where
$K_0=(2M^2+2)K_*$ is positive compact. In particular
$\Delta_I\le D\otimes K_0$.

For the general $Y$, put $U=E\otimes Y^{1/2}$,
$V=\sum_j C_j\otimes Y^{1/2}T^j$, and
$W=\sum_j L_j\otimes Y^{1/2}T^j$. Then
```math
 H_Y=-U^*U+2\operatorname{Re}(U^*V)+W^*W
 \le-\tfrac12 E\otimes Y+
       3d\,I_h\otimes\sum_j r_j^2T^{*j}YT^j.
```
The inequality follows from
$2\operatorname{Re}(U^*V)\le\tfrac12U^*U+2V^*V$ and
$\|\sum_{j=1}^d Z_j\xi\|^2\le d\sum_j\|Z_j\xi\|^2$.
Define the positive map on compact operators
```math
 \Psi(Y)=6d\sum_j r_j^2T^{*j}YT^j.
```
Since $r(T)=0$, for every $\eta>0$ there is $M_\eta$ with
$\|T^k\|\le M_\eta\eta^k$ for all $k$. Expanding iterates and using
that all powers of $T$ commute gives
```math
 \|\Psi^n\|\le M_\eta^2
       \left(6d\sum_jr_j^2\eta^{2j}\right)^n.
```
Choose $\eta$ so the parenthesis is less than one, and set
```math
        Y=2\sum_{n\ge0}\Psi^n(K_0).
```
This is a norm-convergent positive compact operator and
$Y-\Psi(Y)=2K_0$. Combining the two defect estimates yields
```math
 P^*(I_h\otimes(I+Y))P\le
          \alpha^2 I_h\otimes(I+Y).
```
With $S=(I+Y)^{1/2}=I+\text{compact}$, this says
$\|(I_h\otimes S)P(I_h\otimes S^{-1})\|\le\alpha$.
Its essential norm is unchanged and equals $\alpha$, proving (5).
The constants and $S$ depend on $d,h$, but the estimates are uniform
over every tuple $A,B_1,\ldots,B_d$.

This does not contradict (1): there is no bound on the degree, so these
similarities need not converge or stabilize as $d\to\infty$. Nor does it
settle simultaneous equality at all matrix sizes.

## 7. Realization by finite nilpotent matrices

For this claim use the **particular** algebra of Zhao–Dong–Tao, (2.8)
and Corollaries 2.7–2.8. It is the image of the unital algebra generated by
the compacts and $K(\ell^2)\otimes_{\min}D'$ acting on
$\bigoplus_p(\ell^2\otimes H_p)$, where $p$ ranges over odd primes,
$\dim H_p<\infty$, and $D'\subset\prod_p B(H_p)$ acts coordinatewise.
In summand $p$ make one block of its first $p$ layers together and
one block of each remaining layer. Write $\Delta$ for the full product
of the resulting finite matrix algebras.

For fixed $i,j$, an elementary $e_{ij}\otimes b$, $b\in D'$, is
block diagonal except for finitely many $p<\max(i,j)$, and the
off-block part there has finite rank. Since $\Delta+K(H)$ is closed
(it is the inverse image of the C*-algebra $q(\Delta)$), the entire
unital algebra lies in it. The contractive map retaining diagonal blocks
preserves compactness: this holds for rank-one operators by decay of the
block coordinates, hence for all compacts. Applying it to our lifts
therefore gives contractive $B_n\in\Delta$ without changing $x_n$.

Enumerate the blocks by $b=1,2,\dots$, using the same decomposition at
each vertex on both coordinates. In block $b$ retain only branches of
length $n\le b$, replacing all other edges by zero. For fixed $n$
this removes a finite-rank operator of norm at most $\lambda_n$.
The total change is compact. The new operator is a direct sum of finite
nilpotent matrices and zero summands. Its powers obey the same tail bound,
so it is still quasinilpotent. Entrywise domination by $W$ gives the
upper bound in (2), and its essential norm is unchanged, giving equality.
All quotient identities persist; (5) applies by the same compressions
modulo compacts. The proof of (1) still excludes **every** compact
perturbation, including ones mixing different blocks.

## 8. A complemented annihilator

Put $t=q_{\mathcal H}(T)$ and
$R=\overline{\operatorname{span}}\{t^n:n\ge1\}$.
The commutative nonunital operator algebra $R$ is radical: every
character on its unitization vanishes on $t$, by the power norm
estimate, and hence on $R$. By (3), $\widehat J(B_X)\subset R$.
Taking differences and scaling shows $J_0(X)\subset R$.
Compression to the first source-to-terminal coordinate defines a
contraction $c:Q(\mathcal H)\to Q(H)$. In fact
```math
 c(1)=c(t)=0,\qquad c(t^n)=2^{-n^3}x_n\quad(n\ge2),\qquad
 c J_0=\operatorname{id}_X .
```
Thus $c(R+\mathbb C1)\subset X$, and $J_0c$ is a norm-one
projection onto the isometric copy $J_0(X)$, both on $R$ and on its
unitization. Products of this copy with $R$ vanish on both sides,
because no edge enters the source or leaves the terminal vertex.
If either algebra had the bounded approximation property, restricting
the approximating finite-rank operators to this copy and projecting
back would give the same property for $X$, contrary to Corollary 2.8.
Even the inclusion of $R$ in the Calkin algebra has no bounded linear
lift: restriction to $J_0(X)$ followed by corner compression would lift
the inclusion of $X$.

## 9. Historical boundary and verification

Smith and Ward's 1983 abstract already gives a block-diagonal operator and
an infinite polynomial family for which every finite subfamily has a common
ideal perturbation but the whole family has none. Their stated perturbation
lies in a specified ideal of the block-diagonal algebra. That statement does
not address arbitrary compact operators outside that algebra, which are
allowed in Olsen's question and in (1), on the evidence of the abstract
alone. The original full text was not
available for this check; no priority claim is made.

The Lean file verifies only the metric limit principle. It does not formalize
the Calkin graph, the non-liftability theorem, the compact-corner compression,
the positive-coefficient norm equality, or Proposition (5). Those analytic
arguments, the finite-block realization, the application to $R$ and
the comparison with the complete Smith–Ward text require independent
review. The question with one prescribed polynomial is not settled here.

### Sources

1. C. L. Olsen, [*Norms of Compact Perturbations of Operators*](https://msp.org/pjm/1977/68-1/pjm-v68-n1-p22-s.pdf#page=2),
   Pacific Journal of Mathematics 68 (1977), p. 209.
2. T. Loring and T. Shulman, *A Generalized Spectral Radius Formula and
   Olsen's Question*, [arXiv:1007.4655v2](https://arxiv.org/abs/1007.4655v2), introduction and Theorems 1, 6 and 10.
3. Y. Zhao, Z. Dong and J. Tao, *Maximal operator spaces need not be locally
   reflexive*, [arXiv:2612.04769v2](https://arxiv.org/pdf/2612.04769v2#page=9), (2.8) and Corollaries 2.7–2.8.
4. G. Godefroy and N. J. Kalton, *Lipschitz-free Banach spaces*, Studia
   Mathematica 159 (2003), [Corollary 3.2](https://doi.org/10.4064/sm159-1-6).
5. R. R. Smith and J. D. Ward, *A note on polynomial operator approximation*,
   Proceedings of the American Mathematical Society (1983), 491–494,
   [DOI: 10.1090/S0002-9939-1983-0699420-X](https://doi.org/10.1090/S0002-9939-1983-0699420-X).
