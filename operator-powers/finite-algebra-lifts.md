# Compact similarities for finite-dimensional operator algebras

14 December 2026 · Candidate proof. Not peer reviewed. No priority claim.

Let $q:B(H)\to Q(H)$ be the Calkin quotient, with $H$ a separable
infinite-dimensional complex Hilbert space. Matrix norms are spatial.

**Polynomial consequence.** Suppose some nonzero scalar polynomial in
$T\in B(H)$ is compact. Given $h\ge1$, there is **one** compact $K_h$
such that
```math
 \|P(T+K_h)\|=\|P(q(T))\|
 \quad(1\le k\le h,\quad P\in M_k(\mathbb C[z])).                 \tag{1}
```
There is no degree bound. In particular at $h=1$ every polynomially
compact operator admits a simultaneous perturbation for all scalar
polynomials. The size restriction matters even for direct sums of
cube-zero matrices; see [the uniform gap](cubic-gap.md).

**Mechanism.** A positive lift on an operator system need not preserve
multiplication. Instead of using its values as the new generators, use
them to define a Gram matrix for left multiplication. Taking a Hilbert
space quotient then restores the original multiplication in a new norm.
The adjustment of the Gram matrix below forces the new norm to come
from a positive similarity equal to the identity modulo the ideal.

## 1. A finite-dimensional algebra theorem

Let $\mathcal A\subset Q(H)$ be any unital operator algebra of finite
complex dimension $d$, not assumed commutative or self-adjoint. Assume
that a **unital homomorphism** $r:\mathcal A\to B(H)$ with $qr(a)=a$
is given. No contractivity of $r$ is assumed.

**Theorem.** For every $h\ge1$ there is a positive invertible
$S\in I+K(H)$, $S\ge I$, for which $a\mapsto Sr(a)S^{-1}$ is
isometric at every matrix size $k\le h$. Moreover the following two
conditions are equivalent:

1. One such similarity works at **all** sizes at once.
2. The inclusion of $\mathcal A$ has a unital completely contractive
   **linear** lift into $B(H)$.

The same conclusion in condition 2 is obtained by asking for a unital
completely positive (ucp) lift on $\mathcal A+\mathcal A^*$. In this
equivalence $r$ is still a hypothesis, not a consequence of condition 2.

### Obtaining the Gram matrix

Put $\mathcal E=\mathrm{span}\{a^*b:a,b\in\mathcal A\}$. It is a
finite-dimensional operator system. For fixed $h$, use
[Kavruk, Theorem 9.11](https://arxiv.org/pdf/1107.2133#page=38) to lift
its inclusion to a unital $hd$-positive map $\phi:\mathcal E\to B(H)$.
The theorem gives a linear lift, not a homomorphism.

For the all-sizes implication $2\Rightarrow1$, instead extend the
given unital complete contraction to a ucp map on $C^*(\mathcal A)$
and restrict it to $\mathcal E$. To see the extension, first extend
by adjoints on $\mathcal A+\mathcal A^*$: on every level
$Z+Z^*\ge0$ implies $\|1-tZ\|^2\le1+t^2\|Z\|^2$ for $t>0$.
Contractivity and $t\downarrow0$ give positivity of the corresponding
real part. Applying this to both signs when $Z+Z^*=0$ shows that the
real-linear rule is well-defined on the self-adjoint part. Complexify
and apply Arveson extension. This map need only lift $\mathcal A$,
not the products $a^*b$.

Choose a state $\omega$ on $C^*(\mathcal A)$ with
$\omega(a^*a)>0$ for every nonzero $a\in\mathcal A$: average finitely
many states whose positive sets cover the unit sphere by compactness.
Take an orthonormal basis $b_1=1,b_2,\ldots,b_d$ for this inner product.
On $H^d$ put
```math
 R=[r(b_1)\ \cdots\ r(b_d)],\qquad
 G_0=[\phi(b_i^*b_j)]_{ij},\qquad D=G_0-R^*R.
```
At fixed $h$, $D$ is compact by the lift identity. In the all-sizes
case $D_-$ is still compact: applying $q\phi$ to the Gram matrix of
$(1,b_1,\ldots,b_d)$ and taking the Schur complement of its first
diagonal $1$ gives $q_d(G_0)\ge[b_i^*b_j]=q_d(R^*R)$. Functional
calculus gives $q_d(D_-)=0$.

There exists a positive compact $K$ with $D_-\le I_d\otimes K$.
Indeed, for $W=D_-^{1/2}$ with columns $W_j$, take
$K=d\sum_j W_j^*W_j$ and use Cauchy–Schwarz on $\sum_j W_j\xi_j$.
Replace $\phi$ by $\psi=\phi+\omega(\cdot)K$; this preserves the
required positivity at every relevant level. Now
```math
 G=[\psi(b_i^*b_j)] = G_0+I_d\otimes K\ \ge R^*R,\qquad
 G_{11}=I+K.                                                   \tag{2}
```
Unitality of the adjusted map is unnecessary.

### Recovering multiplication by a Hilbert space quotient

Identify $H^d$ with $\mathcal A\otimes H$ using the chosen basis.
Give it the seminorm $\|\xi\|_G^2=\langle G\xi,\xi\rangle$, quotient
by the null space, and complete to a Hilbert space $\mathscr L$.
Let $L_a$ act by left multiplication on the first tensor factor.
For $X=[x_{ip}]\in M_k(\mathcal A)$ put $L_X=[L_{x_{ip}}]$.
We claim, at every allowed size, that
```math
 L_X^*(I_k\otimes G)L_X\le\|X\|^2(I_k\otimes G).              \tag{3}
```
Here the adjoint is initially for the original norm on $H^{kd}$.
Indeed, set $C=I_k\otimes[b_1\ \cdots\ b_d]$. The matrix
```math
 C^*(\|X\|^2I_k-X^*X)C
 =
 \left[\|X\|^2\delta_{pq} b_j^* b_l-
 \sum_i (x_{ip} b_j)^* (x_{iq} b_l)\right]_{(p,j),(q,l)}
```
is positive in $M_{kd}(\mathcal E)$. Each $x_{ip}b_j$ belongs
to $\mathcal A$. Expanding it in the basis and applying $\psi$
entrywise gives exactly the difference in (3). Positivity at level
$kd$ suffices, and follows from positivity at level $hd$ by padding
in the fixed-size case. Thus the null spaces are invariant and the
operators extend to $\mathscr L^k$ with norm at most $\|X\|$.

By (2), $R$ descends and extends to a contraction
$\widetilde R:\mathscr L\to H$. It has a bounded right inverse
$Jv=[1\otimes v]$ with $\|Jv\|^2=\langle(I+K)v,v\rangle$.
Multiplicativity of the **original** lift gives
$\widetilde R L_a=r(a)\widetilde R$, first on elementary tensors
and then by continuity. In particular $\ker\widetilde R$ is invariant.
Transport the Hilbert quotient norm on
$\mathscr L/\ker\widetilde R$ to $H$:
```math
 |v|=\inf_{\widetilde R\xi=v}\|\xi\|_{\mathscr L},
 \qquad
 \|v\|^2\le |v|^2\le\langle(I+K)v,v\rangle.                 \tag{4}
```
The two bounds use the contraction and $Jv$, respectively.
This is a Hilbert norm: the minimal representative is the orthogonal
projection of $Jv$ onto $(\ker\widetilde R)^\perp$. Writing $P$
for that projection gives $M=J^*PJ$, $I\le M\le I+K$.
The positive operator $M-I$ is compact by applying $q$ to the
order bounds. Hence $S=M^{1/2}\ge I$ satisfies $q(S)=1$ and
$|v|=\|Sv\|$.

At size $k$ the quotient is the Hilbert direct sum of $k$ copies
of (4), since the least-norm representative is chosen coordinatewise.
The map induced by $L_X$ is $r_k(X)$ in this norm. By (3),
```math
 \|(I_k\otimes S)r_k(X)(I_k\otimes S^{-1})\|\le\|X\|.
```
The quotient of the displayed operator is $X$, proving equality.
The same construction works for every $k$ with one $S$ when the
input map is ucp. Conversely, an all-sizes isometric homomorphic lift
is itself a unital completely contractive linear lift. This proves
the theorem, including the equivalence.

## 2. Polynomially compact operators

Let $x=q(T)$ and let $m$ be its monic minimal polynomial.
Then $m(T)$ is compact. By Olsen's structure theorem, in the form
recalled in [Olsen (1977), p. 210](https://msp.org/pjm/1977/68-1/pjm-v68-n1-p22-s.pdf#page=3),
there exists a compact $K_0$ such that $R_0=T+K_0$ satisfies
$m(R_0)=0$. This is the only algebraic lifting input needed here.
The algebra $\mathcal A=\mathbb C[x]$ has dimension $\deg m$, and
```math
 r(p(x))=p(R_0)
```
is a well-defined unital homomorphism, since the kernel of evaluation
at $x$ is the ideal generated by $m$. It lifts the inclusion.
Apply Section 1 and set $K_h=SR_0S^{-1}-T$, compact because its
image in the quotient vanishes. Applying the isometry to the matrix
$[p_{ij}(x)]$ proves (1) without a restriction on degrees. A compact
similarity of **$T$ itself** would in general be impossible: if
$m(T)\ne0$, similarity cannot make it zero.

In particular there is a single compact perturbation attaining the
essential norms at **all** sizes and degrees if and only if the
inclusion of $\mathbb C[x]+\mathbb C[x]^*$ has a ucp lift. For
necessity apply the norm identity to $m$ first, so that evaluation
at the perturbed operator factors through $\mathbb C[x]$, and use
the adjoint extension in Section 1. For sufficiency use the theorem.
For a cube-zero lift with $x^2\ne0$ we may take $R_0=T$; in this
case Section 1 gives a second proof of the bounded-size assertion in
[the cube-zero note](cubic-rigidity.md).

## 3. Scope

Olsen's polynomial relation lift, Kavruk's fixed-level positive lift
and Arveson's extension theorem are inputs. The proposed step here
is to retain multiplication by a quotient of the Gram construction
while controlling the similarity modulo the compact operators.
Neither arbitrary operators with nonalgebraic quotient nor existence of
an initial homomorphic lift for an arbitrary finite-dimensional algebra
is asserted. The [affine gap example](cubic-gap.md) concerns increasing
matrix sizes and does not contradict (1). Priority has not been established.
