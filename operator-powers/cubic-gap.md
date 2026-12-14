# A uniform affine gap for a direct sum of cube-zero matrices

14 December 2026. Candidate argument; priority and full correctness have not
been independently established.

Let $q$ denote the Calkin quotient on a separable infinite-dimensional
Hilbert space. For a matrix pencil $P=A+Bz$, write
$P(Y)=A\otimes1+B\otimes Y$.

**Claim.** There are a direct sum $T$ of finite matrices with
$\|T\|=1,\ T^3=0\ne q(T)^2$, a constant $c>0$, and a sequence of
pencils $P_h$ of size $h$ such that
```math
 \|P_h(q(T))\|=1,\qquad
 \liminf_{h\to\infty}\|P_h(T+K)\|\ \ge 1+c
 \quad\text{for every compact }K.                         \tag{1}
```
The entire sequence is chosen **before** $K$. For any fixed upper bound
on the sizes, one compact perturbation of $T$ nevertheless achieves
equality with the essential norm for **all** matrix polynomials of those
sizes. By [the square-zero argument](cubic-rigidity.md), the exponent three
cannot be replaced by two.

This is a fixed-representation estimate. An operator-system constant
defined by a supremum over all target systems and maps would not by itself
prove (1).

## 1. Separation from all finite unitary labels

Use the graph in [equation (1) of the cube-zero note](cubic-rigidity.md)
with $d=2,\ r=10,\ \delta=1/4$. Write $n=n(u_1,u_2)$ for the matrix
over $A=C_r^*(\mathbb F_2)$ with the two regular generators, and
$N=n(U_1,U_2)$ for the same graph with **any** two unitaries on
$F=\mathbb C^l$, $l\ge1$. These latter labels need not give a
representation of $A$. Both matrices have norm one.

Take $t_8=2^{-24}$ and put $t_i=(t_{i+1}/6)^4$ for $i=7,\ldots,0$.
Let $\epsilon=t_0^2/4$, where in this paragraph and in estimates below
the $t_i$'s denote tolerances, not vertices. We prove that every unital
completely positive map $\Phi:M_{10}(A)\to B(F^{10})$ satisfies
```math
                   \|\Phi(n)-N\|>\epsilon.                 \tag{2}
```

Suppose otherwise. Use a unital Stinespring dilation
$\Phi(y)=V^*\rho(y)V$. Identifying the equal multiplicity spaces by the
scalar matrix units writes $\rho=\mathrm{id}_{10}\otimes\pi$ on $L^{10}$.
Write $V_a:F\to L^{10}$ for the column of the isometry $V$ at vertex
$a$, $J_b:L\to L^{10}$ for coordinate inclusions, and put
```math
 W_a=J_a^*V_a,\qquad e_a=\|(1-J_aJ_a^*)V_a\|.
```
Thus $\|W_a\|\le1$ and $\|W_a v\|^2\ge(1-e_a^2)\|v\|^2$.
At $a=m_0$ the whole column of $N$ is isometric. For every unit $v$,
the spectral gap in the cube-zero note gives
```math
 (1-\epsilon)^2\le\|\rho(n)V_a v\|^2
 \le 1-(1-6\delta^2)\|(1-J_aJ_a^*)V_a v\|^2 .
```
Consequently $e_{m_0}^2\le4\epsilon=t_0^2$.

**Propagation estimate.** Suppose $e_a\le t$, $\epsilon\le t\le1$.
Take $z=n$ or $n^*$, with corresponding finite matrix $Z=N$ or
$N^*$, and write $Z_a:F\to F^{10}$ for its column. The column of either
model consists of scalar multiples of unitaries in distinct rows, hence
$\|Z_a v\|=s$ for every unit vector $v$, where $s\le1$ is also the
norm of the corresponding represented column on every unit vector.
Replacing $V_a v$ by $J_a W_a v$ changes the squared norm after
applying $\rho(z)$ by at most $2t$, since both vectors have norm at
most one after the contraction. Thus
```math
 \|\rho(z)V_a v\|^2\le s^2+2t,\qquad
 \operatorname{Re}\langle\rho(z)V_a v,VZ_a v\rangle
 \ge s^2-\epsilon .
```
Expanding the square proves
$\|\rho(z)V_a-VZ_a\|\le2\sqrt t$.

Let $b$ be an output row of this column and suppose every other output
row $c$ has $e_c\le t$. Denote the weight of the chosen edge by
$\lambda\ge1/4$, and its unitary labels in the represented and finite
models by $D$ and $D'$ (both identities on scalar edges).
Apply $J_b^*$ to the last estimate, replace $V_a$ by $J_a W_a$,
and drop the other rows in $J_b^*VZ_a$. The first replacement costs at
most $t$, and the other rows cost at most $t$ in total: the scalar
weight sum of every column of either orientation is at most one, and
$\|J_b^*V_c\|\le e_c$ for $c\ne b$. It follows that
```math
        \|D W_a-W_b D'\|\le 16\sqrt t .                    \tag{3}
```
On unit vectors, the two squared norms differ by at most $32\sqrt t$.
Since $D'$ is onto, $e_b^2\le t^2+32\sqrt t\le36\sqrt t$, so
$e_b\le6t^{1/4}$. This argument does not assume that the range of
$W_c$ fills its multiplicity space.

Starting at $m_0$, use the eight consecutive scalar edges along
```math
 m_0,\ s_0,\ t_1,\ m_1,\ s_1,\ t_2,\ m_2,\ s_2,\ t_3.
```
At each step choose the appropriate orientation. Other rows in the
chosen column have already been visited: from $s_j$ the extra row is
$m_j$; from $t_{j+1}$ they are $s_j$ and possibly $m_j$; from
$m_j$ in the reverse orientation there are none. Using the increasing
tolerances gives $e_a\le t_8$ at all nine vertices. The unused $t_0$
vertex is not needed. Apply (3) with $t=t_8$ along this path and to the
two chords $m_j\to t_{j+1}$. With $W=W_{m_0}$ the triangle inequality
along at most eight scalar edges on either side of one chord yields
```math
 \|\pi(u_j)W-WU_j\|\le17\cdot16\sqrt{t_8}=17/256,\quad j=1,2 .
                                                               \tag{4}
```
The same estimate holds for both adjoints by multiplying by the
adjoint unitaries on the two sides.

**Free-group obstruction.** On $L\otimes\bar F$ let
```math
 B=\sum_{j=1}^2\big(\pi(u_j)\otimes\bar U_j+
                         \pi(u_j)^*\otimes\bar U_j^*\big).
```
Its norm is at most $2\sqrt3$. Indeed, replacing $\pi$ by the left
regular representation can only increase the matrix norm. For that
representation, conjugation of the unlabelled adjacency by the diagonal
unitary $\delta_g\otimes v\mapsto\delta_g\otimes\bar U(g)v$ gives the
labelled one, since a pair of unitaries defines a representation of the
free group. For the unlabelled tree, orient away from the root and bound
each edge term by $3^{-1/2}|f(\mathrm{parent})|^2+
3^{1/2}|f(\mathrm{child})|^2$. The root coefficient is $4/\sqrt3$
and every other coefficient is $2\sqrt3$. This proves the upper bound
on the absolute quadratic form for finitely supported vectors, hence
the norm bound.

The unit vector $\Omega=l^{-1/2}\sum_i f_i\otimes\bar f_i$ for an
orthonormal basis of $F$ is fixed by $U\otimes\bar U$ for every
unitary $U$. Thus $\xi=(W\otimes1)\Omega$ satisfies $\|\xi\|\ge3/4$
and, by (4), $\|B\xi-4\xi\|\le4\cdot17/256=17/64$.
This contradicts $(4-2\sqrt3)\|\xi\|>3/8$ and proves (2).

## 2. Passing from completely positive maps to affine tests

Set $c=(\epsilon/4)^2$ and $E=\mathrm{span}\{1,n\}$.
The map $f:E\to B(F^{10})$ taking $1,n$ to $I,N$ has
```math
                             \|f\|_{\rm cb}>1+c.            \tag{5}
```
Here the completely bounded norm is the supremum of the norms at all
finite matrix sizes. Suppose it were at most $1+c$.
The complete contraction $g=f/(1+c)$ admits a factorization
$g(y)=S^*\sigma(y)R$, with a unital representation $\sigma$ of
$M_{10}(A)$ and isometries $S,R$ into the same representation space.

For clarity, the Paulsen operator system and its map here are
```math
 \begin{pmatrix}\lambda 1&x\\y^*&\mu 1\end{pmatrix}
 \longmapsto
 \begin{pmatrix}\lambda I&g(x)\\g(y)^*&\mu I\end{pmatrix}
 \quad(x,y\in E,\ \lambda,\mu\in\mathbb C).
```
At each matrix level, positivity with invertible diagonal blocks is
equivalent to contractivity of the off-diagonal after multiplying on both
sides by their inverse square roots. The latter multiplication commutes
with entrywise $g$; adding a positive scalar to both diagonals and
taking limits covers the singular case. Thus the map is ucp. Extend by
Arveson's theorem to $M_2(M_{10}(A))$, and dilate by
Stinespring. The diagonal matrix units go to projections, so each
coordinate of the dilating isometry lies in the corresponding diagonal
summand (by equality of norms under projection). Identifying the two
summands using the represented off-diagonal matrix unit gives the stated
factorization.

Since $S^*R=(1+c)^{-1}I$, we have
$\|S-R\|^2=2c/(1+c)$. The ucp map $y\mapsto S^*\sigma(y)S$ sends $n$
within $\sqrt{2c}+c\le\epsilon$ of $N$, contrary to (2).
This proves (5). Consequently there is an affine pencil $P$ such that
$\|P(n)\|=1$ and $\|P(N)\|>1+c$. One may always take its size to be
$10l$: in a higher amplification test the output between two unit
vectors; each uses at most $10l$ coordinates in the amplification
space after separate isometries on the left and right. Compress both
coefficient matrices by these isometries. The input norm cannot increase,
and the chosen matrix element is unchanged. For smaller sizes pad with
zeros. Rescale if needed, using linear independence of $1,n$.

## 3. A single operator and a sequence of tests

By [Collins–Male, Theorem 1.5](https://arxiv.org/pdf/1105.4345#page=3)
choose pairs of $l$-dimensional unitaries $U^{(l)}$, one for every
positive integer $l$, whose joint *-polynomial norms converge to those
of $u_1,u_2$. For $l=1$ take any pair; this does not change the
limit. For the other sizes take one realization in the probability-one set,
or intersect first over polynomials with rational complex coefficients
and then use unitary norm bounds. The two left regular generators are free
Haar unitaries for the faithful canonical trace: nonidentity reduced words
have trace zero.

Set $H=\bigoplus_l\mathbb C^l$ and $D_j=\bigoplus_l U_j^{(l)}$.
In the Calkin algebra $u_j\mapsto q(D_j)$ extends to a unital injective
*-homomorphism $\tau:A\to Q(H)$: the quotient norm of a block diagonal
operator with finite blocks is the limsup of the block norms, by truncation
and vanishing of the block compressions of any compact. This proves
isometry first on the group algebra and then by completion. Its matrix
amplifications are injective *-homomorphisms and therefore isometric.
In particular, after reordering coordinates,
```math
 T=n(D_1,D_2)=\bigoplus_l N_l,\qquad
 N_l=n(U_1^{(l)},U_2^{(l)}),\qquad q(T)=\tau_{10}(n).
```
This argument only requires convergence for **fixed scalar** polynomials.
It does not exchange the limit with a supremum over matrix sizes.

For each $l$, select the size $10l$ test in (5) for $N_l$. For
$10l\le h<10(l+1)$, pad this same test to size $h$ by zeros to
obtain $P_h=A_h+B_h z$. For $h<10$ use the constant identity.
The quotient norm is one at every size. The $(t_0,m_0)$ corner of
$P_h(n)$ shows $\|B_h\|\le1$; a diagonal corner gives
$\|A_h\|\le1$, hence $\|P_h(T+K)\|\le1+\|T+K\|$.
If $K_{ll}$ is the $l$-th diagonal
compression of an arbitrary compact $K$, compressing the **affine**
pencil to that block gives
```math
 \|P_h(T+K)\|\ge \|P_h(N_l)\|-\|B_h\|\,\|K_{ll}\|
                    >1+c-\|K_{ll}\| \quad(h\ge10).
```
As $\|K_{ll}\|\to0$, this proves (1), including for perturbations with
off-diagonal blocks. The threshold size may depend on $K$; the pencils
and the positive constant do not. For each fixed size bound the two
quotient compressions and the finite positive-map sum of
[Section 5 of the cube-zero note](cubic-rigidity.md) apply unchanged.
That argument uses only the faithful quotient model and cube-zero lift,
not the extension class in Section 3 of that note.

In fact, for every fixed positive integer $H_0$ a positive block-diagonal
invertible $S_{H_0}=I+\text{compact}$ can be chosen so that the direct sum
$S_{H_0} T S_{H_0}^{-1}$ attains all essential polynomial norms up to size
$H_0$. Equation (1) still holds as $h$ tends to infinity, with the
same tests and constant, since this similarity changes $T$ by a compact.
To obtain the block-diagonal similarity, choose the common
compact majorant in the fixed-size argument scalar on each finite block.
This is possible since the normalized defects are block diagonal, their
positive parts are norm relatively compact among compact operators, and
the supremum of their block norms therefore tends to zero. The finite
positive-map sum, square root and inverse remain block diagonal.

The [finite-dimensional algebra argument](finite-algebra-lifts.md)
gives another proof of the fixed-size norm equalities, without needing
the graph compressions. The constant in (1) is very small. No
quantitative optimality is intended.
