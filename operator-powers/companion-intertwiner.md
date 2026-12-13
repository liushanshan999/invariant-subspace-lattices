# A companion intertwiner for real towers

2026-12-14 (UTC+8) · Candidate proof with AI assistance; not peer reviewed and priority has not been checked.

This note gives a second proof of power growth for the real companion towers in [the open-strip problem](irrational-strip.md). It replaces the special factor ordering and blank slot in that note with a map that intertwines every companion step. The argument uses the step parameter of the tower itself; it does not require an additional restriction on the positive cyclic connection weight.

## Statement and scope

Let $(K_j,t_j)$ be a real tower of finite-dimensional nilpotent cyclic contractions, with $d_j=\dim K_j$, satisfying (T1)–(T4) of [Badea, Calderaro, Noor and Reis, Definition 5.1](https://arxiv.org/pdf/2612.15738v1#page=20). Let $T$ be its limit operator under the slot isometries in that definition. Suppose that from some level onward every step $K_{j-1}\to K_j$ is the real companion step (3.1)–(3.5) of [Badea, Proposition 3.2](https://arxiv.org/pdf/2612.11974v1#page=11), with the same $\tau_j$ as in (T1), $\kappa_j=\tau_j/2$, and any positive connection weight satisfying $\epsilon_j\|R_j\|\le\tau_j$.

**Theorem.** Such a tower satisfies (T5) at all sufficiently late levels, and $T$ is quasinilpotent. For every nonconstant analytic germ $f$ at zero with $|f(0)|=1$,
```math
\lim_{n\to\infty}\frac{\|f(T)^n\|}{(n+1)^r}=+\infty
\qquad\text{for every }r>0.
```
Consequently, for each such $f$ there are vectors $x,y$ for which the orbit $\{f(T)^n x:n\ge0\}$ misses a nonempty intersection of two open real half-spaces. In particular, $f(T)$ fails $(R_2)$.

Every legal factor ordering and every real cyclic vector chosen at each step are allowed. The proof does not cover arbitrary towers satisfying only the abstract axioms, even if they satisfy (T6).

For the original example, take $f(z)=\lambda(1+wz)$ with $|\lambda|=1$ and real $w\ne0$. This is nonconstant, so the theorem gives a counterexample to $(R_2)$ for the resulting real companion tower, including when $\lambda$ is not a root of unity. The construction remains a specific tower construction; it does not assert that every real tower fails $(R_2)$.

## One-step intertwining map

Fix a companion step from a block $(K,t)$ of dimension $d$ to its new block. Write
```math
D=2\nu+2,\qquad \kappa=\tau/2,\qquad X=t\otimes I_D,\qquad S=X+\epsilon R.
```
Let $Y$ be the real companion operator in (3.2), so $XY=YX$, $Y^D=0$, and $S^d=\epsilon Y$. Its factor parameters satisfy $0\le\beta_l\le\kappa^2$. Set
```math
\gamma_0=1,\qquad
\gamma_l=\frac{\beta_1\cdots\beta_l}{\kappa^{2l}}\quad(1\le l\le\nu),
```
and define $P:K^D\to K$ by
```math
Pv=\kappa v_0+\sum_{l=0}^{\nu}\gamma_l\,t^{2l+1}v_{2l+1}.
\tag{1}
```
Since $\gamma_l\in[0,1]$, and $t^{2l+1}=0$ once $2l+1\ge d$, this map has
```math
\|P\|^2
\le \kappa^2+\lfloor d/2\rfloor
\le d.
\tag{2}
```
The first term in (1) reads slot 0; each remaining term reads one distinct odd slot. Cauchy–Schwarz on these orthogonal input slots gives (2); their output vectors need not be orthogonal.

The explicit formula (3.2) gives
```math
PY=0,\qquad PX=tP.
\tag{3}
```
For the first identity, the coefficient of $t v_0$ is $-\kappa+\gamma_0\kappa=0$. At each even slot $2l$, the two contributions cancel because
```math
\gamma_l\kappa=\gamma_{l-1}\beta_l/\kappa.
```
The last remaining term contains $t^D=0$. The diagonal terms involving $\alpha_l$ occur in even slots, which $P$ does not read. The second identity follows because every term of $P$ has a power of $t$ on its left.

Indeed, for a cyclic vector $e$ of $t$, the vectors $g_{ab}=X^aY^b[e]_0$ with $0\le a<d,\ 0\le b<D$ form a basis, triangular in the slots with diagonal columns $\kappa^bt^ae$. The connection $R$ sends $g_{d-1,b}$ to $g_{0,b+1}=Yg_{0,b}$ for $b<D-1$ and vanishes on all other basis vectors. Thus $\operatorname{ran}R\subseteq\operatorname{ran}Y$ and $PR=0$. Hence
```math
PS=tP,\qquad Pp(S)=p(t)P\quad(p\in\mathbb C[z]).
\tag{4}
```
Let $E_1:K\to K^D$ be the isometric inclusion into slot 1. Formula (1) gives $PE_1=t$. Therefore
```math
\|p(S)\|\ \ge\ \frac{\|p(t)t\|}{\sqrt d}.
\tag{5}
```
All identities extend complex-linearly although the companion matrices and $P$ are real.

The exact recurrence for $\gamma_l$ shows that (3)–(5) do not depend on how the admissible quadratic factors are ordered. The connection weight enters $S$ only through the term $\epsilon R$, which is annihilated by $P$.

## Two-step transfer and coefficient growth

For consecutive companion steps, (5), applied first to $zp(z)$ and then to $p(z)$, yields
```math
\|p(t_{j+1})\|
\ge
\frac{\|t_{j-1}^{\,2}p(t_{j-1})\|}
{\sqrt{d_{j-1}d_j}}.
\tag{6}
```

The tower schedule controls the coefficient-reading constant $L(t)$ used in [Definition 5.1](https://arxiv.org/pdf/2612.15738v1#page=20). For all sufficiently large $j$, $d_{j-1}\ge3$. Comparing the coefficients of $z$ and $z^2$ in
```math
(1-z^2)\prod_{l=1}^{\nu_j}(1-\alpha_lz+\beta_lz^2)
\equiv1\pmod {z^{d_{j-1}}}
```
gives
```math
\sum_l\alpha_l=0,\qquad
\sum_l\beta_l=1+\tfrac12\sum_l\alpha_l^2\ge1.
```
Thus $\nu_j\kappa_j^2\ge1$. Also (T4) and $\mu_{j-1}\le4$ give
```math
2L(t_{j-1})\tau_j
\le\Gamma_j
\le\sum_{m>j-1}\Gamma_m
\le\mu_{j-1}/4
\le1.
```
For example, unit test vectors supported in the first and last slots are admissible in (T2), so Cauchy–Schwarz even gives $\mu_{j-1}\le1$. Since $\kappa_j=\tau_j/2$, these inequalities imply
```math
L(t_{j-1})\le \frac1{2\tau_j}
=\frac1{4\kappa_j}
\le\frac{\sqrt{\nu_j}}4
\le\frac1{4\sqrt2}\sqrt{\frac{d_j}{d_{j-1}}}.
\tag{7}
```
The final inequality uses $d_j=d_{j-1}(2\nu_j+2)$ and $d_{j-1}\ge1$.

Let $f(z)=\lambda(1+g(z))$, where $|\lambda|=1$ and
```math
g(z)=a_s z^s+O(z^{s+1}),\qquad a_s\ne0,\quad s\ge1.
```
Fix an integer $q\ge1$, set $h=sq$, and take any sufficiently large $j$ with $h+2<d_{j-1}$. The coefficient $[z^h]f(z)^n$ equals $\lambda^n$ times a polynomial in $n$ of degree $q$, with leading coefficient $a_s^q/q!$. In particular, for all sufficiently large $n$,
```math
|[z^h]f(z)^n|\ge c_{f,q}n^q
\tag{8}
```
for some $c_{f,q}>0$.

In (6) take the Taylor polynomial of $f^n$ through degree $d_{j+1}-1$; nilpotence makes this exact at all three blocks. For a cyclic nilpotent $t$ of dimension $d$, $L(t)$ is the maximum of 1 and the supremum of $\sum_{k=2}^{d-1} k|a_k|$ over $\|\sum_{k=2}^{d-1} a_k t^k\|\le1$. Applying this definition to
$t_{j-1}^2 f(t_{j-1})^n/\|t_{j-1}^2 f(t_{j-1})^n\|$
shows that
```math
\|t_{j-1}^2 f(t_{j-1})^n\|
\ge \frac{(h+2)|[z^h]f(z)^n|}{L(t_{j-1})}.
```
Together with (6)–(8), and $d_j\le n$, this gives
```math
\|f(t_{j+1})^n\|
\ge c'_{f,q}\frac{n^q}{d_j}
\ge c'_{f,q}n^{q-1}
\tag{9}
```
for every sufficiently large $n$, after decreasing the positive constant if needed. In the first inequality we used
```math
L(t_{j-1})\sqrt{d_{j-1}d_j}
\le \frac{d_j}{4\sqrt2}.
```
For each sufficiently large $n$, choose $j$ with $d_j\le n<d_{j+1}$; such a $j$ exists because the dimensions increase by at least a factor of three at every step.

## The companion step forces tail (T5)

For all sufficiently late $j$, set $d=d_{j-1}\ge3$, $D=D_j$, $t=t_{j-1}$, and $S_j=t_j$, so $d_j=dD$. Let
```math
c_j=\|t_j^{d_j-2}\|>0.
```
The top monomial in the definition of $L(t_{j-1})$, together with (T4) and $\mu_{j-1}\le4$, gives
```math
\tau_j\le\frac{\|t^{d-1}\|}{2(d-1)}
\le\frac{c_{j-1}}{2(d-1)}.
\tag{10}
```
For a cyclic vector $e$, the companion step's chain connection satisfies
```math
R_jg_{d-1,0}=g_{0,1}=Y[e]_0=-[te]_0+\kappa_j[e]_1.
```
Its two terms occupy orthogonal slots, and
$\|t^{d-1}e\|\le c_{j-1}\|te\|$. Hence
```math
\|R_j\|\ge1/c_{j-1},\qquad
\epsilon_j\le\tau_jc_{j-1}\le c_{j-1}^2.
\tag{11}
```
Since $S_j^d=\epsilon_jY$, and both $Y$ and $S_j$ are contractions,
```math
0<c_j
=\|(S_j^d)^{D-1}S_j^{d-2}\|
\le\epsilon_j^{D-1}
\le c_{j-1}^{\,2(D-1)}.
\tag{12}
```
The equality of exponents uses $d(D-1)+(d-2)=dD-2$. Because $\epsilon_j\le\tau_j\to0$, eventually $c_j<1$. Set $b_j=-\log(c_j)/d_j$. Then (12) yields
```math
b_j\ge \frac{2(D_j-1)}{D_j}b_{j-1}\ge\tfrac32 b_{j-1}.
```
So eventually $b_j\ge(j+1)\log2$. Applying (10) at the next step,
```math
2d_j\tau_{j+1}
\le\frac{d_j}{d_j-1}c_j
\le2c_j
\le2^{-j d_j}.
```
Thus (T1)–(T4) and the explicit companion construction force (T5) from some level onward. The estimate $\|T^{d_j}\|\le2d_j\tau_{j+1}$ then proves $r(T)=0$. This does not establish (T6).

## Passing to the tower limit

Write $\widehat t_{j+1}$ for the amplification of $t_{j+1}$ to the limit space. By (T1),
```math
\|T-\widehat t_{j+1}\|\le2\tau_{j+2}.
```
The tail (T5) just derived, at level $j+1$, gives
```math
2\tau_{j+2}\le
\frac{2^{-(j+1)d_{j+1}}}{d_{j+1}}.
\tag{13}
```
Thus the limit comparison uses the tail estimate derived from (T1)–(T4), not the stronger (T6).

Fix $f$. Choose a circle $|z|=\rho>0$ inside its disk of analyticity. Since $T$ is quasinilpotent by the preceding estimate and $\widehat t_{j+1}\to T$ in norm, the resolvents on this circle are uniformly bounded for all sufficiently large $j$ by the Neumann series. The Cauchy integral formula and the resolvent identity then give constants $C_f,M_f\ge1$, independent of $j,n$, such that
```math
\|f(T)^n-f(\widehat t_{j+1})^n\|
\le C_f M_f^n\|T-\widehat t_{j+1}\|.
\tag{14}
```
Indeed, integrate $f(z)^n$ against the difference of the two resolvents and take $M_f=\max(1,\max_{|z|=\rho}|f(z)|)$. When $d_j\le n<d_{j+1}$, (13)–(14) imply
```math
\|f(T)^n-f(\widehat t_{j+1})^n\|
\le C_f M_f^{d_{j+1}}2^{-(j+1)d_{j+1}}
\longrightarrow0
```
as $j\to\infty$. Isometric amplification preserves the norm, so (9) transfers to $f(T)^n$, up to an error tending to zero. Since $q$ can be chosen arbitrarily large, this proves the asserted superpolynomial growth.

## From norm growth to an orbit avoiding a strip

Use the sign-selection argument of [Ball, Lemma 3](https://arxiv.org/pdf/math/9201218v1#page=4). For unit vectors $h_n$ in a real Hilbert space and positive summable weights $a_n$, maximize the norm of $u=\sum_n\sigma_n a_nh_n$ over all sign sequences. The sign space is compact and the series converges uniformly. Flipping one sign yields $0\le4a_n(\sigma_n(u,h_n)-a_n)$, hence $|(u,h_n)|\ge a_n$.

On the underlying real Hilbert space let $B_n=f(T)^n$, invertible since $f(0)\ne0$ and the spectrum of $T$ is $\{0\}$. Choose unit $v_n$ with $\|B_n^*v_n\|\ge\|B_n\|/2$. Use $h_n=B_n^*v_n/\|B_n^*v_n\|$ to obtain $x$ with $\|B_nx\|\ge a_n\|B_n\|/2$. Apply the same argument to the normalized vectors $B_nx$. This gives one pair $x,y$ with
```math
|\operatorname{Re}\langle f(T)^n x,y\rangle|
\ge \tfrac12 a_n^2\|f(T)^n\|\quad(n\ge0).
```
Take $a_n=(n+1)^{-2}$. Superpolynomial growth makes the right side bounded below by a positive constant, and in fact makes its quotient by every fixed $(n+1)^r$ tend to infinity. For a sufficiently small $\delta>0$, the orbit therefore misses
```math
\{v:\operatorname{Re}\langle v,y\rangle>-\delta\}
\cap
\{v:\operatorname{Re}\langle v,-y\rangle>-\delta\},
```
a nonempty open strip containing zero. The pair $x,y$ may depend on $f$.

## Verification boundary

The [exact rational checker](check_irrational_strip.py) tests the four maps $PY,PX,PR,PS$ on each of [912 columns across seven finite models](irrational-strip-checks.json), with 22 slot-1 checks. Changing the slot-3 coefficient breaks cancellation in all three dimension-four models. [Lean](IrrationalStrip.lean) checks that the assumed one-step relations propagate to powers, finite sums and the two-step entry identity; see the [run record](irrational-strip-lean.json). The explicit matrix identities in general dimension, coefficient estimate, deduction of tail (T5), resolvent argument and sign selection remain paper arguments.

The earlier [special-slot proof](irrational-strip.md) gives a stronger exact compression identity under a special ordering. The [diagonal selection proof](epsilon-selection.md) imposes an extra restriction on the weights. Neither is needed here. Under the additional (T6) hypothesis of the original question, the positive $(R_1)$ assertion for irrational rotations and real nonzero $w$ comes from [BCNR, Theorem C and Lemma 6.1](https://arxiv.org/pdf/2612.15738v1#page=23).
