# 逐层缩小连接权的对角选参

2026-12-14（北京时间） · 候选证明，AI 辅助推导，未经同行评议或优先权核查。

## 1. 结论范围

沿用 [实伴随塔稿](irrational-strip.md) 的定义和记号。固定任意初始实幂零循环块 $(K_0,t_0)$，其中 $\|t_0\|<1$。在每个后续层，允许先任意选择合法的实二次因子顺序，并在当前块上任意选取实循环向量，再按原实伴随步构造下一块；只要在完成这些选择后再缩小连接权 $\epsilon_j>0$，便可构造一座满足 $(T1)$–$(T6)$ 的实塔，其极限算子 $T$ 同时满足

```math
 \lim_{n\to\infty}\frac{\|f(T)^n\|}{(n+1)^r}=+\infty
 \quad\text{对每个 }r>0
```

以及每个非常数解析芽 $f$ 且 $|f(0)|=1$。

因此，对每个这样的 $f$，两次 Bang 符号选择给出一对向量，使 $f(T)$ 的一条轨道避开一个非空的两个实开半空间之交。向量对可以依赖 $f$。这说明存在一座实塔，使所有这类函数变换都不满足 $(R_2)$；它不说明每座实塔都不满足 $(R_2)$。选参需控制连接权，故结论也不覆盖连接权已经预先固定的任意塔。

## 2. 与连接权无关的系数读出

在从旧块 $(K,t)$ 到新块的某一步，记旧维数为 $d$，循环向量为 $e$，槽数为 $D=2\nu+2$，$X=t\otimes I_D$，$Y$ 为实伴随构造中的算子。设

```math
g_{ij}=X^iY^j[e]_0\qquad(0\leq i<d,\ 0\leq j<D).
```

由实伴随构造，$\{g_{ij}\}$ 是一组基。令 $S=X+\epsilon R$，并令 $e'=[e]_0=g_{00}$。构造中的链关系给出

```math
 Sg_{ij}=
 \begin{cases}
  g_{i+1,j},&i<d-1,\\
  \epsilon g_{0,j+1},&i=d-1,\ j<D-1,\\
  0,&i=d-1,\ j=D-1.
 \end{cases}
```

所以

```math
 S^{i+dj}e'=\epsilon^j g_{ij}.
```

特别地，在 $g$ 基下取第 $(h,0)$ 坐标的线性泛函 $\psi_h$，则它不依赖 $\epsilon$，且对任意多项式 $p$ 和 $0\leq h<d$，

```math
 \psi_h\!\left(p(S)e'\right)=[z^h]p(z).                    \tag{1}
```

这是全链基上的系数读出；只看物理首槽的泛函不能替代它，因为其他链可能回流到该槽。基 $g$、向量 $e'$ 与泛函 $\psi_h$ 在选 $\epsilon$ 之前均已确定。

## 3. 对所有解析芽统一的有限层下界

对 $j\geq1$，令 $\mathcal F_j$ 为

```math
 f(z)=\lambda(1+g(z)),\quad |\lambda|=1,
```

其中 $g(z)=\sum_{k\geq1}a_kz^k$ 非零，并存在首个非零次数 $s\leq j$，满足

```math
 |a_s|\geq 1/j,\qquad |a_k|\leq j^k\quad(k\geq1).
```

这些类递增。任意非常数解析芽 $f$ 且 $|f(0)|=1$ 都属于某个 $\mathcal F_j$：取其首个非零系数的下界，再在收敛圆内用 Cauchy 估计控制全部 Taylor 系数，即可取充分大的 $j$。

在塔第 $j$ 层，旧维数为 $d_j\geq3^j$，故 $H_j=j(j+1)<d_j$。对 $f\in\mathcal F_j$，令 $q=j+1$、$h=sq\leq H_j$。由 (1)，

```math
 \psi_h(f(S)^n e')=\lambda^n[z^h](1+g(z))^n.
```

除去模长为 1 的因子 $\lambda^n$ 后，右侧是关于 $n$ 的 $q$ 次多项式。最高次项来自恰好选取 $q$ 个 $g$ 因子：

```math
 \binom nq a_s^q.
```

若 $n\geq2q$，其模至少为

```math
 \frac{n^q}{q!(2j)^q}.
```

对所有低次项 $1\leq u<q$，组成 $h$ 的有序正整数划分数至多为 $\binom{h-1}{u-1}$，每个系数乘积至多为 $j^h$。因此余项模不超过

```math
 \sum_{u=1}^{q-1}\binom nu\binom{h-1}{u-1}j^h
 \leq 2^{H_j-1}j^{H_j}n^j.                                \tag{2}
```

记

```math
 C_j=\max_{1\leq s\leq j}\|e'\|\,\|\psi_{s(j+1)}\|,
```

其中取最大值时使用本步实际选定的向量、因子和块。选整数 $N_j$ 使

```math
 N_j\geq
 \max_{1\leq s\leq j}
 q!(2j)^q\left(2^{H_j-1}j^{H_j}+2^j C_j\right),
 \qquad N_j\geq2q .
```

由 (2)、三角不等式及 $(n+1)^j\leq2^j n^j$，对每个 $f\in\mathcal F_j$ 和 $n\geq N_j$，有

```math
 \|f(S)^n\|
 \geq \frac{|\psi_h(f(S)^ne')|}{\|\psi_h\|\,\|e'\|}
 \geq (n+1)^j.                                             \tag{3}
```

这一高幂下界不要求端点正性，也不依赖因子排列。系数读出 (1) 对复系数 $f$ 同样成立。

## 4. 小幂的误差预算与塔选参

从第零层到第一层先按[实伴随塔稿第 6 节](irrational-strip.md)作一次普通构造。以下取 $j\geq1$，令 $m_j=d_jD_{j+1}$ 为新块维数，并置

```math
 B_j=\sum_{k=1}^{m_j-1}
 k\binom{N_j+k-1}{k}j^k .
```

对 $f\in\mathcal F_j$、$n<N_j$，幂级数 $f(z)^n$ 在 $S$ 与 $X=t_j\otimes I$ 处都可截断到次数 $m_j-1$，因为两算子均幂零。由

```math
 |[z^k]f(z)^n|\leq\binom{n+k-1}{k}j^k
 \leq\binom{N_j+k-1}{k}j^k
```

及两收缩子的幂差估计 $\|S^k-X^k\|\leq k\|S-X\|$，得到

```math
 \|f(S)^n-f(X)^n\|\leq B_j\epsilon_{j+1}\|R_{j+1}\|.       \tag{4}
```

先按原塔构造定理选 $\tau_{j+1}>0$，满足接近、衰减、分裂误差及已有 Reach 常数所需的全部条件。然后确定合法因子、槽数、$R_{j+1}$，计算 $N_j,B_j$，最后选

```math
 0<\epsilon_{j+1}\|R_{j+1}\|
 \leq \min\{\tau_{j+1},\,2^{-j}/B_j\}.                     \tag{5}
```

原实伴随步对每个满足 $\epsilon_{j+1}\|R_{j+1}\|\le\tau_{j+1}$ 的正连接权都给出循环幂零新块和正的 Reach 常数；该常数可随连接权变小。分裂误差仍由 $7L(t_j)\tau_{j+1}$ 控制，与 $\epsilon_{j+1}$ 无关。因此，(5) 与原来的 $(T1)$–$(T6)$ 递归选参相容。后续 $\tau$ 在本步 Reach 常数确定后选择，符合原构造的顺序。

## 5. 逐层传递与塔极限

固定 $i\geq1$、$f\in\mathcal F_i$ 及 $n\geq N_i$。从第 $i+1$ 层开始，若在第 $j$ 步有 $n\geq N_j$，式 (3) 重新给出不小于 $(n+1)^i$ 的下界；若 $n<N_j$，式 (4)–(5) 至多损失 $2^{-j}$。由于 $\mathcal F_i\subseteq\mathcal F_j$，归纳并取极限得

```math
 \|f(T)^n\|\geq(n+1)^i-\sum_{j=i+1}^{\infty}2^{-j}
 =(n+1)^i-2^{-i}.                                        \tag{6}
```

这里用到实塔放大是等距同态、$\widehat t_j\to T$ 范数收敛。因 $T$ 拟幂零，$\sigma(T)=\{0\}$；每个有限块 $t_j$ 也幂零。对固定解析芽 $f$，取一条完全包含在其收敛圆内的小圆周，围道函数演算和预解恒等式给出 $f(\widehat t_j)\to f(T)$ 的范数收敛，因而固定 $n$ 时其 $n$ 次幂也收敛。取充分大的整数 $i>r$，使 $f\in\mathcal F_i$，式 (6) 即给出超多项式增长。

## 6. 验证状态与边界

- [有理数程序](check_irrational_strip.py)与[复算记录](irrational-strip-checks.json)在七个有限模型中检查端点与伴随矩阵的恒等式，不检验上述无限选参。
- [Lean 文件](IrrationalStrip.lean)及[运行记录](irrational-strip-lean.json)中，`evaluateDelta` 与 `polynomialCoordinateReadout` 验证在给定逐幂读出条件下提取有限多项式的系数，`refreshOrDrift` 只验证有限步自然数误差预算。解析芽分层、系数余项、实数范数、连接权选取和围道传递均未形式化。
- 本证明使用文献中的实伴随步、塔构造定理和 Bang 符号选择法。当前检查未发现与这些已引用结果冲突；尚未独立核实本选参变体的原创性，也没有同行评议。
- 这条路线只覆盖经选参构造的塔。[另一条交织证明](companion-intertwiner.md)去掉了这项额外选参要求，仍须使用具体伴随步。
