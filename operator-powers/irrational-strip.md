# 实伴随塔的无理旋转：一条避开开带的轨道

2026-12-14（北京时间） · 候选证明，AI 辅助推导，未经同行评议。下文的“塔”按 [BCNR, §5](https://arxiv.org/pdf/2612.15738v1#page=20) 定义，有限步采用 [B, §3](https://arxiv.org/pdf/2612.11974v1#page=10) 的实伴随矩阵。

**后续结果。** [交织证明](companion-intertwiner.md)对从某层起均采用所引实伴随步的塔，允许所有合法因子顺序、实循环向量和正连接权。它从 (T1)–(T4) 推出尾部 (T5)，再得到每个合格解析芽的幂范数超多项式增长。下文保留两条早期证明，特别是定理 B 的精确压缩恒等式。

## 1. 原问题与结论

复 Hilbert 空间上的算子 $A$ 满足 $(R_m)$，指每个 $x\ne0$ 的轨道 $\{A^n x:n\ge0\}$ 都遇到每个非空的 $m$ 个实开半空间的交。半空间具有形式 $\operatorname{Re}\langle v,y\rangle>c$，其中 $y\ne0,\ c\in\mathbb R$。[BCNR, §6.a，命题 6.4 后](https://arxiv.org/pdf/2612.15738v1#page=25) 考虑满足 (T6) 的实塔极限 $T$、实数 $w\ne0$ 和 $A=\lambda(I+wT)$。当 $|\lambda|=1$ 且 $\lambda$ 不是单位根时，作者知道 $(R_1)$ 成立、$(R_3)$ 失败，问 $(R_2)$ 如何。

**定理 A（传递循环向量）。** 设实塔满足 (T1)–(T6)，从某层起每步采用 [B, (3.1)–(3.5)](https://arxiv.org/pdf/2612.11974v1#page=11) 的实伴随构造，连接权 $\epsilon>0$，并把该步得到的循环向量 $[e]_0$ 用作下一步的循环向量。不对满足 (3.1) 的因子再加排列或分组要求。则对每个实数 $w\ne0$ 和每个 $|\lambda|=1$，存在 $x,y\ne0$ 满足
```math
 \inf_{n\ge0}|\operatorname{Re}\langle A^n x,y\rangle|>0,
 \qquad
 \lim_{n\to\infty}\frac{|\operatorname{Re}\langle A^n x,y\rangle|}{(n+1)^r}
 =+\infty\quad(r>0).                                             \tag{1}
```
特别地，$(R_2)$ 失败。对每个给定的实循环幂零初始块 $\|t_0\|<1$，这样的塔存在。

**定理 B（指定中间坐标）。** 还可在每步另行选择实二次因子，使得对任何实循环向量的逐层选择都有
```math
 \|p(T)\|\ge \|p(t_j)\| \qquad (p\in\mathbb C[z],\ j\ge0).          \tag{2}
```
此时对任意非常数解析芽 $f$ 满足 $|f(0)|=1$，取 $A=f(T)$ 也有 (1)。这包括 $w$ 为非零复数的情形。

两个结论给出原问题的反例族，即上述实塔假设并不蕴含 $(R_2)$。本稿没有判定是否另有满足 $(R_2)$ 的实塔，也不要求一对 $x,y$ 同时适用于所有参数。对于非实 $\lambda,\ |\lambda|=1$ 和实 $w\ne0$，$(R_1)$ 由 [BCNR, Theorem C 与 Lemma 6.1](https://arxiv.org/pdf/2612.15738v1#page=23) 给出，不是本稿的贡献。

## 2. 从算子范数到一条轨道

下面用 Bang 的符号选择法，有限版本见 [Ball, Lemma 3，页 4–5](https://arxiv.org/pdf/math/9201218v1#page=4)。在实 Hilbert 空间取单位向量列 $h_n$ 和正数列 $a_n$，其中 $\sum_n a_n<\infty$。在所有符号列中最大化
$\|u\|,\ u=\sum_n\sigma_na_n h_n$。由于级数对符号列一致收敛且符号空间紧，最大值存在。翻转第 $n$ 个符号，得到
```math
 0\le\|u\|^2-\|u-2\sigma_na_nh_n\|^2
 =4a_n(\sigma_n(u,h_n)-a_n),
 \qquad |(u,h_n)|\ge a_n.
```

令 $B_n\ne0$ 为同一复 Hilbert 空间上的有界算子，取实内积 $(x,y)=\operatorname{Re}\langle x,y\rangle$。选单位向量 $v_n$ 使 $\|B_n^*v_n\|\ge\|B_n\|/2$。先对 $B_n^*v_n/\|B_n^*v_n\|$ 作符号选择，得到单个 $x$ 使 $\|B_nx\|\ge a_n\|B_n\|/2$。再对 $B_nx/\|B_nx\|$ 作同样选择，得到单个 $y$ 使
```math
 |\operatorname{Re}\langle B_nx,y\rangle|\ge a_n^2\|B_n\|/2
 \quad(n\ge0).                                                   \tag{3}
```
因此 $\sum_n\|B_n\|^{-1/2}<\infty$ 就能得到一致的正下界。若 $\|A^n\|/(n+1)^r\to\infty$ 对每个 $r>0$ 成立，取 $B_n=A^n,\ a_n=(n+1)^{-2}$ 即得 (1)：尾部趋于无穷，有限前缀每项严格正。取 $\delta>0$ 小于 (1) 的下确界，轨道避开
```math
 \{v:\operatorname{Re}\langle v,y\rangle>-\delta\}
 \cap\{v:\operatorname{Re}\langle v,-y\rangle>-\delta\}.
```
该交含零。这里存在一个 $x$ 已足够；[BCNR, Proposition 6.4(b)](https://arxiv.org/pdf/2612.15738v1#page=24) 在更强的逆谱半径假设下对每个非零 $x$ 得到一个开带。

## 3. 有限步与两个端点

记旧块为 $t$，维数为 $d$，循环向量为实向量 $e$。取 $0<\tau\le1-\|t\|$，置 $\kappa=\tau/2,\ D=2\nu+2,\ \nu\ge d$。沿用 [B, Lemma 3.1] 的条件
```math
 q_l(z)=1-\alpha_l z+\beta_l z^2,\quad
 |\alpha_l|\le\tau,\quad 0\le\beta_l\le\kappa^2,\qquad
 (1-z^2)\prod_{l=1}^\nu q_l(z)\equiv1\pmod{z^d}.                 \tag{4}
```
在 $K^D$ 上写 $[v]_j=\iota_jv$，$X=t\otimes I_D$。[B, (3.2)] 的算子 $Y$ 为
```math
 (Yv)_0=-tv_0,\quad (Yv)_{D-1}=\kappa v_{D-2}+tv_{D-1},
 \qquad
 \begin{cases}
 (Yv)_{2l-1}=\kappa v_{2l-2}-(\beta_l/\kappa)t^2v_{2l},\\
 (Yv)_{2l}=\kappa v_{2l-1}+\alpha_ltv_{2l}.
 \end{cases}
```
二者交换。对 $b=1+2l,\ 0\le l\le\nu$，令
```math
 F_b=(Y+X)\prod_{h=1}^l(Y^2-\alpha_hXY+\beta_hX^2),\qquad
 f_b(z)=(1+z)\prod_{h=1}^l q_h(z).
```
则 $F_b$ 的像仅支持在编号至少 $b$ 的坐标上。事实上 $Y+X$ 消去第零槽，后续每次在尚未消去的首对坐标上使用 [B, (3.3)] 的二次恒等式；后面的坐标不会回流到更早的整对坐标。另一方面，$Y$ 每次最多前进一槽，且前进系数为 $\kappa$。故
```math
 F_b[e]_0=\kappa^b[e]_b,\qquad
 F_b=\sum_{u=0}^b [z^u]f_b(z)\,X^uY^{b-u}.                       \tag{5}
```
再在 $b=D-1$ 时乘以 $Y-X$，末槽也被消去；由 (4) 及 $X^d=0$ 得 $Y^D=0$。

设 $g_{ij}=X^iY^j[e]_0,\ 0\le i<d,\ 0\le j<D$。由第 $j$ 槽分量为 $\kappa^jt^ie$ 且更高槽为零知这是一组基。按 [B, Lemma 2.4]，令 $R g_{d-1,j}=g_{0,j+1}$，其他基向量上为零，越界为零。取 $\epsilon>0,\ \epsilon\|R\|\le\tau$，令 $S=X+\epsilon R,\ e'=[e]_0$。有
```math
 S^{i+dj}e'=\epsilon^jg_{ij},\quad S^d=\epsilon Y,\quad S^{dD}=0.
                                                                    \tag{6}
```
特别地 $S$ 是实循环幂零块。等式 (5) 在末端给出
```math
 [t^i e]_{D-1}
 =\kappa^{1-D}\sum_{u=0}^{d-1-i}g_{i+u,D-1-u},                   \tag{7}
```
因为 $(1-z)f_{D-1}(z)\equiv1\pmod{z^d}$，故所用系数全为 1。

## 4. 端点保正与定理 A

令 $s\in\{-1,1\}$。以 $(st)^ie$ 为基，把系数都是非负实数的向量称为正向量；称在每个基向量上取非负实值的复线性泛函为正泛函。这与 Hilbert 空间的正算子概念无关。新块用基 $(sS)^j e'$ 作同样约定。令 $E_{-1}=\iota_0,\ E_1=\iota_{D-1}$。若 $d$ 为偶数，对任意旧正向量 $u$ 与正泛函 $\phi$，写 $E=E_s$，则

1. $Eu,\ \phi E^*$ 在新块中仍为正，范数分别不变；
2. 对每个 $k\ge0$，有
```math
    \phi E^*(sS)^k Eu\ \ge\ \phi(st)^k u.                          \tag{8}
```

**负号。** $E(-t)^i e=(-S)^i e'$，而由 (6) 及第零槽上 $Y$ 的作用，
```math
 E^*(-S)^{i+dj}e'=(-1)^{dj}\epsilon^j(-t)^{i+j}e
                 =\epsilon^j(-t)^{i+j}e.
```
故向量与泛函均保持正性。取 $u=(-t)^i e$，当 $k+i<d$ 时 (8) 取等号，否则右端为零而左端非负。

**正号。** 由 (6)–(7)，$E t^i e$ 是新链基向量的非负组合；又
```math
 E^* S^{i+dj}e'=\mathbf 1_{j=D-1}\epsilon^j\kappa^j t^ie.
```
所以泛函也保持正性。在 (7) 中，仅取 $u=0$ 的求和项，作用 $S^k$ 后读出末槽，恰得 $t^{i+k}e$，包括 $i+k\ge d$ 时的零值。其余项在 $\phi E^*$ 下贡献非负。这证明 (8)。两种情形的等范性都来自 $E^*E=I$ 及 $E$ 等距。

从传递循环向量的任一充分晚层 $j$ 开始。因每步 $D$ 为偶数，此后所有维数都为偶数。固定 $0\le h<d_j$，在该层取 $u=e_j$，$\phi$ 为基 $(s t_j)^i e_j$ 的第 $h$ 个坐标泛函。对固定 $n$，把 (8) 乘以 $\binom nk |w|^k$ 并求和，其中 $s=\operatorname{sgn} w$。逐层将 $u,\phi$ 替换为 $Eu,\phi E^*$，得到对每个 $l\ge j$
```math
 \|(I+wt_l)^n\|\ge
 \frac{\binom nh |w|^h}{\|e_j\|\,\|\phi\|}.                        \tag{9}
```
这些向量不必沿塔本身的等距嵌入相容：传递到极限的只是范数下界。由 [BCNR, (5.1)] 的等距放大和范数收敛，先固定 $n$ 令 $l\to\infty$，(9) 对 $T$ 成立。给定 $r>0$，选 $h>r$ 再选 $d_j>h$，此时分母是与 $n$ 无关的有限常数。故 $\|A^n\|/(n+1)^r\to\infty$，由 §2 得 (1)。

**假设的边界。** 在二维取 $f,tf$ 为一条链，改以 $e=f+c\,tf,\ c<0$ 构造新步。旧测试为 $u=f,\ \phi(f)=0,\ \phi(stf)=1$。首槽负号时 $E^*(-S)E e=-te,\ E^*(-S)E(-te)=\epsilon(-te)$；末槽正号时 $E^*SE e=te+\epsilon e,\ E^*SE(te)=0$。两情形都有 $\phi E^*(sS)E f=1+c\epsilon<1$。这说明随意重选循环向量会破坏 (8) 的直接迭代，不能由此推出 $(R_2)$ 成立。

## 5. 把两端的抵消分开

以下构造证明定理 B。取 $r=2/\tau$，选择正偶数 $m\ge \sum_{j=1}^{d-1}r^j$，并写
```math
 P(z)=\sum_{j=0}^{d-1}a_jz^j,\qquad
 a_0=1,\quad a_j=\frac1{mj}\prod_{k=1}^{j-1}(1+1/(mk)).
```
这是 $(1-z)^{-1/m}$ 的截断。因 $a_j\le1/m$（$j\ge1$），在 $|z|<r$ 有 $|P(z)-1|<1$。从而
```math
 Q_L(z)=P(-z)^m,\quad Q_R(z)=P(z)^m,\qquad
 (1+z)Q_L(z)\equiv(1-z)Q_R(z)\equiv1\pmod{z^d}.                 \tag{10}
```
把每个非实根与共轭根配对，实根则和同一根的另一个副本配对，后者由 $m$ 为偶数保证。根的倒数 $w$ 满足 $|w|\le\kappa$，故每对给出因子 $1-2\operatorname{Re}(w)z+|w|^2z^2$，满足 (4) 的界。两组中间插入一个 $(\alpha,\beta)=(0,0)$ 的因子；需要时在右组后补若干个 1 使 $\nu\ge d$。这也包括 $d=1$ 的空乘积。

设左组有 $l$ 对，置 $b=1+2l$，即新插入的那一对的第一个槽，记 $E=\iota_b$。(5)、(10) 和 $X^d=0$ 给出**算子恒等式** $F_b=Y^b$。故
```math
 Y^b[e]_0=\kappa^b[e]_b,\qquad
 E^*g_{ij}=\mathbf1_{j=b}\kappa^b t^ie.                         \tag{11}
```
当 $j<b$ 时走不到第 $b$ 槽；到达后再作用一次 $Y$ 就会离开。因插入对的后向项为零，编号 $>b$ 的槽之和对 $Y$ 不变，故以后都不能回来。右组负责保证全局幂零；(11) 只用左组和空槽。

由 (11)，$Et^ie=\kappa^{-b}g_{i,b}$。在这条链上施加 $S^k$，若 $i+k<d$，就到 $g_{i+k,b}$；否则列号已经大于 $b$，或已越过链尾。再用 (11) 并遍历基可得
```math
 E^* S^k E=t^k\quad(k\ge0),\qquad E^*p(S)E=p(t).                \tag{12}
```
这里不需要 $S$ 保持第 $b$ 槽，且 $e$ 可以是任意实循环向量。逐步应用 (12) 给出 $\|p(t_j)\|\le\|p(t_l)\|$（$l\ge j$）。固定 $p$ 再令 $l\to\infty$，由等距放大和范数收敛得到 (2)。对每个矩阵值多项式同理，只需用 $I_a\otimes E$ 作压缩。

## 6. 选参和极限

下面核对两条路线均能嵌入 [BCNR, Definition 5.1 与 Lemma 5.4](https://arxiv.org/pdf/2612.15738v1#page=20)。令 $L(t)$ 为零常数、零一次项且次数小于 $d$ 的多项式 $p$ 在 $\|p(t)\|\le1$ 下的 $\sum_i i|[z^i]p|$ 的上确界与 1 的较大值。链基的独立性保证它有限。取 $0<\sigma<1-\|t_0\|$，置 $\tau_0=\sigma$。完成第 $j$ 层后，用以下有限组正上界选择 $\tau_{j+1}>0$：
```math
 \tau_{j+1}\le \tau_j/2,\qquad
 2d_j\tau_{j+1}\le2^{-j d_j},\qquad
 \tau_{j+1}\le \exp(-2j\, d_j^2),\qquad
 7L(t_j)\tau_{j+1}\le 2^{-j-3}\min_{1\le i\le j}\mu_i.           \tag{13}
```
最后一条只在 $j\ge1$ 时使用。于是 $\|t_j\|+\tau_{j+1}\le\|t_0\|+\sigma<1$。此时才按 (4) 或 §5 确定因子、槽数与 $R$，选 $\epsilon>0$ 使 $\epsilon\|R\|\le\tau_{j+1}$。定理 A 从第一个块就可用 $e_{j+1}=[e_j]_0$；定理 B 无此限制。

[B, Proposition 3.2 的证明](https://arxiv.org/pdf/2612.11974v1#page=12)对这些选择仍给出 (T2)、(T3)。具体地，$Y^d$ 的首行块和末列块为零，故 $S^{d^2}$ 也如此；这和 $dD\ge2d^2+2d$ 正是链上位置及紧性论证所需的条件，得到 $\mu_{j+1}>0$。再用 $\|Y-X(E_+-E_-)\|\le2\tau_{j+1}$（此处 $E_\pm$ 为两端正交投影）及 $(Y^2\pm SY)/2$ 逼近 $X^2 E_\pm$，得分裂误差 $\Gamma_{j+1}=7L(t_j)\tau_{j+1}$。这些估计只依赖 (4)，与因子排序无关。由 (13)，对每个 $i\ge1$，$\sum_{k>i}\Gamma_k\le\mu_i\sum_{k>i}2^{-k-2}\le\mu_i/4$，另有 $2L(t_j)\tau_{j+1}\le\Gamma_{j+1}$。其余 (T1)、(T5)、(T6) 直接由选参成立。

特别地，在塔的实际嵌入 $v\mapsto([v]_0+[v]_{D-1})/\sqrt2$ 下，把每个 $t_j$ 在后续层重复放大为 $\widehat t_j$，放大保持范数、乘法和单位。于是 $\|T-\widehat t_j\|\le2\tau_{j+1}$，且
```math
 \|T^{d_j}\|\le2d_j\tau_{j+1}\le2^{-jd_j}.
```
故 $r(T)=0$。这里用于读出系数的槽与塔嵌入是两种不同的映射；(9)、(12) 都在有限维内先取范数。按 [BCNR, Theorem 5.2](https://arxiv.org/pdf/2612.15738v1#page=20)，此 $T$ 没有非平凡闭不变子空间。此项是引用结果。

## 7. 非常数解析芽及结论的量词

对定理 B 的塔，$f(T)^n$ 由 $f(z)^n$ 的 Taylor 级数在 $T$ 处给出，因谱半径为零而绝对范数收敛。对每个固定 $n,j$，用 Taylor 截断代入 (2) 再取极限：
```math
 \|f(T)^n\|\ge\|f(t_j)^n\|.
```
设 $f(z)=\lambda(1+g(z))$，$|\lambda|=1$，$g(z)=a z^s+O(z^{s+1})$，$s\ge1,\ a\ne0$。对任意正整数 $h$ 选 $d_j>sh$。在链基中由第 $sh$ 个坐标泛函 $\phi$ 读出
```math
 \lambda^{-n}\phi(f(t_j)^ne_j)
 =\binom nh a^h+\sum_{u=0}^{h-1}\binom nu [z^{sh}]g(z)^u.
```
这是首项为 $a^hn^h/h!$ 的多项式；除以固定的 $\|\phi\|\|e_j\|$ 后取模，给出充分大 $n$ 的 $c_h n^h$ 下界。令 $h>r$，应用 (3)，定理 B 得证。

同一对 $x,y$ 可处理**任意预先指定的可数多个**合格算子 $A_j$：对全部 $(j,n)$ 用 (3)，权重取 $2^{-j}(n+1)^{-2}$，每个 $j$ 单独取开带宽度。相反，即使固定 $B=I+wT$ 和 $x,y$，也不能让 (1) 同时适用于所有无理旋转。记 $c_n=\langle B^nx,y\rangle$，内积对第一变量线性。对任意 $k,N\ge1$，
```math
 \bigcup_{n\ge N}\{\theta:|\operatorname{Re}(e^{in\theta}c_n)|<1/k\}
```
是开稠集：当 $c_n\ne0$ 时实部的相邻零点相距 $\pi/n$，为零时整圆都合格。用 Baire 定理取可数交并排除所有有理转角，余下的角度使下确界为零。这不妨碍对每个给定的转角分别选择 $x,y$。

## 8. 核验范围

[有理数程序](check_irrational_strip.py)与[复算记录](irrational-strip-checks.json)在七个有限模型中核对 18,136 个前缀过滤条件、912 列幂恒等式、577 次中间槽压缩和 21,412 个端点矩阵元素。保持总乘积但对调两组中的因子，两个模型都检出了错误回流；二维更换循环向量后，两个符号的端点不等式均失效。这里的有理数因子只需满足对应同余和系数界，未用数值求根代替 §5 的存在证明。

[Lean 源码](IrrationalStrip.lean)与[运行记录](irrational-strip-lean.json)检查链迭代、离开后保持不可见、(12) 在链向量上的逐幂读出以及有限线性组合。具体取 $u_i=t^ie,\ v_i=S^iEe$，不可见子空间为所有 $j>b$ 的 $g_{a,j}$ 的线性张成。Lean 将这些链和读出条件作为假设，未形式化 (11)、幂范数增长、塔极限、符号选择或主结论。
