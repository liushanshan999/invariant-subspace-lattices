# 解析导数的合流插值与 Jordan 块：独立审读

> AI-assisted supplementary derivation. This is not external peer review.

2026-12-13。本文在[有限格稿](../operator-powers/finite-join.md)、[可数并半格稿](../operator-powers/countable-join.md)及[解析芽局部估计](countable-join-analytic-audit.md)的假设下，核对三槽合流插值，并补出从极限算子族到 Jordan 块分类的一项额外估计。本文是手算审读，不是同行评议或完整形式验证；不以归一化幂的任何极限为前提。

## 1. 插值与阶数

第 $n$ 步取 $A=n+1,\ K=n,\ L=3p_n,\ R=L(K+1)$，以及
```math
 B=B_n=A(R+K+2),\qquad d=d_n>B_{n+1}+1,\qquad
 h\mid d\quad(1\le h\le A).
```
初层也这样取。三槽指每色首、末各一及一个内槽，所有 $L$ 个权 $u\in(0,1]$ 互异，先于本步误差参数 $\tau$ 确定。三项乘积的负 $1/N$ 次幂截断到 $d-1$ 次，照有限格稿 §3 取因子、重复和补零，其余各槽乘子绝对值仍能压到 $\tau$ 以下。首槽行、末槽列的性质不变，故该稿 (7) 的可达性仍有效。槽数 $D$ 另满足 $dD\ge 2d^2+B_{n+1}$。

令 $F=z^h\phi,\ \phi(0)=1,\ |[z^l]\phi|\le A^l$，写 $D_j q=q^{(j)}/j!$。对
```math
 B\le e\le d-1+hK,\quad r_0=(e-1)\bmod h+1,\quad
 r=r_0+hs\ (0\le s<R),\quad a=\frac{e+(d-1)r}{h}
```
有 $a\in\mathbb N,\ 1\le r\le hR,\ e-r-hj\ge 2A$ 对 $0\le j\le K$ 成立。特别地
```math
 h(a-j)=e-r-hj+dr\ge d+2A>B_{n+1}.
```
因此每阶 $D_j q\circ F$ 在零点消失到下一步所需阶数。不同 $(e,r)$ 得到不同 $a$：两 $e$ 的最大差为 $d-1+hK-B<d-1$。在单色实际长链 $W^d=\epsilon y$ 上有精确恒等式
```math
 (D_j(\epsilon^{-r}z^a))(F(W))
  =\binom aj W^{e-r-hj}y^r\phi(W)^{a-j}.
```
这里 **允许** $e-r-hj\ge d$；没有要求 $r$ 是 $h(a-j)$ 除以 $d$ 的商。用 $W\mapsto x=T^{\oplus D}, y\mapsto Z$ 代换，内槽未标权的位置为零，标权 $u$ 的位置变为
```math
 \binom aj u^r T^{e-hj}\phi(T)^{a-j}.
```
若 $e-hj\ge d$，本行该阶以上全为零。

固定 $e$，令 $a_0=(e+(d-1)r_0)/h$，则 $a=a_0+(d-1)s$。除去 $u^{r_0}$ 后，首项矩阵为
```math
  \left((u^h)^s\binom{a_0+(d-1)s}{j}\right)_{(u,j),s}.
```
对每个 $j$，二项式是 $s$ 的 $j$ 次多项式，首项系数 $(d-1)^j/j!\ne0$。逐点可逆行变换把它变成下降幂 $s(s-1)\cdots(s-j+1)$，再除以 $(u^h)^j$，就是次数小于 $R$ 的多项式在 $L$ 个互异点 $u^h$ 的前 $K+1$ 个导数值。零解对应的多项式被 $\prod_u(z-u^h)^{K+1}$ 整除，因而为零。这同时证明可逆性及节点不能相撞的原因。

依次增加 $e$，第 $j$ 行匹配次数 $e-hj$ 的系数；低于 $B$ 的目标为零，首末两端在 $B,\ldots,d-1$ 上的目标可独立给定，指定内槽的目标全为零。次数已不小于 $d$ 的行可给线性系统右端补零，不要求在截断环之外匹配已无意义的系数。最大 $e=d-1+hK$ 保证最高导数也处理到了最后。三角性来自 $\phi(0)=1$，各层只依赖有限个 $\phi$ 系数，故对固定节点、固定层有统一系数界；节点随层靠近零不影响本步有限性。

## 2. 统一误差与共同极限

用[解析芽估计 §2](countable-join-analytic-audit.md)中 $b=d,\ g=\phi$ 的 $M,C$。单项对第 $j$ 行的实际与理想误差至多
```math
 \binom aj\left((e-r-hj+2r)M^{a-j}
 +(a-j)M^{a-j-1}C\right)\tau .
```
这一步没有 $\epsilon^{-r}$ 的损失。先取 $\tau$ 控制旧色合成误差及所有行的误差，后定 $D,\epsilon$。几何扰动以 $W\oplus0$ 为基点，换用 $b=dD,\ g=F$ 的 $M,C$，实际代表 $q^0$ 的误差常数要取
```math
 T=\sup_{q^0,\,0\le j\le K}\ \sum_{a>j}
 (a-j)\binom aj |[z^a]q^0|M^{a-j-1}.
```
所有行用同一个 $1+\delta_n/2$ 归一化，同时得到每行范数至多 1、误差小于 $\delta_n$。传到最终算子时，以 $b=d_{n+1}, A=n+1$ 和实际归一化代表重算 $M,C,T$，按解析芽审读 §3 缩小后续扰动。对固定 $F$ 与有限个导数行，这给出
```math
 \|(D_j q)(F(S))-\widehat{(D_j q)(F(S_{n+1}))}\|\le 2^{-n-1}.
```
延拓非含幺，但 $a>j$ 已保证每个代表行无常数项。

从任意层 $l$ 的目标单位球取 $U_l$，以后以 $F=z$ 和相同的两端 $U_n$ 反复提升，其他导数行取零。所得 $U_{n+1}$ 与 $\Delta(U_n,U_n)$ 之差至多 $\delta_n$。后二者在旧空间上的比较对伴随也成立，因为 $\Delta(U_n,U_n)J=JU_n$ 及其伴随版本。故 $\widehat U_n$ 在各固定旧空间上强星柯西，一致有界，强星极限为压缩 $B$。记所有这种 $B$ 的集合为 $\mathscr B$。每个 $B$ 保持所有 $M_I$：固定 $x\in M_{I,t}$，则 $U_nx\in M_{I,n}$ 对 $n\ge t,l$ 成立。

给定一个 $B$、固定 $F$ 和行号 $j_0$，在每个充分晚的层 $n$ **仅替换最后一步**，让 $j_0$ 行以 $U_n,U_n$ 为目标，其余行取零。由两次逼近和尾界，$j_0$ 行距 $\widehat U_{n+1}$ 至多 $2\delta_n+2^{-n-1}$，其他所控行在范数下趋零。故对任意 $m$ 及 $0\le j_0<m$，超对角为恒等的 Jordan 块 $J_m(F(S))$ 的多项式强星闭包包含 $N_m^{j_0}\otimes B$，其中 $N_m$ 是上移矩阵。若 $f=c+\lambda F$，对 $q$ 作替换 $\lambda^{j_0}q((z-c)/\lambda)$，结论逐行仍成立。

## 3. 局部分离：检测一个向量，同时压低整个理想

单凭正次轨道稠密不能直接分开 Jordan 块的各坐标。例如对两层，若 $(x,y)$ 在不变空间中，先从 $(By,0)$ 得 $y$ 落在第一轴的已知空间，并未说明 $x$ 也落在那里。如下补一条相对估计；它只须缩小可数稿 (2) 的第一项，且不需要从闭空间投影出闭空间。

**奇层检验。** 在可数稿 (7) 的条件上增加指定理想 $I$ 及 $y\perp M_{I,k}$，只允许目标 $U$ 在 $I\cap F_k$ 的颜色上恒零。此时 $V_k^+y$ 正交于 $M_{I,k-1}$，因为旧空间的末槽副本完全包含在 $M_{I,k}$ 中。选 $B$ 为 $V_k^-x$ 的代数支撑；由 (7) 有匹配色，且该色必在 $I$ 之外。因此有限格稿 (7) 仍给出严格正的最大实配对。有限层只有有限种 $I\cap F_k$，在相应紧集上取统一正下界 $\mu_k\le1$，空集无需约束。令
```math
 \delta_j=2^{-j-6}\min\big(\{1\}\cup\{\mu_k:k\le j,\ k\text{ 奇}\}\big).
```

**未来几何预算。** 对偶数新层 $j+1$，在可数稿 (2) 中另要求
```math
 \sum_\lambda r_\lambda\|X_\lambda\|^2\le\delta_j^2.
```
在选该步的相似变换时 $\mu_k$ 对 $k\le j$ 均已确定，故可整体缩小 $X_\lambda$，然后再选 $\eta_\lambda$。若 $z=(u,r)\in M_{I,j+1}$，按旧槽和新增正交空间分解，则
```math
 \operatorname{dist}(u,M_{I,j}^{D})\le\delta_j\|r\|.
```
事实上对旧槽中任意消去 $M_{I,j}^{D}$ 的单位泛函 $g$，直接用可数稿的首缺修正（这里 $g$ 不必形如 $fJ^*$）；修正项在新增空间的范数至多 $\delta_j$，所以 $|g(u)|\le\delta_j\|r\|$。奇数新层没有新增空间，距离为零。令 $\|U\|,\|V\|\le1$，两者在 $M_{I,j}$ 上的限制范数都不超过 $b$。把 $u$ 拆成到 $M_{I,j}^{D}$ 的正交投影及余项，则对单位 $z$ 有
```math
 \|\Delta(U,V)z\|\le b+\delta_j.
```
因此每合并一层或等端延续一层，实际目标在对应理想上的限制范数至多增加 $2\delta_j$。

**局部分离结论。** 设 $x\notin M_I,\ \|x\|=1$。按可数稿 §5 固定非空有限见证集 $E\subset P\setminus I$。若 $w\in M_I^\perp$ 是单位向量且对每个 $i\in E$ 都不正交于 $M_{\downarrow i}$，则对所有充分大的奇数 $k$，存在 $B_k\in\mathscr B$ 满足
```math
 \operatorname{Re}\langle B_kx,w\rangle\ge\mu_k/3,\qquad
 \|B_k|_{M_I}\|\le 2\sum_{j\ge k}\delta_j
                 \le 2^{-k-4}\mu_k.                                      \tag{1}
```
证明：可数稿 (8)–(9) 及有限格稿的均方估计给出对任意 $l>k$ 至少一半的好分支。各分支退回的 $P_lw$ 仍正交于 $M_{I,k}$：每次单槽取值的伴随都把 $M_{I,j-1}$ 映入 $M_{I,j}$。依奇层检验在好分支选取目标，其余分支取零，全部都消去 $M_{I,k}$。合并至第 $l$ 层得到 $U_l$，并等端延续到无穷，得 $B_k$。上述几何估计沿每个节点取最大值，给出 (1) 的第二式，先在每个 $M_{I,t}$ 上取强极限，再用稠密性。第一式来自
```math
 \operatorname{Re}\langle B_kx,w\rangle
 \ge \mu_k/2-\sum_{j\ge k}\delta_j-\|x-P_lx\|-\|w-P_lw\|.
```
其中合并的误差至多 $\sum_{k\le j<l}\delta_j$，等端延续在 $K_l$ 上的误差至多 $\sum_{j\ge l}\delta_j$。固定 $k$ 后取 $l$ 令两尾之和小于 $\mu_k/12$，即得 (1)。并不要求 $\inf_k\mu_k>0$。

特别地，若 $Y$ 是 $\mathscr B$ 的共同闭不变空间，令 $I=\{i:M_{\downarrow i}\subseteq Y\}$。若 $M_I\subsetneq Y$，可在 $Y$ 中取这样的 $x$，并在 $Y^\perp$ 中避开对应有限个真子空间选 $w$。这与 (1) 矛盾，故 $\operatorname{Lat}\mathscr B=\{M_I\}$。

## 4. Jordan 块：从末坐标向前倒推

令 $Y\subseteq H^m$ 是 $N_m^j\otimes B$ 对全部 $0\le j<m,\ B\in\mathscr B$ 的共同闭不变空间。记
```math
 M=\{v:(v,0,\ldots,0)\in Y\}.
```
由 $j=0$ 可知 $M$ 是共同闭不变空间，故 $M=M_I$。下面证明任意 $x=(x_1,\ldots,x_m)\in Y$ 的全部坐标都在 $M$。

按 $a=m,m-1,\ldots,1$ 倒推。假设 $x_{a+1},\ldots,x_m\in M$，却有 $x_a\notin M$；整体缩放使 $\|x_a\|=1$。为 $x_a$ 选 (1) 的有限见证集 $E$。所有 $Y^\perp$ 向量的第一坐标构成线性空间，其正交补正是 $M$，所以它在 $M^\perp$ 中稠密。对每个 $i\in E$，这线性空间不可能全部正交于 $M_{\downarrow i}$，否则 $M_{\downarrow i}\subseteq M$。有限个真线性子空间不能覆盖它，故存在 $W=(w_1,\ldots,w_m)\in Y^\perp$，使 $w_1$ 同时检测 $E$，整体缩放使 $\|w_1\|=1$。选定 $W$ 后再令 $k$ 增大。

对 (1) 的 $B_k$，不变性给出
```math
 0=\operatorname{Re}\langle(N_m^{a-1}\otimes B_k)x,W\rangle
 \ge\mu_k\left(\tfrac13-2^{-k-4}
       \sum_{i=a+1}^m\|x_i\|\|w_{i-a+1}\|\right).
```
对充分大的 $k$ 矛盾。这一步只用 $W$ 有限范数，不需要其余坐标一致小或第一坐标投影为闭映射。故 $Y\subseteq M^m$，从每个元素减去单独的第一坐标得
```math
 Y=M\oplus Y',\qquad Y'=\{v:(0,v)\in Y\}\subseteq M^{m-1}.
```
对 $0\le j<m-1$，将 $N_m^j\otimes B$ 作用于 $(0,v)$，再减去第一坐标，就知 $Y'$ 对 $N_{m-1}^j\otimes B$ 不变。归纳得到
```math
 Y=M_{I_1}\oplus\cdots\oplus M_{I_m},\qquad I_1\supseteq\cdots\supseteq I_m .
```
反过来，所有这种空间都在 $J_m(f(S))$ 下不变。由第 2 节多项式强星逼近，它的全部闭不变空间恰为上述列表。若改为 $f(S)$ 在 $M_C/M_A$ 上的诱导算子，在 $M_C^m$ 中取闭原像，应用刚得到的分类，各个理想必属于区间 $[A,C]$，再取商即可。这里包括 $A=C$ 时的零空间。无需证明非含幺轨道与含幺轨道的闭包相同。

**适用限制。** 本论证没有证明任意传递算子都满足同一分类。三槽插值的权重可以每层任意接近零，条件是先固定它们、保持同层正且互异，再选更小的 $\tau$ 等参数。若另行添加普通幂的弱衰减条件，还要独立证明这些条件与塔的选参兼容。

## 5. 额外推论：先作 Jordan 块再取解析函数，及变系数上三角

第 4 节给出的 $J_m(f(S))$ 与 $f(J_m(S))$ 一般不同，后者也满足完全相同的分类。更一般地，设 $T=I_m\otimes f(S)+D$，其中 $D$ 严格上三角，每个上三角元为 $g_{ab}(S)$，$g_{ab}$ 是任意解析芽，且紧邻主对角线的 $g_{a,a+1}$ 均非零（作为芽，不要求常数项非零）。$f$ 仍须非常数。

首先，每个非零解析芽 $g(S)$ 在任意不变区间商上都单射。确实，写 $g=z^h u$ 且 $u(0)\ne0$，则 $u(S)^{-1}$ 也保持原格。若 $S$ 的区间商有非零核，核中任取一条直线，其原像给出原格的一维间隙，矛盾。特别地，$x\notin M_I$ 蕴含 $g(S)x\notin M_I$。

因 $D^m=0$ 且 $D$ 与 $I_m\otimes f(S)$ 交换，多项式展开和第 2 节的独立导数逼近给出：任意闭 $T$-不变空间也对每个 $D^j(I_m\otimes B)$ 不变。这里 $B$ 是 $S$ 的多项式强极限（第 2 节取 $F=z$），故与全部 $g_{ab}(S)$ 交换。重复第 4 节倒推，$D^{a-1}x$ 的首项为
```math
   \left(\prod_{i=1}^{a-1}g_{i,i+1}(S)\right)x_a
       +\sum_{b>a}(D^{a-1})_{1b}x_b .
```
若 $x_a\notin M$，第一项在 $M$ 外；其余各项及其余各坐标均在 $M$ 内。用 (1) 检测第一项得到同样矛盾。剥掉第一坐标后，把 $D$ 换成其右下角主块，归纳完全相同。反向包含由每个算子元保格及嵌套性直接成立。取 $g_{ab}=f^{(b-a)}/(b-a)!$ 即得所述 $f(J_m(S))$ 情形，首超对角非零因为 $f$ 非常数。
