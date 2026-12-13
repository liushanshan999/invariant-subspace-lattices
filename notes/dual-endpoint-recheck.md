# $L^\infty$ 弱星端点短证明：独立复核

> AI-assisted supplementary derivation. This is not external peer review.

日期：2026-12-13。候选手证，沿用[加权单位区间模型](../operator-powers/lp-join.md) §7 和[合流插值](../operator-powers/join-analytic.md) §§2–4。相交式无需对最小原子质量增加尾预算。进一步收紧几何参数后，通过**直接使用有限层多项式**，可证明所列弱星闭不变空间对任意有界交换子超不变。此处并未分类全部范数闭不变空间。

## 1. 必须先固定闭包的定义

令 $A_I=\bigcup_nM_{I,n}$，其中有限层空间均按函数值嵌入同一有限测度区间。定义
```math
 M_{I,1}=\overline{A_I}^{\,L^1},\qquad
 M_{I,\infty}^{w^*}=\overline{A_I}^{\,\sigma(L^\infty,L^1)}.
 \tag{A}
```
不把 $\overline{A_I}^{\,\|\cdot\|_\infty}$ 与 $M_{I,\infty}^{w^*}$ 混称。后者是与“弱星闭不变格”相符的对象；有限层阶梯函数在 $L^\infty$ 中不范数稠密。

## 2. 同一首缺延拓给出 $L^\infty$ 距离估计

固定 $n,I$，取任意有限层泛函 $g_n\in K_n^*$，消去 $M_{I,n}$，并以 $L^1$ 对偶范数归一化为 1。这里有限层函数值坐标上的对偶范数正是相应的加权 $\ell^1$ 范数。按 `lp-join.md` §2 的首缺坐标规则逐层延拓
```math
 g_m=g_{m-1}R_m+c_m .
```
设有限层质量对角阵为 $H$，双线性配对为 $y^tHx$，从质量 $H_1$ 到 $H_2$ 的矩阵 $X$ 取 $X^\dagger=H_1^{-1}X^tH_2$。于是 $R^\dagger=J,\ J^\dagger=R$：旧区的两端质量各半，内部和新生区取零。旧槽所用密度 $g=Jg_{m-1}$ 在每个首缺位置前的新坐标上添 $-X_\lambda^\dagger g$，其余置零，得到修正 $c_m$。这里 $X_\lambda$ 的目标按包含映入全体旧槽；矩阵在下式的质量均取相应的源和目标质量。对 $r=1,\infty$，以 $r'$ 表示共轭指数，有限维对偶公式给出
```math
 \|c_m\|_r\le \sum_\lambda r_\lambda\|X_\lambda\|_{r'\to r'}\|g\|_r
 \le\beta_m\|g_{m-1}\|_r.
```
若一整组列都在 $I$ 中，旧色也在 $I$，故该组无需修正。否则首缺以前相邻项逐列相消；唯一可能未消去的是首缺列，不属于 $I$。因此同一 $g_m$ 同时满足
```math
 \|g_m\|_{L^1}\le \prod_{n<j\le m}(1+\beta_j),\qquad
 \|g_m\|_{L^\infty}\le \|g_n\|_{L^\infty}
                      \prod_{n<j\le m}(1+\beta_j),
```
并且在第 $n$ 层上与 $g_n$ 一致。嵌入即函数自身，故相邻两层的差正是 $c_m$，其两个范数各自可和。令 $b_n=\prod_{j>n}(1+\beta_j)-1$，极限密度 $F$ 同时属于 $L^1\cap L^\infty$，湮灭 $M_{I,1}$，并满足
```math
                    \|F-g_nP_n\|_{L^1}\le b_n.                    \tag{B}
```
其中 $P_n$ 是加权条件期望（有限分区外为零的版本）。$F\in L^\infty$ 保证它对 $L^1$ 连续，故从湮灭 $A_I$ 推出湮灭其 $L^1$ 闭包；$F\in L^1$ 又使它是 $L^\infty$ 上的弱星连续泛函。不能只说“有限维延拓有界”而省去两个端点范数下的同一递推和收敛。

对 $z\in M_{I,1}\cap L^\infty$，用有限维 Hahn–Banach 距离公式对所有这样的单位 $g_n$ 取上确界。因 $F(z)=0$，(B) 给出
```math
 \operatorname{dist}_\infty(P_nz,M_{I,n})\le b_n\|z\|_\infty .
 \tag{C}
```
这正是把 $p=\infty$ 输入向量范围扩展到 $M_{I,1}\cap L^\infty$ 的所需尾界；不需要比较 $b_n$ 与最小原子质量。上一份审计提出的 $b_n/\mu_n\to0$ 条件，在此路线下是多余的。

## 3. 相交式 $M_{I,\infty}^{w^*}=L^\infty\cap M_{I,1}$

正向包含：$M_{I,1}\cap L^\infty$ 是弱星闭的。确实 $M_{I,1}$ 是 $L^1$ 闭子空间，若 $h\in (M_{I,1})^\perp\subset L^\infty$，有限测度保证 $h\in L^1$，故
```math
M_{I,1}\cap L^\infty
=\{z\in L^\infty:\langle z,h\rangle=0\ \forall h\in(M_{I,1})^\perp\}
```
是 $\sigma(L^\infty,L^1)$ 闭集。它含 $A_I$，故含 $M_{I,\infty}^{w^*}$。

反向包含：取 $z\in M_{I,1}\cap L^\infty$，以及任意 $w\in L^1$ 湮灭 $A_I$。则 $P_nw$ 湮灭 $M_{I,n}$。令 $a_n\in M_{I,n}$ 满足
```math
\|P_nz-a_n\|_\infty\le b_n\|z\|_\infty+\varepsilon_n,\qquad
\varepsilon_n\downarrow0 .
```
条件期望对积分配对自伴，且在 $L^1,L^\infty$ 上均收缩，所以
```math
\begin{aligned}
|\langle z,w\rangle|
&\le |\langle P_nz,P_nw\rangle|
      +|\langle (1-P_n)z,(1-P_n)w\rangle|\\
&=|\langle P_nz-a_n,P_nw\rangle|
      +|\langle (1-P_n)z,(1-P_n)w\rangle|\\
&\le (b_n\|z\|_\infty+\varepsilon_n)\|w\|_1
      +2\|z\|_\infty\|w-P_nw\|_1\longrightarrow0 .
\end{aligned}
```
故 $z$ 湮灭 $A_I$ 的全部 $L^1$ 湮灭子，属于其弱星闭包。这里用 (C) 而非以 $L^1$ 误差直接配 $w$；后一种配对没有合法的连续性界。

同一延拓还给出精确有限层交：若 $z\in K_n\cap M_{I,\infty}^{w^*}$ 且 $z\notin M_{I,n}$，有限层分离给一个 $g_n$；其 $F\in L^1$ 湮灭 $A_I$，而 $z$ 在其弱星闭包中，矛盾。因此 $M_{I,\infty}^{w^*}\cap K_n=M_{I,n}$。

## 4. 弱星闭共同不变空间的单轴分类

假设以下构造接口都在 $L^\infty$ 算子范数下成立：复制扩张有弱星连续预伴随；误差预算对全部 $1\le p\le\infty$ 可和；首缺延拓与 (C) 成立；有限层分支均值和测试紧性在 $(p,q)=(\infty,1)$ 有效。

令 $N$ 是 $L^\infty$ 中的弱星闭公共不变空间，设
```math
 I_0=\{i:M_{\downarrow i,\infty}^{w^*}\subseteq N\}.
```
有限闭并公式由有限列估计逐层提升到弱星闭包，故 $I_0$ 是理想，且 $M_{I_0,\infty}^{w^*}\subseteq N$。若严格包含，取 $v\in N\setminus M_{I_0,\infty}^{w^*}$。弱星分离给 $h\in L^1$ 湮灭 $M_{I_0,\infty}^{w^*}$ 而 $\langle v,h\rangle\ne0$。选有限层 $t$ 使
```math
 x_t=P_tv,\quad h_t=P_th,\quad |\langle x_t,h_t\rangle|>c>0.
```
令 $E=F_t\setminus I_0$，必要时增大 $t$ 确保它非空。$h_t$ 湮灭 $M_{I_0,t}$。若 $B\subset F_k$ 生成的理想 $I$ 避开 $E$，则 $M_{I,t}\subseteq M_{I_0,t}$。对 $u\in A_{B,k}$ 用 (C) 于 $u\in M_{I,1}\cap L^\infty$，得
```math
\operatorname{dist}_\infty(P_tu,M_{I,t})\le b_t\|u\|_\infty .
```
因此 $h_t$ 对 $P_tu$ 的值至多为 $\|h_t\|_1b_t\|u\|_\infty$。先固定 $t,h_t$，令 $b_t$ 足够小；对测试中的 $\|u\|_\infty\le8+\epsilon$，这给避开 $E$ 的统一第一项下界。这里使用的是测试向量退槽后在第 $t$ 层的投影，并不要求整个 $P_ku$ 接近 $v$ 于 $L^\infty$ 范数。

若 $I$ 遇到 $E$，对每个 $i\in E$，由 $M_{\downarrow i,\infty}^{w^*}\nsubseteq N$ 选一个有限层 $z_i\in A_{\downarrow i}\setminus N$，再用 $N$ 的弱星闭性选预对偶 $w\in L^1$ 湮灭 $N$，使所有有限多个 $\langle z_i,w\rangle\ne0$（对分离泛函作一般线性组合即可）。归一化 $z_i$ 后，有限性给共同 $c'>0$。取高层有限向量 $x=P_l v$ 与 $y=P_lw$ 作分支检验。

输入一侧只要求分支向量在固定低层 $t$ 的投影接近 $P_tv$。把各低层坐标值看成有界复鞅，二阶均方尾差对所有 $l\ge k$ 一致趋零；强制最后一个符号只产生固定的有限因子。故高概率分支上 $\|P_t(V_\infty^-x)-P_tv\|_\infty$ 很小，且 $\|V_\infty^-x\|_\infty\le\|v\|_\infty$。对偶一侧取 $w\in L^1$：条件期望 $P_kw\to w$ 于 $L^1$，有限多个 $z_i$ 的配对误差由 $\|z_i\|_\infty\|P_kw-w\|_1$ 控制；指定末槽及整个对偶向量的 $L^1$ 范数损失可用 Markov 界控制。这样对每个测试 $B$，避开 $E$ 时第一项有下界，遇到 $E$ 时对偶限制范数有下界，复用 (5) 的有限维紧性。

## 5. 加权复制、预伴随与有限层配对

各槽质量为 $c_jH$，故 $(c_jH)^{-1}U^t(c_jH)=U^\dagger$。复制与加权转置交换，$\rho(U)^\dagger=\rho(U^\dagger)$；后者同样与嵌入、回缩相容：$\rho(U^\dagger)J=JU^\dagger,\ R\rho(U^\dagger)=U^\dagger R$。因此在稠密的阶梯函数上复制 $U^\dagger$，按范数延拓成 $L^1$ 上的 $\widehat{U^\dagger}$，范数恰为 $\|U\|_{\infty\to\infty}$。定义 $\widehat U=(\widehat{U^\dagger})^*$。它弱星连续，并与每个更晚有限层上的函数值矩阵相符，逐层比较配对即得。对 $l$ 层矩阵有
```math
 P_l\widehat U=U P_l,\quad \widehat U P_l=U P_l,\quad
 |\langle\widehat U v,w\rangle-\langle U P_lv,P_lw\rangle|
 \le\|U\|_\infty\|v\|_\infty\|w-P_lw\|_1. \tag{D}
```
前式先在有限层检查，再用阶梯函数的弱星稠密性。这也证明了复制的乘法相容性。对同一矩阵在有限 $p$ 上的复制像，用 $P_nv\to v$ 在 $L^p$ 中收敛及在 $L^\infty$ 中弱星收敛，对任一阶梯函数比较积分，得其与 $\widehat Uv$ 相同。

由合流稿 (3) 采用全指数范数，$\|\widehat S_{n+1}-\widehat S_n\|_\infty\le\gamma_{n+1}$ 可和；预伴随的算子范数差相同。故极限满足 $S_\infty=S_{\infty,*}^*$，与各有限指数的函数值作用相容。$S_{\infty,*}$ 一般不是 $S_1$。合流稿 (8) 的多项式及导数误差仍成立，所有 $Y_I:=M_{I,\infty}^{w^*}$ 由 §3 与 $S_1$ 的保格性得到不变性。

若另用等端延续，须区分 $\Delta(U,U)$ 和 $\rho(U)$，它们在内部槽上不同。实际上 $\Delta(U,U)^\dagger J=JU^\dagger$，故每一对相邻预伴随在固定旧层上误差至多 $\delta_j$，由稠密性给出预伴随强收敛；与 $P_lw$ 配对时误差至多 $\sum_{j\ge l}\delta_j\|w\|_1$，剩余用 $\|w-P_lw\|_1$。无需也不应声称等端延续在全空间算子范数下收敛。以下改用更短的有限层方法。

## 6. 同一多项式既检测一个向量又压低整个理想

固定理想 $I$、单位向量 $v\notin Y_I$，以及按 §4 选定的有限见证 $E$ 和单位 $w\in L^1$ 消去 $Y_I$、检测每个 $i\in E$ 的一个固定有限层向量。此时 §4 不需要预先给定 $N$，直接以 $I$ 代 $I_0$，有限层见证由精确交取得。所有充分大的奇数 $k$ 均有 §4 的好分支。

**先加两条参数要求。** 在奇层的有限维检验 (5) 中加上 $y$ 消去 $M_{I,k}$，并只用在所有 $I\cap F_k$ 颜色上为零的目标。因末槽副本属于 $M_{I,k}$，末槽泛函也消去 $M_{I,k-1}$；取第一向量的颜色支撑作 $B$，匹配色必在 $I$ 外。可达性照旧，所有可能的截面只有有限种，可将相应正下界纳入 $\mu_k$。$P_lw$ 退槽后仍消去每个旧层的相应理想，因为每个端槽单独放入旧理想仍属新理想。故至少一半分支有这样的目标，坏分支取零。令 $\delta_j$ 照合流稿 §4 取，但含上述新下界，写 $d'_k=\sum_{j\ge k}\delta_j\le2^{-k-6}\mu_k$。对偶数新层 $j+1$，将加权稿 (2) 的第一条上界再取与 $\delta_j$ 的较小者。此时 $\mu_k\ (k\le j)$ 已知，仍可先缩小同构再选列系数，不牵涉循环选参。

**限制范数。** 若 $z\in M_{I,j+1}$ 为单位向量，其旧槽部分 $u$ 到 $M_{I,j}^D$ 的距离至多 $\delta_j$：§2 的首缺修正可用于任意消去旧槽理想的单位泛函。取近点 $u_0$；在有限维可取误差不超过 $\delta_j$，故 $\|u_0\|\le1+\delta_j$。若两端目标整体为压缩，在旧理想上的限制范数均至多 $b\le1$，则
```math
 \|\Delta(U,V)z\|_\infty\le b(1+\delta_j)+\delta_j\le b+2\delta_j.
```
对全槽复制 $\rho(U)$ 同样成立。合并时再损失 $\delta_j$，故从限制为零开始，先合并到 $l$，再作任意多步普通复制，限制范数均至多 $3d'_k$。对任一 $z\in Y_I$ 的单位向量，由 (C) 有 $a_n\in M_{I,n}$ 满足 $\|a_n-P_nz\|_\infty\le b_n$，故 $a_n\to z$ 弱星且 $\limsup\|a_n\|_\infty\le1$。复制弱星连续，范数球弱星闭，故 $\|\widehat U_l|_{Y_I}\|\le3d'_k$。

**最后一次合并。** 固定非常数芽 $f=c+\lambda F$，$F$ 归一化，$A=f(S_\infty)$。固定 $0\le t<m$。从 $k$ 合并到 $l-1$ 用 $F=z$ 和第零行；从 $l-1$ 合并到 $l$ 才用实际归一芽 $F$，第 $t$ 行给定两个子目标，其他行均指定零。$l$ 足够大时属合流稿的函数类且 $m\le l$。记最后的实际主行矩阵为 $U_l$。对合流稿中归一化后的多项式 $q^0_l$，令 $q_l(z)=\lambda^t q^0_l((z-c)/\lambda)$，$q^{[r]}=q^{(r)}/r!$。由合流稿 (3)、(8)，
```math
 \|q_l^{[t]}(A)-\widehat U_l\|\le2^{-l},\qquad
 \|q_l^{[r]}(A)\|\le |\lambda|^{t-r}(\delta_{l-1}+2^{-l})\quad(0\le r<m,\ r\ne t).
```
沿二叉树逐层用首末平均恒等式，合并的总误差至多 $\sum_{k\le j<l}\delta_j$：在每个节点按该节点两个输入范数的乘积计，原向量取槽不增加最大范数，对偶的 $L^1$ 范数按概率平均不增加。于是由 (D)，
```math
 \operatorname{Re}\langle q_l^{[t]}(A)v,w\rangle\ge
 \mu_k/2-d'_k-2^{-l}-\|w-P_lw\|_1.
```
外加限制范数界，即对每一充分大奇数 $k$，存在依赖 $k$ 的一列多项式满足
```math
 \liminf_l\operatorname{Re}\langle q_l^{[t]}(A)v,w\rangle\ge\mu_k/3,
 \quad\limsup_l\|q_l^{[t]}(A)|_{Y_I}\|\le3d'_k,
 \quad\|q_l^{[r]}(A)\|\to0\quad(r\ne t,\ 0\le r<m). \tag{E}
```
必须先固定 $k$ 再令 $l\to\infty$，最后才比较 $d'_k/\mu_k$。

## 7. 弱星闭格、全部有界交换子与 Jordan 块

**单轴。** §4 中若 $N$ 是 $A$ 的弱星闭不变空间且严格含 $Y_{I_0}$，取其单位 $v\notin Y_{I_0}$ 和检测 $E$ 的 $w\in N_\perp$。以 $t=0,m=1$ 用 (E)，与 $q_l(A)v\in N$ 矛盾。故弱星闭不变空间恰为 $Y_I$。

**任意有界交换子。** 若 $B\in\{A\}'$、$x\in Y_I$ 但 $Bx\notin Y_I$，取 $v=Bx/\|Bx\|$ 和消去 $Y_I$ 且检测 $E$ 的单位 $w$。对 $t=0,m=1$ 用 (E)，由 $q_l(A)Bx=Bq_l(A)x$ 得
```math
 \mu_k\|Bx\|/3\le3d'_k\|B\|\|x\|.
```
令 $k$ 沿奇数趋于无穷即矛盾。没有将 $B$ 移过任何弱星极限。

**交换子方程。** 若 $[A,B]=C$ 且 $[A,C]=0$，则 $C=0$。否则取 $Cx\ne0$，用 $I=\{0\},v=Cx/\|Cx\|,t=1,m=2$ 的 (E)。固定一个大 $k$，一边 $\|q_l(A)\|\to0$，另一边 $q_l'(A)Cx$ 有正配对下界，这和 $[q_l(A),B]=q_l'(A)C$ 矛盾。这个结论仅依赖零理想的检测，不用限制范数预算。

若 $R$ 与 $J_m(A)$ 交换，则 $[A,R_{ab}]=R_{a,b-1}-R_{a+1,b}$，越界项为零。按 $b-a$ 从小到大归纳，右侧各项均由前一条对角线给出而与 $A$ 交换，故上段证明右侧为零。于是 $R$ 为上三角 Toeplitz 矩阵，各块与 $A$ 交换，反向显然。每一块都保持各 $Y_I$，因此每个嵌套直和均对全部有界交换子超不变。并未由此断言 $\{f(S_\infty)\}'=\{S_\infty\}'$。
