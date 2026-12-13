# 同路首末配对：加权区间模型的独立复核

> AI-assisted supplementary derivation. This is not external peer review.

2026-12-13。核对[加权区间模型](../operator-powers/lp-join.md) §7 向序连续的精确 $(L^1,L^\infty)$ 插值 Banach 函数空间 $X$ 的推广。以下用复线性泛函，$\langle x,y\rangle=\int xy$，$X^*=X'$ 按积分表示。这里的序连续指范数序连续。前提是[合流稿](../operator-powers/join-analytic.md) §§2–6 的有限提升和链上分离成立；以下只核对新出现的分析与量词问题。

**结论。** 配对法可行。需要同时使用三条事实：首缺修正可在两个端点上实现为同一个线性映射；两向量随机退槽必须共用同一列符号；合并产生的误差须先合成为根层的算子误差，再在 $X,X'$ 上配对。不能从 $L^1$ 小误差直接推出变动的两个向量的配对误差小，亦不能假设 $P_n y\to y$ 于 $X'$。

## 1. 端点和几何

为在选取紧性常数前就确定每层的绝对质量，可让初层占 $1/2$，第 $r\ge1$ 次扩张恰好新增 $2^{-r-1}$。每个内部槽按旧质量向量的某个正倍数给质量，几何列和补齐的坐标各取同一正质量；新增总质量在这些槽和新坐标间分配即可。首末槽各占原质量的一半。这避免在选好 $\delta_n$ 后再按事先未知的总长度改变检验中的配对和 $L^1$ 范数。

以下 $K_n$ 是有限层函数， $P_n$ 在已生区间上取逐格均值、在其余区间上为零。范数
```math
 \|U\|_*=\max(\|U\|_{1\to1},\|U\|_{\infty\to\infty})
```
一律用函数值坐标和实际质量，矩阵作用在全层。有限层映射先接定义域的 $P_n$，再把值域包含进全空间，即可用精确插值转移端点界。若只给出某颜色子空间上的两端界，不能直接对它插值；须先按旧层合成映射及其逆在两个端点上的界还原全层矩阵。复制算子先在 $L^1$ 上延拓。对 $h\in L^\infty$，$\widehat U P_l h$ 在 $L^\infty$ 上一致受界且在 $L^1$ 上收敛；取几乎处处收敛子列，故极限继承相同的 $L^\infty$ 界。无需 $L^\infty$ 中的稠密性。

在 $X$ 上 $P_n$ 收缩并强趋于恒等：先对有界函数用 $L^1$ 收敛、任一子列可再取几乎处处收敛子列、序连续范数的支配收敛，再按截断逼近任一 $X$ 函数。后一步支配收敛可对误差绝对值的尾上确界使用序连续性。对 $y\in X'\subset L^1$，由 $\langle P_n x,y\rangle=\langle x,P_n y\rangle$ 得 $\|P_n y\|_{X'}\le\|y\|_{X'}$，且 $\|y-P_n y\|_1\to0$。有限层对偶坐标取函数 $P_n y$ 的值，故配对仍含格子的质量。

**闭包的交公式。** 写 $M_{I,Y}$ 为相同有限层理想空间在 $Y$ 中的闭包。要从 $v\in X\setminus M_{I,X}$ 推出 $d_1(v,M_{I,1})>0$，必须先证明
```math
                        M_{I,X}=X\cap M_{I,1}.                       \tag{A}
```
对第 $j$ 层的每一组[关系列](../operator-powers/countable-join.md) $\lambda=(i,C)$，若 $C\not\subset I$，设首个缺失位置为 $s$，在该组的第 $1,\ldots,s-1$ 份坐标分别令 $H_{I,j}=-R_j X_\lambda$（各份按相同坐标识别）。其余坐标、旧槽和整组选中时均为零；各组贡献相加。由加权稿 (2) 的两端界，
```math
 \|H_{I,j}\|_*\le\beta_j,\qquad T_{I,j}=R_j+H_{I,j},\qquad T_{I,j}J_j=1.
```
整组选中时 $i\in I$，故 $R_j X_\lambda$ 的值落在旧理想；首缺时第 $s$ 列以外的各列经修正均归零，包含 $s=1$ 和单列情形。旧色、补齐坐标也满足要求。因此 $T_{I,j}M_{I,j}\subset M_{I,j-1}$。

固定 $n$，令 $Q^{(l)}_{I,n}=T_{I,n+1}\cdots T_{I,l}P_l$，$Q^{(n)}_{I,n}=P_n$。因 $R_{l+1}P_{l+1}=P_l$，
```math
 \|Q^{(l+1)}_{I,n}-Q^{(l)}_{I,n}\|_*
 \le \beta_{l+1}\prod_{n<j\le l}(1+\beta_j).
```
此处全空间两端的极限相容，记为 $Q_{I,n}$。望远镜求和、再精确插值得
```math
 \|Q_{I,n}-P_n\|_{X\to X}\le b_n:=\prod_{j>n}(1+\beta_j)-1\to0,
 \qquad\|Q_{I,n}-P_n\|_{1\to1}\le b_n .
```
它固定 $K_n$，并将每个有限层的理想送进 $M_{I,n}$，故 $Q_{I,n}M_{I,1}\subset M_{I,n}$。对 $v\in X\cap M_{I,1}$，有 $Q_{I,n}v\to v$ 于 $X$，证明 (A) 的非显然方向。还得到 $M_{I,X}\cap K_n=M_{I,n}$，以及对 $Y=X,L^1$，
```math
 d_Y(P_n v,M_{I,n})\le b_n\|v\|_Y\qquad(v\in M_{I,Y}).               \tag{B}
```

偶数新层的列求和只需在 $L^\infty$ 端使用：若 $z\in M_{\downarrow\bigvee B,n-1}$，存在 $z'\in A_{B,n}$ 满足 $\|z-z'\|_\infty\le\beta_n\|z\|_\infty$。从 $L^\infty\hookrightarrow X$ 及固定有限层向量的逐次逼近，即得单色并在对应主理想中稠密、有限闭并公式。这里无须把 $X$ 限制在某颜色上后对斜投影或相似矩阵的逆另行插值。

## 2. 随机分支上的端槽交换

设 $l\ge k$，对第 $l,l-1,\ldots,k+1$ 层用同一串独立等概率符号 $\omega$ 同时退回原、对偶向量，退槽算子记作 $B_\omega:K_l\to K_k$。$l=k$ 时它是恒等。第 $k$ 层再指定取首或末，令
```math
 D_\omega^-=V_k^- B_\omega,\qquad D_\omega^+=V_k^+B_\omega .
```
在函数值坐标下全部只取槽，不乘系数。对 $u\in K_l$ 逐层求平均有
```math
 \mathbb E\|B_\omega u\|_1\le\|u\|_1,\qquad
 \mathbb E\|D_\omega^\pm u\|_1\le2\|u\|_1 .
```
第一式可能严格，因为内部槽和额外坐标被舍弃。对 $g\in L^1$，$D_\omega^\pm P_{k-1}g=P_{k-1}g$，故
```math
 \mathbb E\|D_\omega^\pm P_l g-P_{k-1}g\|_1
 \le2\|g-P_{k-1}g\|_1.                                                \tag{C}
```

每个 $K_{k-1}$ 格子 $A$ 在第 $l$ 层有等质量后代 $A_{-,\omega},A_{+,\omega}$，质量分别为 $|A|\,2^{-(l-k+1)}$。令 $\pi$ 交换所有同一 $A,\omega$ 的首末后代，其余区域固定，记首后代之并为 $G_-$。则对 $u,v\in K_l$，按格子求和恰得
```math
 \mathbb E\int |D_\omega^-u|\,|D_\omega^+v|
        =2\int_{G_-}|u|\,|v\circ\pi|
        \le2\|u\|_X\|v\|_{X'}.                                      \tag{D}
```
等质量区间间用平移互换，故 $\pi$ 是保测度的对合；复合映射在两个端点等距，精确插值和对合性给出 $X$ 等距，由换元对 $X'$ 也等距。公式中的 $2$ 来自只平均了 $l-k$ 个符号，而首末已指定。取 $u=P_l(x-P_{k-1}x),v=P_l y$ 即为所问误差估计。

实际判 Jordan 块时，直接取固定的 $z\in K_s,\ s<k$，在 (D) 中取 $u=P_l(x-z),v=P_l y$，再用 (C) 以及 $\langle z,P_{k-1}y\rangle=\langle z,y\rangle$，可得
```math
 \mathbb E\big|\langle D_\omega^-P_lx,D_\omega^+P_ly\rangle
                  -\langle x,y\rangle\big|
 \le 3\|x-z\|_X\|y\|_{X'}+2\|z\|_\infty\|y-P_{k-1}y\|_1 .           \tag{E}
```
其中系数 $3=2+1$，后一项 $1$ 是把 $\langle z,y\rangle$ 换回 $\langle x,y\rangle$。先固定 $z$，再取 $k$，上界对所有 $l\ge k$ 一致。这里不能随 $k$ 直接令 $z=P_{k-1}x$ 后以 $L^1$ 收敛断言第二项趋零。

## 3. 紧检验和好分支比例

有限份直和记作 $X_m=\ell^1_m(X)$，对偶为 $\ell^\infty_m(X')$。对原向量 $x$ 和对偶 $y$ 分别缩放一次，使
```math
 \|x\|_{X_m},\ \|y\|_{X_m^*},\ \sum_b\|x_b\|_1,\ \sum_a\|y_a\|_1
 \quad\text{均不超过 }1.
```
后续的正距离和非零配对都在这一缩放后定义。令 $u=B_\omega P_lx,\ v=B_\omega P_ly$，各坐标共用一条分支。分别由 Markov 不等式，$\sum_b\|u_b\|_1>8$、$\sum_a\|v_a\|_1>8$ 的概率各至多 $1/8$。以下在第 $k$ 层对 $u,v$ 取这两个和都不超过 $8$ 的紧集；标量情形 $m=1$。固定有限层各格子质量均正，故这确为有限维紧集。

**标量检验。** 另要求
```math
 \min_{B\subseteq F_{k-1}}\max\left\{
 d_1(V_k^-u,A_{B,k-1}),\,
 \sup_{h\in A_{B,k-1},\,\|h\|_\infty\le1}|\langle h,V_k^+v\rangle|
 \right\}\ge1/k .
```
这是闭条件。取 $B$ 为首槽向量的代数颜色支撑，必有同一颜色上的非零输入与非零输出泛函。故由上游链尾分离，对 $(\mathcal W_k)_1$ 在 $\|\cdot\|_*$ 下取实配对最大值，在检验集上有正下界 $\mu_k$。

现设闭子空间 $N$ 对共同极限族不变，令 $I_0=\{i:M_{\downarrow i,X}\subseteq N\}$。由有限闭并公式它是理想且 $M_{I_0,X}\subseteq N$。若包含严格，选 $x\in N\setminus M_{I_0,X}$；由 (A)，$a=d_1(x,M_{I_0,1})>0$。取 $t$ 使 $E=F_t\setminus I_0$ 非空且 $\|x-P_tx\|_1+2b_t<a/2$。若 $I\cap E=\varnothing$，则 $M_{I,t}\subseteq M_{I_0,t}$，由 (B) 得 $d_1(x,M_{I,1})\ge a/2$：否则取距 $x$ 小于 $a/2$ 的 $h\in M_{I,1}$，有 $\|h\|_1<2$，从而
```math
 a\le\|x-P_tx\|_1+\|x-h\|_1+2b_t<a.
```
由 Hahn–Banach 及有限个真子空间不能覆盖复向量空间，在 $N^\perp\subseteq X'$ 中选同一个 $y$，使其在每个 $M_{\downarrow i,X}$ 上非零，$i\in E$。选固定有限层向量 $z_i\in M_{\downarrow i,s}$，满足 $\|z_i\|_\infty=1,\ |\langle z_i,y\rangle|\ge c>0$。

取充分大奇数 $k$ 使 $k-2\ge s$。由 (C) 及三角不等式，
```math
 \mathbb E\|V_k^-u-x\|_1\le3\|x-P_{k-1}x\|_1,\qquad
 \mathbb E\|V_k^+v-P_{k-1}y\|_1\le2\|y-P_{k-1}y\|_1 .
```
要求两项误差分别小于 $a/4,c/4$，取 $k$ 充分大即可使两项失败概率各至多 $1/8$，对所有 $l\ge k$ 一致。后一项同时控制全部 $z_i$，无须按 $\#E$ 放大概率。联合两个范数界，至少半数分支满足全部条件。对每个 $B$ 令 $I=\downarrow\bigvee B$。若 $I$ 避开 $E$，则距离项至少为 $a/4$；否则取 $i\in E\cap I$，按上节列相消找 $z'\in A_{B,k-1}$，$\|z'-z_i\|_\infty\le\beta_{k-1}$。因 $\|V_k^+v\|_1\le16$，限制范数至少为
```math
                     \frac{3c/4-16\beta_{k-1}}{1+\beta_{k-1}} .
```
先前的 $a,c$ 均固定，故可同时要求这两个下界均大于 $1/k$。

**Jordan 检验。** 对 $m\le k+1$ 另要求
```math
 \max_{a\le b}|\langle V_k^-u_b,V_k^+v_a\rangle|\ge1/k .
```
同样是紧条件；按合流稿 §6 的整数代价隔离，取 $t=0,\ldots,m-1$ 和 $U\in(\mathcal W_k)_1$ 的最大实配对即有统一的正下界 $\nu_{k,m}$。两类空检验集均可把下界置为 $1$。这些常数只用已造好的矩阵、颜色和质量，独立于以后选取的 $X,x,y$。

当 $N\subset X_m$ 不被某个 $E_{ab}\otimes1,\ a\le b$ 保持时，取 $x\in N,\ y\in N^\perp$，归一后使 $\theta=|\langle x_b,y_a\rangle|>0$。在 (E) 中先固定 $z$ 令第一项小于 $\theta/32$，再取奇数 $k$ 使第二项小于 $\theta/32$，且 $m\le k+1,\ 1/k<\theta/2$。由 Markov，配对误差达到 $\theta/2$ 的概率小于 $1/8$。加上两项范数例外，至少 $5/8$ 的分支通过检验，统一于 $l\ge k$。不需对所有 $a,b$ 同时作概率估计。

## 4. 合并和极限的误差

在函数值配对下，任意 $u,v\in K_{j+1}$ 上有
```math
 \langle\Delta(U_-,U_+)u,v\rangle
 =\tfrac12\sum_{\sigma=\pm}\langle U_\sigma V_{j+1}^{\sigma}u,V_{j+1}^{\sigma}v\rangle.
```
这一层合并没有使用第 $k$ 层检验中指定的相反符号。把每个好分支选出的目标放在所选 $t$ 族，其余族及坏分支置零。对固定 $t$ 先逐层做**精确** $\Delta$ 拼接，所得根部矩阵记作 $D_{t,l}$。按上式求平均，根部各族实配对之和至少为 $\nu_{k,m}/2$。标量情形仅 $t=0$，相应为 $\mu_k/2$。

再从同一叶层目标出发用合流提升逐层实际合并，根部得 $U_{t,l}$。因 $\Delta$ 的两端算子范数是两块范数的最大值，归纳给出
```math
 \|U_{t,l}-D_{t,l}\|_*\le\sum_{j=k}^{l-1}\delta_j.
```
此式直接在根部插值。**不可**先把每个节点的误差与仅知 $L^1$ 有界的分支向量和分支泛函配对。由上游等端延续得到压缩 $C_t$，在 $K_l$ 上距 $U_{t,l}$ 的 $X$ 算子范数至多 $\sum_{j\ge l}\delta_j$。根部配对用 $P_l y$ 恰等于用 $y$，因为 $D_{t,l}P_l x_b\in K_l$。故
```math
 \operatorname{Re}\left\langle\sum_{t=0}^{m-1}(N_m^t\otimes C_t)x,y\right\rangle
 \ge\frac{\nu_{k,m}}2-m\sum_{j\ge k}\delta_j
                 -m\|x-P_l^{\oplus m}x\|_{X_m}.
```
此处 $N_m^t$ 是收缩，且 $\|x\|_{X_m},\|y\|_{X_m^*}\le1$。标量界用 $m=1,\ \mu_k$ 代入。按合流稿 §4 的预算，选定 $k$ 后第二项不超过 $\nu_{k,m}/64$（标量为 $\mu_k/64$）；这时才选 $l$ 使最后一项也小于相应下界的 $1/4$。好分支对任意这样的 $l$ 均足够多，不要求 $\nu_{k,m}$ 或 $\mu_k$ 随 $k$ 有统一正下界。对偶没有截断尾项。

标量结论排除额外共同闭不变空间。Jordan 结论迫使所有 $E_{ab}\otimes1,\ a\le b$ 保持 $N$：若 $N$ 对 $J_m(f(S))$ 不变，则由上游多项式强极限也对每个 $N_m^t\otimes C_t$ 不变，与正配对矛盾。对角矩阵单位给出各轴闭交的直和，标量结论确定各轴理想，其余矩阵单位给出嵌套。反向包含由块作用直接检查。若需要超不变性，(B) 在 $X$ 上给出加权稿 §8 的同一距离界，有限份 $\ell^1$ 直和的距离逐轴相加，故其全不连通性和指数路径论证仍适用。

以上只复核对手稿的推广，不构成上游构造的形式化验证或优先权判断。
