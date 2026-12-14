# 任意非平凡有限格作为一个拟幂零算子的全部闭不变子空间

2026 年 12 月 14 日修订　·　[英文论文](../output/pdf/finite-lattice-realization.pdf)　·　[Lean 主定理](JoinTheorem.lean)　·　[命题与假设审计](join-limit-audit.md)　·　[完整核验记录](join-cycle-lean.json)

[Tomar 的问题 8.4](https://aixiv.online/pdf/2612.04107#page=17)先问五元菱形 $M_3$ 能否实现，再问一般有限格。这里给出同一个构造，循环幂零扩张与两端平均借鉴了 [Anthropic 的原稿](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex)，下文直接证明所用的性质。文献范围见[文献记录](gap-literature.md)，学术优先权尚未确认。

**定理。** 设 $L$ 是至少含两个元素的有限格。存在复 Hilbert 空间 $H=\ell^2(\mathbb N,\mathbb C)$ 上的有界线性算子 $S$，满足
```math
  \|S\|<1,\qquad r(S)=0,\qquad
  \operatorname{Lat}S=\{M_a:a\in L\},\qquad
  M_a\subseteq M_b\ \Longleftrightarrow\ a\le b .
```
每个 $a<b$ 都有 $\dim(M_b/M_a)=\infty$。这里 $\operatorname{Lat}$ 只计闭线性不变子空间。单元素格不可能在非零空间上出现。

特别地，取 $L=M_3$，除零空间和全空间外恰有三个闭不变子空间。它们互不包含，两两交零，任意两个的代数和在 $H$ 中稠密。这里的并指代数和的闭包。

`JoinTheorem.explicit` 直接写出算子、全部闭不变子空间、序同构与商空间。`JoinTheorem.five` 逐项列出菱形，`JoinTheorem.exact_scope` 给出一般有限格可实现的充要条件。证明中需要的无限递归由 [JoinAdvance.path](JoinAdvance.lean) 构造，再由 [JoinRealize.assemble](JoinRealize.lean) 实现于同一个 $H$。这些数据不作为主定理的前提。

## 1. 组织方式

记 $I=L\setminus\{0\},\ p=|I|,\ B=2p$。把每个 $i\in I$ 称为一种颜色，包括最大元。第 $n$ 层由以下数据组成：
```math
 K_n=\mathop{\dot\sum}_{i\in I} A_{i,n},\qquad
 \dim A_{i,n}=d_n>B,\qquad
 M_{a,n}=\sum_{i\le a}A_{i,n}.
```
点号只表示有限维代数直和，未要求正交。每一色用从 $K_n$ 继承的 Hilbert 范数。严格压缩 $S_n$ 保持每一色，限制 $T_{i,n}$ 是单个幂零 Jordan 链（链基不必正交）。初层取正交直和，$d_0=B+2$，各链均为标准幂零移位的 $1/8$ 倍。

每一步 $n\to n+1$ 先取 $D$ 个正交的 $K_n$ 副本，再视情况加一个正交空间 $R$：
```math
 K_{n+1}=K_n^D\oplus R,\quad
 Jv=([v]_0+[v]_{D-1})/\sqrt2,\quad
 \rho(U)=U^{\oplus D}\oplus0_R .
```
其中 $[v]_j$ 表示只在第 $j$ 槽放入 $v$，且 $D\ge2$。奇数新层取 $R=0$，负责检验配对；偶数新层添加几何关系。始终有 $A_{i,n}^D\subseteq A_{i,n+1}$。经 $J$ 识别，各层及每色递增。§6 将这些层等距嵌入 $H$，并使其并稠密。记 $M_a=\overline{\bigcup_n M_{a,n}}$。所有复制和端点读取都在**正交槽坐标**上进行。

记 $t_n=1/(n+1),\ w_n=2-t_n,\ \beta_n=(w_{n+1}-w_n)/2$。于是 $1\le w_n<2$，且 $w_n(1+\beta_n)\le w_{n+1}$。以下先说明每步的空间与算子构造，再给出贯穿整条序列的选参。

有限层中 $M_{b,n}+M_{c,n}$ 常严格小于 $M_{b\vee c,n}$。证明的第一步是让这些缺失的并关系恰好在闭包中出现。第二步是让任意额外不变空间的向量与湮灭它的泛函之间，出现一次不可能的多项式配对。

## 2. 在极限里实现并，且不产生意外包含

在偶数新层 $m=n+1$，记 $K'=K_n^D,\ A'_i=A_{i,n}^D,\ M'_a=M_{a,n}^D$。对**全部** $h=(i,b,c)\in I^3$，在 $R$ 中安排两份 $d_nD$ 维欧氏空间 $E_h,F_h$，所有这些副本互相正交。识别每一对的坐标。若 $i\le b\vee c$，称这一行为活动行，取可逆 $X_h:E_h\to A'_i$；其他行取 $X_h=0$。选择 $\eta_h>0$，使
```math
 \sum_h\|X_h\|\le\beta_n,\qquad
 \eta_h\|X_h^{-1}\|\le t_n\quad\text{（仅活动行）}.       \tag{1}
```
把以下两个子空间分别加入颜色 $b,c$，即使 $b=c$ 也照做：
```math
  U_h(x)=(X_hx,x,0),\qquad V_h(x)=(0,x,\eta_h x)
       \quad\text{在 }K'\oplus E_h\oplus F_h .                     \tag{2}
```
保留全部旧色。合成映射为
```math
  (z,u,v)\longmapsto \big(z+\sum_h X_hu_h,\ u+v,\ (\eta_h v_h)_h\big).
```
从右至左依次恢复 $v,u,z$，故得到整个空间的代数直和。每色恰好接收 $p^2$ 列 $U$ 和 $p^2$ 列 $V$，从而 $d_m=(1+2p^2)d_nD$，不需补块。菱形有四种颜色，几何步骤将复制后的每色维数再放大 33 倍。

**闭并。** 在活动行对 $y\in A'_i$ 取 $x=X_h^{-1}y$，则
```math
  \|U_h(x)-V_h(x)-(y,0,0)\|=\eta_h\|X_h^{-1}y\|\le t_n\|y\|.
                                                                    \tag{3}
```
固定旧层 $j$ 和 $x\in A_{i,j}$。若 $i\le b\vee c$，可在每个奇数 $n\ge j$ 将 $x$ 经 $J$ 嵌入 $A'_i$ 并应用 (3)。令 $n$ 趋于无穷，得 $A_{i,j}\subseteq\overline{M_b+M_c}$。反向包含由 $b,c\le b\vee c$ 得到。因此
```math
 \overline{M_b+M_c}=M_{b\vee c},\qquad
 \overline{\bigcup_n A_{b,n}}=M_b\quad (b\ne0).                       \tag{4}
```
第二式专用 $c=b$：此时 (2) 两项都属于同一纯色。零元参与的并由定义成立。

**分离。** 对每个 $a$ 单独构造回缩。用实际的正交坐标 $(z,u,v)$ 定义
```math
  D_a(z,u,v)=z-\sum_{h=(i,b,c):\,b\le a,\ c\not\le a}X_hu_h.
```
它固定 $K'$，由 (1) 知 $\|D_a\|\le 1+\beta_n$。它把 $M_{a,m}$ 送入 $M'_a$：如果只选中 $U_h$，修正项恰好抵消；只选中 $V_h$，原来的 $K'$ 分量就是零；两列都选中时，活动行满足 $i\le b\vee c\le a$，非活动行的 $X_h$ 为零。再把 $K'$ 的首末槽之和除以 $\sqrt2$，得到 $R_{a,n}:K_{n+1}\to K_n$。奇数新层直接执行最后这一步。于是每一步均有
```math
  R_{a,n}J=1,\qquad R_{a,n}M_{a,n+1}\subseteq M_{a,n},\qquad
  w_n\|R_{a,n}\|\le w_{n+1}.
```
对 $x\in K_n\setminus M_{a,n}$ 令 $\epsilon=\operatorname{dist}(x,M_{a,n})>0$。若 $l\ge n,\ y\in M_{a,l}$，逐层回缩给出 $w_n\epsilon\le w_l\|x-y\|$；若 $l<n$，则 $\|x-y\|\ge\epsilon$。因 $w_l\le2$，所有这些距离都至少为 $w_n\epsilon/2$。故
```math
                       M_a\cap K_n=M_{a,n}.                         \tag{5}
```
若 $b\not\le a$，则任一 $A_{b,n}$ 都与 $M_a$ 零交，故 $M_b\nsubseteq M_a$。特别地，若 $a<b$，商映射 $M_b\to M_b/M_a$ 在每个 $A_{b,n}$ 上单射，且 $d_n\to\infty$。反方向的保序性由各层定义直接得到。交公式留到排除额外空间后推出，不假设闭包和交可交换。

对应的构造见 [JoinCopies](JoinCopies.lean)、[JoinGeometry](JoinGeometry.lean) 和 [JoinSpatial](JoinSpatial.lean)。[JoinLimit](JoinLimit.lean) 以 (4) 右式的纯色闭包定义极限空间，使用 `Cut.apart` 给出的分离界。

## 3. 幂零链与两端

给定 $d$ 维单链幂零严格压缩 $T$、两个非零端点 $u,v$（模至多 1）和小量 $0<\tau<1-\|T\|$。在任意充分多的正交槽 $D$ 上可以构造一条长度 $dD$ 的幂零链 $W$，使
```math
 x=T^{\oplus D},\quad Z=\operatorname{diag}(uT,0,\ldots,0,vT),\quad
 W^d=\epsilon y,\quad \|W-x\|\le\tau,\quad\|y-Z\|\le2\tau .         \tag{6}
```
这里 $\epsilon>0$ 可在 $D,y$ 确定后任意充分小，$\|y\|\le\|T\|+\tau$。

取 $u_0=u,u_{D-1}=v$，内部 $|u_j|\le\tau$，使 $\prod_j(1-u_jz)=1\bmod z^d$。从 $P(z)=(1-uz)(1-vz)$ 开始，依次处理 $k=1,\ldots,d-1$。记 $a_k=[z^k]P$，取整数 $N>|a_k|/\tau^k$，令 $c=a_k/N$，以 $P(z)(1-cz^k)^N$ 替换 $P$。低于 $k$ 次的系数不变，第 $k$ 次系数变成 $a_k-Nc=0$。因 $1-cz^k=\prod_{\lambda^k=c}(1-\lambda z)$（根按重数计），新增乘子的模都至多为 $\tau$。最后添入零乘子即可用任意充分大的 $D$。令
```math
              (y\xi)_j=u_jT\xi_j+\tau \xi_{j-1},\qquad \xi_{-1}=0.
```
对角部分的范数至多为 $\|T\|$，去掉两端后至多为 $\tau\|T\|$，移动一槽的部分范数至多为 $\tau$。所以 $\|y\|\le\|T\|+\tau$ 且 $\|y-Z\|\le2\tau$。

有 $xy=yx$，每乘 $y-u_jx$ 依次清空第 $j$ 槽；结合 $x^d=0$ 及上述系数条件，得 $0=\prod_j(y-u_jx)=y^D$。取循环向量 $b$，则 $e_{rs}=x^r y^s[b]_0,\ r<d,s<D$ 成基：第 $s$ 槽为 $\tau^s T^r b$，更后的槽为零。定义 $W$ 在每串前 $d-1$ 步等于 $x$，把 $e_{d-1,s}$ 送到 $\epsilon e_{0,s+1}$，末项送零。逐基向量得 $W^d=\epsilon y$，而 $W-x$ 是固定算子乘以 $\epsilon$，缩小 $\epsilon$ 即得 (6)。

记 $\mathcal I(T)=T^B\mathbb C[T]$。若 $dD\ge2d^2+B$，且 $a$ 首槽非零，则对任意 $z$ 有
```math
                    \exists R\in\mathcal I(W):\quad
                          Ra=[z]_{D-1}.                            \tag{7}
```
事实上 $W^{d^2}=\epsilon^d y^d$，其像的首槽为零，核包含末槽。故 $a$ 在长链基上首个非零序号 $j<d^2$（从 0 起）。由链的三角性，
$\mathcal I(W)a=\operatorname{ran}W^{j+B}\supseteq \operatorname{ran}W^{dD-d^2}=\ker W^{d^2}$。这里用到 $a=W^jP(W)e_{00}$ 且 $P(0)\ne0$，于是 $P(W)$ 可逆。详见[乘子构造](JoinMultipliers.lean)、[矩形基](JoinExtension.lean)与[首末槽可达性](JoinCycle.lean)。

## 4. 在加几何关系时保持多项式提升

令 $\mathcal U_n$ 由满足以下条件的算子组成：整体范数至多 1，保持每种颜色，在每色上的限制分别属于 $\mathcal I(T_{i,n})$。各色可以使用不同的多项式。给定 $\gamma,\delta>0$，可使
```math
 \|S_{n+1}-\rho(S_n)\|<\gamma,\qquad
 \|q(S_{n+1})-\Delta(U,V)\|<\delta \quad(U,V\in\mathcal U_n),       \tag{8}
```
其中 $\Delta(U,V)$ 只在首末槽分别取 $U,V$，其余包括 $R$ 取零。对每对 $U,V$，有**一个** $q=q_{U,V}\in z^B\mathbb C[z]$ 同时处理所有颜色与两端，且 $q(S_{n+1})\in\mathcal U_{n+1}$。它们共用有限的次数集合与一个上界 $C\ge0$，满足 $\sum_j j|[z^j]q|\le C$。

**两个端点的同步插值。** 记 $d=d_n$。按每色用 (6)，端点一起编号为 $1,1/2,\ldots,1/B$，共同用充分大的 $D$ 和充分小的 $\epsilon>0$，使 $dD\ge 2d^2+B$。记 $W$ 在 $K'$ 上的各色限制为 $W_i$。若旧色的包含和坐标投影为 $\iota_i,\pi_i$，则从最大色块误差到整体误差的放大倍数至多为 $\sum_i\|\iota_i\|\|\pi_i\|$。这是因为正交复制不改变各映射的范数。此界与 $D$ 无关。

把 $U,V$ 的各色限制按 $T_{i,n}^e,\ B\le e<d$ 展开。作用于一个链首即知这些幂线性无关；故在固定的有限维空间上，限制范数至多 1 时系数有统一上界。对每个 $e$，在 (6) 中使用
```math
 \epsilon^{-r}W_i^{e+(d-1)r}=W_i^{e-r}y_i^r,\qquad 1\le r\le B.     \tag{9}
```
以 $x_i,Z_i$ 替代右端的 $W_i,y_i$，所得理想模型在内部槽上为零，在端点 $u$ 上为 $u^r T_{i,n}^e$。若要求各端点 $u_l$ 上的系数为 $a_l$，取
```math
 P_e(z)=\sum_{l=1}^{B}a_l\frac z{u_l}\prod_{j\ne l}\frac{z-u_j}{u_l-u_j}.
```
用 $[z^r]P_e$ 乘 (9)，再对 $r,e$ 求和。每项的算子误差在乘系数前至多为 $(e-r+2r)\tau$，因为压缩算子满足 $\|A^j-B_0^j\|\le j\|A-B_0\|$。插值系数界仅依赖旧层及固定端点。故先选充分小的 $\tau$，再选 $D,\epsilon$，即可使 $\|W\|<1$、$\|W-S_n^{\oplus D}\|<\gamma/2$，且按 (9) 左端组合出的多项式在 $W$ 上距目标小于 $\delta/8$。现在 $\epsilon$ 固定，即使系数很大，实际多项式仍有统一的有限预算 $C$。

若 $\|D_0\|\le 1$ 且 $\|Q-D_0\|<h/2$，把 $Q$ 除以 $1+h/2$ 即可回到单位球且距 $D_0$ 小于 $h$，系数预算不增加。先按 $h=\delta/4$ 归一化，得到 $q^0$。取 $0<\theta\le\gamma/2$ 且 $C\theta<\delta/4$。只要新层严格压缩与 $W\oplus0_R$ 的距离小于 $\theta$，代入 $q^0$ 后的变化就小于 $\delta/4$。因 $q^0(0)=0$，零块不贡献误差。再按 $h=\delta$ 归一化即得 (8)。这里已先于新增坐标固定扰动上限、次数与预算。

**扩充坐标。** 奇数新层直接取 $S_{n+1}=W$。偶数新层先选 $0<2\alpha<\min(1,\theta)$。各色取链首 $b_i$，用可逆映射 $A_i:e_j\mapsto s^{-j}W_i^jb_i$ 把标准基送到缩放的链基。于是 $\widetilde Z_i=A_i^{-1}W_i A_i$ 是权为 $s$ 的移位。取 $s>0$ 使模型范数小于 $\alpha$，再把 $A_i$ 整体乘小正数，不改变模型。对活动行令 $X_h=A_i$，其余取零，最后取各 $\eta_h$ 使 (1) 成立。对所有行令 $Z'_h=\widetilde Z_i$。在正交坐标上定义
```math
 W^+=W\oplus\bigoplus_h(Z'_h\oplus Z'_h).
```
由 $WX_h=X_hZ'_h$ 得 $W^+U_h(x)=U_h(Z'_hx)$ 和 $W^+V_h(x)=V_h(Z'_hx)$。于是 $W^+$ 保持全部新色，是幂零严格压缩，距 $W\oplus0_R$ 至多为 $\alpha$。

**秩一扰动。** 若某一色上的幂零算子 $T$ 的阶数 $l$ 小于该色维数，取 $T^{l-1}b\ne0$。则 $\operatorname{ran}T+\mathbb C b$ 是真子空间，否则迭代展开可知 $b,Tb,\ldots,T^{l-1}b$ 张成全色。取非零线性泛函 $f$ 消去此真子空间，对任意小的 $s>0$ 令 $T'x=Tx+s f(x)b$。由 $fT'=0$ 得
```math
 (T')^{j+1}=T^jT',\qquad (T')^{l+1}=0,\qquad (T')^l x=s f(x)T^{l-1}b .
```
故阶数恰好增加 1。重复至满长即可。新色的坐标投影此时都已确定，虽未必正交，范数却有限；按其范数缩小各色扰动，使合成后的扰动小于 $\min(\alpha,1-\|W^+\|)$。所得 $S_{n+1}$ 距 $W\oplus0_R$ 小于 $2\alpha<\theta$，仍保持每色。因 (9) 的次数均至少为 $B$，为证明单位球成员资格只需在各色截去已消失的高次幂。后文的漂移估计仍使用未截断的实际多项式。

以上对应[共同插值](JoinColourLift.lean)、[同步提升](JoinStep.lean)、[扰动稳定性](JoinStable.lean)、[缩小相似副本](JoinSmallCopy.lean)、[秩一接链](JoinSplice.lean)与[逐色重组](JoinRechain.lean)。

## 5. 在没有新增几何关系的一层测试

记 $V_k^-,V_k^+:K_{k+1}\to K_k$ 为 $\sqrt2$ 倍首、末槽投影，均在新增的 $R$ 上为零。这两个映射都在嵌入的旧层上还原原向量，且
```math
 \|V_k^-x\|^2+\|V_k^+x\|^2\le 2\|x\|^2.
```
当旧层号 $k$ 为偶数时，$R=0$。对 $a\in L$，称 $(u,v)\in K_k^2$ 合格，若
```math
 u\notin M_{a,k},\qquad v\notin A_{i,k}^{\perp}\quad(i\not\le a).
```
向量对的范数和距离均取两分量的最大值。考察满足下列条件的 $(x,y)\in K_{k+1}^2$：
```math
 \max(\|x\|,\|y\|)\le k+1,\qquad
 \exists a,\ \forall z\text{ 对 }a\text{ 不合格},\quad
 \operatorname{dist}\big((V_k^-x,V_k^+y),z\big)\ge t_k.             \tag{10}
```
因 $t_k>0$，端点对本身合格。于是首槽 $x_0$ 至少有一个非零的**代数分量**属于某个 $i\not\le a$，否则首槽落在 $M_{a,k}$ 中。在同一色可取 $z\in A_{i,k}$ 使 $c=\langle z,y_{D-1}\rangle\ne0$。按内积对第一变量共轭线性的约定，用 (7) 把 $x$ 的该色分量送到 $[cz]_{D-1}$，其他颜色取零。再按整体算子范数乘适当正数，所得 $U\in\mathcal U_{k+1}$ 满足 $\operatorname{Re}\langle Ux,y\rangle>0$，因为缩放前配对为 $\bar c c$。这一步只在首槽用斜投影，末槽用 Hilbert 内积。

(10) 定义有限维闭球内有限个闭集之并，故紧。对每一对向量选出的 $U$ 在其一个邻域内仍有严格正的配对下界。由有限子覆盖得到**全层共用**的 $\mu_k>0$，使
```math
 \forall(x,y)\text{ 满足 (10)},\quad \exists U\in\mathcal U_{k+1},\quad
      \operatorname{Re}\langle Ux,y\rangle\ge\mu_k.                  \tag{11}
```
空集可任取正下界。这里 $U$ 可以依赖向量对，$\mu_k$ 只依赖已完成的测试层。见[单色配对](JoinPairTest.lean)、[紧性与余量](JoinWindow.lean)。

## 6. 选参、相容嵌入与极限

用两个正数 $r_n,v_n$ 分别控制后续配对损失和算子范数尾差。初始取 $r_0=1$，$0<v_0\le1/2$，并令 $d_0v_0\le t_0^{d_0}$。给定第 $n$ 层，以 $\gamma=v_n/2,\ \delta=r_n/2$ 做 (8)。新层完成后，记 $C_{n+1}$ 为该步的实际多项式系数预算，取
```math
 \begin{aligned}
 r_{n+1}&=\begin{cases}
  \min(r_n/2,\mu_n/(4(n+1))),&n\text{ 偶},\\
  r_n/2,&n\text{ 奇},
 \end{cases}\\
 0<v_{n+1}&\le\min(v_n/2,t_{n+1}),\\
 d_{n+1}v_{n+1}&\le t_{n+1}^{d_{n+1}},\qquad C_{n+1}v_{n+1}\le t_{n+1}.
 \end{aligned}                                                     \tag{12}
```
每个上界用到的量都已确定。因此在初层之后可递归选取无限多层，且 $d_{n+1}\ge d_nD>d_n$。[JoinAdvance](JoinAdvance.lean) 的 `advance` 给出每一步，`path` 给出整条路径。菱形初层为四条 10 维链，首次扩张后每色维数至少为 $2\cdot10^2+8=208$。

固定 $H$ 的一组可数 Hilbert 基。将 $K_n$ 等距识别为该基前 $\dim K_n$ 个向量的张成空间：从初层开始，下一层先在 $JK_n$ 上沿用原来的识别，再用正交补的标准正交基将它扩张到整个 $K_{n+1}$。各层的像递增，维数无界，故并稠密。以后直接将 $K_n$ 视作 $H$ 的子空间。若要在全空间读取端点，先正交投影至 $K_{n+1}$ 再施加 $V_n^\pm$。等距识别保距离、内积和每个旧色，故 (10)–(11) 仍适用。

对 $U\in\mathcal B(K_n)$，在 $K_m\ (m\ge n)$ 上按各步 $\rho$ 逐次复制。因 $\rho(U)J=JU$，这些作用在重叠处一致。每步复制保范数，故在稠密并上得有界算子，唯一连续延拓为 $\widehat U\in\mathcal B(H)$。同层延拓保线性、范数和乘法；范数的反向界可直接限制到原层。它不必保单位，但当 $q(0)=0$ 时仍有 $q(\widehat U)=\widehat{q(U)}$。

由 (8)、(12) 得 $\|\widehat S_{n+1}-\widehat S_n\|\le v_n-v_{n+1}$，因此
```math
 S=\lim_n\widehat S_n,\qquad \|S-\widehat S_n\|\le v_n,\qquad
 \|S\|\le1/8+v_0<1.
```
由 $\widehat S_n^{d_n}=0$ 及压缩算子的幂差界，$\|S^{d_n}\|\le d_nv_n\le t_n^{d_n}$。谱中任意 $\lambda$ 都满足 $|\lambda|\le t_n$，故 $r(S)=0$。对上一步产生的每个实际代表 $q$，更有
```math
   \big\|q(S)-\widehat{q(S_n)}\big\|\le C_nv_n\le t_n\qquad(n\ge1). \tag{13}
```
对固定 $x\in A_{i,j}$，当 $n\ge j$ 时有 $\widehat S_n x=S_n x\in A_{i,n}$。取极限和闭包可知 $S$ 保持每个 $M_a$。这里未要求某个固定的旧算子保持后来加入的图列。

详见[相容嵌入](JoinEmbed.lean)、[算子延拓](JoinGlobal.lean)、[端点读取](JoinRead.lean)、[全空间幂零列](JoinStages.lean)及[检测与插值的同层实现](JoinFrame.lean)。

## 7. 排除每一个额外不变空间

取任意闭 $S$-不变子空间 $N$。在满足 $M_b\subseteq N$ 的元素中取极大元 $a$，这可行，因为有底元且格有限。若 $i\not\le a$，则 $M_i\nsubseteq N$，否则 (4) 推出 $M_{a\vee i}\subseteq N$，与极大性矛盾。因此 $N^\perp\cap M_i^\perp$ 是 $N^\perp$ 中的真子空间，因 $N$ 闭。有限个真子空间不能覆盖复向量空间，故可取同一个
```math
  w\in N^\perp,\qquad w\notin M_i^\perp\quad(i\not\le a).
```
假设有 $v\in N\setminus M_a$，下面导出矛盾。在这一节记
```math
 E(x,y)=\|x\|^2+\|y\|^2,\qquad F_U(x,y)=\operatorname{Re}\langle Ux,y\rangle .
```
**选择一次测试。** 由 (4)，对所有遗漏色 $i\not\le a$，从某个共同层号起 $w\notin A_{i,k}^\perp$。各色递增，故可固定 $h>0$，使对所有充分大的 $k$，到 $(v,w)$ 的最大距离小于 $4h$ 的每一对向量 $(u,z)$ 都满足 $u\notin M_a$ 且 $z\notin A_{i,k}^\perp\ (i\not\le a)$。这只用到 $M_a$ 和固定层上有限多个正交补的闭性。

固定充分大的偶数 $k$，取 $p,q\in K_k$ 逼近 $v,w$（这里的 $p$ 不再表示颜色数），使
```math
 t_k\le h,\quad E(v,w)\le k+1,\quad \max(\|v\|,\|w\|)+2h\le k+1,\quad
 \max(\|v-p\|,\|w-q\|)<h/4.
```
若 $x,y\in K_{k+1}$ 且 $E(x-p,y-q)<h^2$，则两者范数均小于 $k+1$。端点映射固定旧层，范数至多 $\sqrt2$，故端点对 $(V_k^-x,V_k^+y)$ 距 $(v,w)$ 小于 $3h$。任何距该端点对小于 $t_k$ 的旧层向量对都合格，因 $M_{a,k}\subseteq M_a$。于是 (10) 成立。

记 $j=k+1,\ \mu=\mu_k,\ c=\mu/h^2$。在上述小邻域内使用 (11)，在邻域外取零算子，得对任意 $x,y\in K_j$ 都存在 $U\in\mathcal U_j$ 使
```math
 \mu\le F_U(x,y)+c E(x-p,y-q).
```
同时 $E(v-p,w-q)<h^2/2$，且由 (12) 得 $r_j E(v,w)\le\mu/4$。故
```math
 c E(v-p,w-q)+r_j E(v,w)<\mu.                                     \tag{14}
```
**将测试向高层递推。** 对 $n\ge j$ 与任意 $x,y\in K_n$，存在 $U\in\mathcal U_n$ 使
```math
 \mu\le F_U(x,y)+c E(x-p,y-q)+(r_j-r_n)E(x,y).                     \tag{15}
```
当 $n>j$ 时，还能令 $U=q_n(S_n)$ 来自上一步 (8) 的实际代表，因而满足 (13)。起始情形已证。若 (15) 在第 $n$ 层成立，给定 $x,y\in K_{n+1}$，对 $(V_n^-x,V_n^-y)$ 与 $(V_n^+x,V_n^+y)$ 分别应用 (15)，得 $U_-,U_+$。两项取平均时，配对项恰为
```math
 \tfrac12\sum_{\sigma=\pm} F_{U_\sigma}(V_n^\sigma x,V_n^\sigma y)
   =F_{\Delta(U_-,U_+)}(x,y).
```
两项 $E$ 的平均分别至多为 $E(x-p,y-q)$、$E(x,y)$，因为端点映射固定 $p,q$ 且满足 §5 的平方范数界。由 (8) 可将 $\Delta$ 换成 $q_{n+1}(S_{n+1})$，配对损失至多为
```math
 (r_n/2)\|x\|\|y\|\le (r_n-r_{n+1})E(x,y).
```
这正好给出下一层的 (15)。这里每一步只要求最后选出的算子有相应的多项式代表。

**排除额外空间。** 取 $x_n,y_n\in K_n$ 分别趋于 $v,w$。令 $U_n$ 为 (15) 给出的算子。对 $n>j$，由 $q_n(S)v\in N$、$w\in N^\perp$、$\|\widehat U_n\|\le1$ 及 (13)，
```math
 F_{\widehat U_n}(x_n,y_n)
 \le \|x_n-v\|\|y_n\|+\|v\|\|y_n-w\|+t_n\|v\|\|w\|.
```
左端等于 $F_{U_n}(x_n,y_n)$。将此上界代入 (15)，用 $r_n\ge0$，再令 $n\to\infty$，得到
```math
 \mu\le c E(v-p,w-q)+r_j E(v,w),
```
与 (14) 矛盾。故 $N=M_a$。结合 §2 的双向保序和无限维商，这就证明了定理。特别地，任意两闭不变子空间的交仍闭且不变，故只能对应格中的交。反过来，非零 $H$ 上零空间和全空间永远是两个相异的闭不变子空间，单元素格不可能实现。

本节对应 [JoinLimit](JoinLimit.lean) 中的 `common_detector`、`Layers.detects`、`Tower.propagate`、`Tower.exclude` 和 `classify`。

## 8. 形式核验与历史算例

在仓库根目录执行 `python -B -X utf8 operator-powers/verify_join_limit.py --cycle /path/to/mathlib`。[核验脚本](verify_join_limit.py)使用 Lean 4.22.0 与 Mathlib 提交 `79e94a093aff4a60fb1b1f92d9681e407124c2ca`。[全量记录](join-cycle-lean.json)覆盖 50 个模块、285 条公开定理，包含单独的菱形初步算例。重编退出码为 0，公理依赖限于 `propext`、`Classical.choice`、`Quot.sound`，未使用 `sorry` 或自定义公理。一般格定理见 `JoinTheorem.finite_lattice`，展开式见 `JoinTheorem.explicit`。核验针对 Lean 命题；中文叙述、优先权和外部同行评议不在其范围内。

**早期手稿。** [算子部分的独立手审](../notes/finite-join-operator-audit.md)针对 12 月 13 日的版本。原稿用分数幂构造乘子、计数好分支来传递配对；现稿采用逐次消系数和平方偏差递推。其他历史手稿若引用原稿 (12)–(13)，指当时的几何衰减参数。[公共不变格构造](reflexive-finite.md)和[几何补证](finite-geometry.md)另行讨论其他结论，不属于上述主定理核验范围。

**早期有限算例。** 执行 `python -X utf8 operator-powers/check_finite_join.py` 可重建[有理数复算](finite-join-checks.json)和[早期 Lean 记录](finite-join-lean.json)。[复算程序](check_finite_join.py)枚举 2–6 元、按自然序给出线性扩张的 50 张格序表（同构可重复），检查 4,239 条关系、81 项对偶抵消、288 个理想模型端点系数及几组斜链串联。省去泛函修正的对照在 2,188 处失败。另有 95 个共同相似缩放检验和 5 组局部幂零检验。[早期源码](FiniteJoin.lean)的 8 条引理只涉及最大元选取、以分离为前提的分类、离散误差等局部步骤。
