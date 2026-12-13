# 不用单算子极限的证明：每个有限格都有自反表示

2026-12-13 · 独立候选手证。[Bračič 综述第 26 页](https://arxiv.org/pdf/2402.08279v2#page=26)将自反双三角格是否存在列为当时的未解问题。这里把该问题与[用单个算子实现整格](finite-join.md)分开。只共用添加并关系的几何办法，重新给出构造。

**候选定理。** 每个至少有两个元素的有限格 $L$，都能表示为可分无穷维 Hilbert 空间上一族有界算子的公共闭不变子空间格，且所有非零区间均为无限维。这族算子可以取为可数族，任取有限多个生成的非含幺代数都是幂零的。构造对实、复数域均适用。

一个公共不变格 $\mathcal L=\operatorname{Lat}\mathcal F$ 自动自反：由 $\mathcal F\subseteq\operatorname{Alg}\mathcal L$，有
$\mathcal L\subseteq\operatorname{Lat}\operatorname{Alg}\mathcal L\subseteq\operatorname{Lat}\mathcal F=\mathcal L$。

## 1. 有限层的两种操作

用所有非零格元 $i$ 作指标。每层 $K_n$ 是有限维 Hilbert 空间，有一个不要求正交的代数直和分解 $\dot\sum_i A_{i,n}$，记 $M_{a,n}=\sum_{i\le a} A_{i,n}$。每一层有一张有限算子表，保留各色 $A_{i,n}$，每一色上有一个**共同的有序基**，使表中每个算子只把基向量送到严格在它后面的向量张成的空间。初层每色一维、互相正交，表为空。奇数层只做复制和加入矩阵单位，作为配对检验层；偶数层在复制和加入矩阵单位后再加入几何关系。

**复制和增加算子。** 取 $K'=K_n\oplus K_n$，等距嵌入 $Jx=(x,x)/\sqrt2$，各色变成 $A'_i=A_{i,n}\oplus A_{i,n}$。旧项 $T$ 延为 $T\oplus T$，同时加入 $T\oplus0,0\oplus T$ 作为新项。因此表的线性张成空间中两个任意元素可在两份上独立取值。对每个 $i$，取 $\mathcal B(A_{i,n})$ 的一组矩阵单位。每个矩阵单位 $U$ 在其余旧色上按代数直和延零为 $D$，加入新算子
```math
                         (x,y)\longmapsto (0,Dx).                    \tag{1}
```
每色先排第一份的基，再排第二份的基。这样全表仍满足共同的严格三角条件。把复制及矩阵单位步骤完成时的表记作 $\mathcal T'$。若 $n+1$ 为奇数，就以 $K'$ 和 $\mathcal T'$ 作为新层；若 $n+1$ 为偶数，再执行以下几何步骤。

**添加几何关系。** 对每个非零 $i,b,c$ 满足 $i\le b\vee c$ 的有序三元组 $h$，在 $K'$ 外正交添加两份 $A'_i$ 的副本 $E_h,F_h$。不同 $h$ 也正交。取可逆 $X_h:E_h\to A'_i$，使
```math
                       \|X_h^{-1}T_i X_h\|\le e_{n+1}\|T\|
               \quad(T\in\operatorname{span}\mathcal T',\ T_i=T|_{A'_i}).             \tag{2}
```
这里 $0<e_{n+1}<1$ 在复制完成后、添加几何关系前指定，见 §4。把标准正交基第 $j$ 项送到共同有序基的第 $j$ 项乘 $s^{-j}$。此时从第 $j$ 项到第 $k>j$ 项的矩阵元乘 $s^{k-j}$。在表的线性张成空间的整体单位球上，所有矩阵元一致有界，故可统一取充分小的 $s>0$。然后整体缩放各 $X_h$，再取 $\eta_h>0$，使
```math
  \sum_h\|X_h\|^2\le 4^{-n-1},\qquad \eta_h\|X_h^{-1}\|\le2^{-n-1}.
```
旧色保留，把下面两列的像分别归入颜色 $b,c$，允许 $b=c$：
```math
        U_h x=(X_h x,x,0),\qquad V_h x=(0,x,\eta_h x)
       \quad\text{在 }K'\oplus E_h\oplus F_h.                        \tag{3}
```
查看每个 $F_h$ 再查看 $E_h$，可唯一解出两列的系数。因此仍是整个新层 $K_{n+1}$ 的代数直和分解。对每个 $T\in\mathcal T'$，置 $Z_{h,T}=X_h^{-1}T_i X_h$，按正交直和延为
```math
                   T^+=T\oplus\bigoplus_h(Z_{h,T}\oplus Z_{h,T}).
```
于是 $T^+U_h=U_hZ_{h,T}$ 且 $T^+V_h=V_hZ_{h,T}$。各新列里的标准基像按原顺序排列，逐块接在原有序基之后，仍对全表严格三角。取所得表进入下一步。

## 2. 闭并和忠实性

按 $J$ 等距嵌入到完备化 $H$，记 $M_a=\overline{\bigcup_n M_{a,n}}$。对固定旧色 $i$ 的向量 $y$，在每次更晚的偶数层几何操作里它仍属于 $A'_i$。取 $x=X_h^{-1}y$，则 $U_hx-V_hx$ 距 $y$ 至多 $2^{-n-1}\|y\|$。偶数层任意晚，故
```math
        M_{b\vee c}=\overline{M_b+M_c},\qquad
        \overline{\bigcup_n A_{b,n}}=M_b\quad (b\ne0).
```
第二式用 $c=b$。另一方面，消去 $M_{a,n}$ 的泛函 $f$ 先延为 $g=fJ^*$，再在每个 $b\le a,\ c\not\le a$ 对应的 $E_h$ 上补 $-gX_h$，其他新增坐标取零。它消去 $M_{a,n+1}$：若 $b,c\le a$，则 $i\le a$ 已有 $gX_h=0$，其余情形直接代入 (3)。范数平方至多乘 $1+4^{-n-1}$。无穷乘积有限，故有连续延拓消去 $M_a$。由有限维分离 $M_a\cap K_n=M_{a,n}$。当 $b\not\le a$，$A_{b,n}$ 在 $H/M_a$ 的像维数至少为 $2^n$，故没有意外包含。

## 3. 逐个延拓算子

每个表项自出现时起，在后续各步均先对角复制；偶数步再按 (2) 延拓。旧层在每一步都是其延拓的约化子空间，且范数保持不变。因此每个表项给出 $H$ 上有界算子。所有这些算子组成可数族 $\mathcal F$，保持全部 $M_a$。每一层的表的线性组合也按同样方式等范数延拓到 $\operatorname{span}\mathcal F$。

任取有限个，在某个共同层上都已出现。该层中长度达到最大色维数的任意乘积为零。此后的对角复制及限制到不变色后再作相似变换都保乘，同一零恒等式因而在稠密并上成立，进而在 $H$ 上成立。这给出局部幂零性。它不代表全体表项有一个共同的幂零阶。

## 4. 排除公共不变格中的额外空间

记 $\mathcal T_n$ 为第 $n$ 层完成时的表，$\mathcal V_n=\operatorname{span}\mathcal T_n$，其单位球以 $K_n$ 上的算子范数定义。每层 $k\ge1$ 定义首、末坐标映射
```math
 V_k^-=\sqrt2\,P_{\mathrm{first}}:K_k\to K_{k-1},\qquad
 V_k^+=\sqrt2\,P_{\mathrm{last}}:K_k\to K_{k-1}.
```
这里两个副本正交，两个映射在几何新增坐标上取零。以下检验只在奇数层 $k$ 进行，这时没有新增坐标。

固定 $a\ne1$。考虑满足
```math
 \|x\|,\|y\|\le2,\quad
 \operatorname{dist}(V_k^-x,M_{a,k-1})\ge 1/k,\quad
 \|P_{A_{i,k-1}}V_k^+y\|\ge1/k\quad(i\not\le a)                 \tag{4}
```
的向量对。有限层全部范数均为原 Hilbert 范数；$P_{A_i}$ 是正交投影。若 (4) 成立，首副本的代数直和坐标中必有某个 $i\not\le a$ 的坐标非零，否则首槽就在 $M_{a,k-1}$。同一色 $i$ 的末副本上，(4) 保证线性泛函 $z\mapsto\langle z,V_k^+y\rangle$ 非零。第 1 节加入的跨副本矩阵单位线性张成从首副本 $A_{i,k-1}$ 到末副本 $A_{i,k-1}$ 的所有线性映射。故可选一个算子 $T\in\mathcal V_k$，只在这两个同色副本间作用，使
$\operatorname{Re}\langle Tx,y\rangle>0$。将它归一到单位球后仍严格为正。集合 (4) 是有限维紧集，格元数有限，故存在 $\mu_k>0$，使每一对均有
```math
       \max_{T\in(\mathcal V_k)_1}\operatorname{Re}\langle Tx,y\rangle
                 \ge\mu_k.                                      \tag{5}
```
若所有集合为空，任取 $0<\mu_k\le1$。

在层 $n+1$ 加入几何关系之前，记复制部分为 $K'=K_n\oplus K_n$。对 $U,V\in\mathcal V_n$，由 $T\oplus0$ 与 $0\oplus T$ 的线性组合，表的张成空间中有一个算子在 $K'$ 上恰为 $U\oplus V$。偶数层几何延拓在新增正交坐标上的范数至多
$e_{n+1}\max(\|U\|,\|V\|)$，只在 $K'$ 与这些坐标之间作正交直和。因此若 $U,V$ 都在单位球内，所得 $G\in\mathcal V_{n+1}$ 满足
```math
       \|G\|\le1,\qquad \|G-\Delta(U,V)\|\le e_{n+1},             \tag{6}
```
其中 $\Delta(U,V)=U\oplus V\oplus0$，零块对应几何新增坐标。奇数层 (6) 精确成立，误差为零。这里不需要把算子归一化；延拓保乘，也保持单位范数。

选取
```math
 e_{n+1}=2^{-n-6}
       \min\bigl(\{1\}\cup\{\mu_k:k\le n,\ k\text{ 为奇数}\}\bigr)
                                                                    \tag{7}
```
用于偶数层的几何相似压缩。每个有限步所需的上界已由较早的奇数检验层确定。

现在假设闭子空间 $N$ 被所有 $\mathcal F$ 中算子保持。令
```math
 a=\bigvee\{b\in L:M_b\subseteq N\}.
```
有限性及闭并公式给出 $M_a\subseteq N$。若严格包含，则 $a\ne1$，取单位 $v\in N\setminus M_a$。对每个 $i\not\le a$，有 $M_i\nsubseteq N$，所以 $N^\perp\cap M_i^\perp$ 是 $N^\perp$ 中的真线性子空间。实数域和复数域均为无限域，有限个真子空间不能覆盖整个向量空间，故可同时取单位向量
```math
 w\in N^\perp,\qquad P_{M_i}w\ne0\quad(i\not\le a).
```
令
```math
 c=\min\bigl(\{\operatorname{dist}(v,M_a)\}
            \cup\{\|P_{M_i}w\|:i\not\le a\}\bigr)>0.
```
记 $P_l=P_{K_l}$。由第 2 节的纯色稠密公式和单调性，$P_{A_{i,l}}$ 在 $H$ 上强收敛到 $P_{M_i}$。取 $0<\alpha<\min(1/4,c/8)$，固定充分大的奇数 $k$，使 $1/k<c/2$，且
```math
 v_0=P_{k-1}v,\quad w_0=P_{k-1}w,\quad
 \|v-v_0\|,\|w-w_0\|<\alpha/4,\quad
 \min_{i\not\le a}\|P_{A_{i,k-1}}w_0\|>3c/4 .
```
此外 $\operatorname{dist}(v_0,M_{a,k-1})\ge c-\alpha/4$。

对 $l>k$，令 $x=P_lv,\ y=P_lw$。在 $k+1,\ldots,l$ 的每一步独立等概率选择首或末副本，复合相应 $V_j^\pm$，记 $V^s=V_{k+1}^{s_{k+1}}\cdots V_l^{s_l}$。由于每步
```math
 \tfrac12\bigl(\|V_j^-z\|^2+\|V_j^+z\|^2\bigr)
       =\|P_{\mathrm{first}}z\|^2+\|P_{\mathrm{last}}z\|^2
       \le\|z\|^2,
```
且两端映射都把对角嵌入 $Jz$ 还原为 $z$，有
```math
 \mathbb E\|V^sx-v_0\|^2\le\|x-v_0\|^2<\alpha^2/16,\qquad
 \mathbb E\|V^sy-w_0\|^2<\alpha^2/16.
```
每个误差达到 $\alpha$ 的概率小于 $1/16$，故超过 $7/8$ 的分支同时使两个误差小于 $\alpha$。此时两向量范数小于 2。再取 $V_k^-,V_k^+$ 时，误差最多放大 $\sqrt2$，而 $3c/4-\sqrt2\alpha>c/2>1/k$，所以 (4) 成立。按 (5) 选择单位球中的 $T_s$，其余分支取零。于是
```math
 D_l=\mathbb E_s (V^s)^*T_sV^s,\qquad
             \operatorname{Re}\langle D_lx,y\rangle\ge\mu_k/2.
```
从第 $k$ 层开始逐层合并左右分支。每对精确子节点满足
```math
 \tfrac12(V_j^-)^*U V_j^-+
 \tfrac12(V_j^+)^*V V_j^+=\Delta(U,V).
```
用 (6) 替换精确平均，节点误差至多增 $e_j$，节点仍在单位球内。归纳得到 $G_l\in(\mathcal V_l)_1$，并有
```math
                 \|G_l-D_l\|\le\sum_{j=k+1}^{l}e_j
                                  \le\mu_k/32 .
```
每个有限层表的算子均延拓为 $H$ 上等范数算子。故
```math
 \operatorname{Re}\langle G_l v,w\rangle
 \ge \mu_k/2-\mu_k/32
       -\|v-P_lv\|-\|w-P_lw\|>0
```
对充分大的 $l$ 成立。这里 $G_l$ 表示其延拓；其范数至多为一，控制了两个投影尾项。可是 $G_l$ 是表项的线性组合，$N$ 对这些延拓都不变，故 $G_l v\in N$ 且 $w\perp N$，必须有 $\langle G_l v,w\rangle=0$，矛盾。因此公共闭不变子空间恰为 $\{M_a:a\in L\}$。特别地，$M_a\cap M_b$ 是公共闭不变子空间，故等于某个 $M_c$。忠实性给出 $c\le a\wedge b$，又 $M_{a\wedge b}\subseteq M_c$，故 $c=a\wedge b$。证毕。

## 5. 核查范围

[独立手审](../notes/reflexive-finite-audit.md)核对了同时压缩、保乘、局部幂零和实数域分类。式 (6) 先把 $U\oplus V$ 作为一个算子代入 (2)，用 $\|(U\oplus V)|_{A'_i}\|\le\max(\|U\|,\|V\|)$，所以每步只付一次误差。[几何补证](finite-geometry.md)在加强选参后还直接推出交公式和三项关系。有限检验的[程序](check_finite_join.py)、[复算记录](finite-join-checks.json)、[Lean 文件](FiniteJoin.lean)和[运行记录](finite-join-lean.json)与单算子稿共用，未形式化无限维构造。
