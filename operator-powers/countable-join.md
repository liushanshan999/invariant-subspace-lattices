# 可数并半格的全部理想：从有限格到代数格

2026-12-13 · 候选推广。[有限格主稿](finite-join.md)的有限元假设在取统一配对下界时至关重要。此处改用有限组的并关系与有限见证。理想空间的紧性另用于投影拓扑。下文所说的理想均含零、向下闭并对有限并封闭，不要求为真理想。改动参数后可同时处理[所有非常数解析芽及 Jordan 块](join-analytic.md)。

**候选定理。** 设 $P$ 是有零元、至少两个元素的有限或可数并半格。存在复 $\ell^2$ 上的拟幂零严格压缩 $S$，使 $\operatorname{Lat}S$ 与全部理想构成的格 $\operatorname{Id}P$ 序同构。每个严格区间的商都无限维。理想以 $\{0,1\}^P$ 的子空间拓扑计，所给表示到相应正交投影族是强算子拓扑下的同胚。

有限格中每个理想由其全体元素的并生成，所以这包含任意非平凡有限格。更一般地，若至少有两个元素的完备格的每个元素都是紧元的并，且紧元至多可数，就取 $P$ 为其紧元。这里紧元 $x$ 指 $x\le\bigvee E$ 必已有某个有限 $F\subseteq E$ 使 $x\le\bigvee F$。零与有限并保持紧性。映射 $a\mapsto\{x\in P:x\le a\}$ 的逆是 $I\mapsto\bigvee I$：从 $x\le\bigvee I$ 取有限子并，再用理想条件。这给出了所述代数格的实现。

## 1. 在同一步实现任意有限组的并

令 $F_n$ 为按固定枚举的前 $\min(1+\lfloor n/2\rfloor,|P\setminus\{0\}|)$ 个非零元素。沿用主稿的 $K_n,A_{i,n},d_n,D,J,\rho$，颜色仅取 $F_n$。记
```math
 A_{B,n}=\sum_{i\in B}A_{i,n}\quad (B\subseteq F_n),\qquad
 M_{I,n}=A_{I\cap F_n,n},\quad M_I=\overline{\bigcup_n M_{I,n}} .
```
单色记作 $A_{i,n}$。奇数新层只复制并扩张旧链。偶数新层 $m=n+1$ 在正交复制 $K'=K_n^D$ 之后，允许加入一个新色，其旧部分为零。记 $A'_i=A_{i,n}^D$ 对 $i\in F_n$ 成立。对每个
```math
 h=(i,B),\qquad i\in F_n,\quad\varnothing\ne B\subseteq F_m,\quad
                            i\le\bigvee B
```
按枚举写 $B=\{b_1,\ldots,b_r\}$。在新正交坐标中，加 $r-1$ 份 $E_1,\ldots,E_{r-1}$ 和一份 $E_r$，都是 $A'_i$ 的等距副本；各关系的坐标互不相交。下式记 $[x]_s$ 为第 $s$ 份的向量，取可逆 $X_h:E_r\to A'_i$ 和 $\eta_h>0$。对 $r\ge2$ 将以下列依次归给 $b_1,\ldots,b_r$：
```math
 U_1 x=X_hx+[x]_1,\quad
 U_s x=-[x]_{s-1}+[x]_s\ (1<s<r),\quad
 U_r x=-[x]_{r-1}+\eta_h[x]_r .                                  \tag{1}
```
当 $r=1$ 只用 $U_1x=X_hx+\eta_h[x]_1$。从最后一份逆序解各列的系数，得到与旧色一起的代数直和。最后用正交零块补齐每色到同一维数。保留所有旧色。若需要整除条件，可以对每色再补相同数目的一维零块。

令 $\Lambda_n$ 为第 $n$ 层所有颜色子集斜投影的最大范数，$p_n=|F_n|$。规定
```math
 \sum_h r_h\|X_h\|^2\le 4^{-m},\qquad
 \eta_h\|X_h^{-1}\|\le \frac{2^{-m}}{p_n\Lambda_n}.                 \tag{2}
```
第一项靠整体缩小 $X_h$，第二项再缩小 $\eta_h$。这些选择与主稿 §4 的相似变换兼容。

## 2. 对全部理想一致的几何估计

取 $B\subseteq F_m$，令 $I=\langle B\rangle=\downarrow\bigvee B$，空集生成 $\{0\}$。对任意 $z\in M_{I,n}$，按旧色写 $z=\sum z_i$，每个 $\|z_i\|\le\Lambda_n\|z\|$。对 $i\in I\cap F_n$，关系 $(i,B)$ 的全部列取相同输入 $X_h^{-1}Jz_i$，求和得到 $Jz_i$ 加上最后一份的小余项。由 (2) 及三角不等式，
```math
 \operatorname{dist}(Jz,A_{B,m})\le 2^{-m}\|z\|.                    \tag{3}
```
若 $B$ 为空则 $z=0$。这里对整个 $B$ 直接加一组列，避免只加两两关系时无法在同一步得到三项以上的并。

反向，设 $f$ 为 $K_n$ 上消去 $M_{I,n}$ 的单位泛函。对 $K'$ 用 $g=fJ^*$。考察任一关系 $(i,C)$，其中 $C=\{c_1,\dots,c_r\}$。若 $C\subseteq I$，则 $i\in I$，已有 $gX_h=0$，无需修正。否则令 $s$ 为首个 $c_s\notin I$ 的位置，在 $E_1,\ldots,E_{s-1}$ 各加 $-gX_h$，其余为零。逐列代入 (1)，首列被消去，中间相邻两项相消，唯一可能非零的是未被选中的第 $s$ 列。$s=1$ 和 $r=1$ 时无修正也成立。于是所得延拓消去整个 $M_{I,m}$，在新坐标上的范数至多 $2^{-m}$。因 $A_{B,m}\subseteq M_{I,m}$，对任意 $x,y\in K_m$ 得
```math
 \begin{split}
 \operatorname{dist}(J^*x,M_{I,n})&\le\operatorname{dist}(x,A_{B,m})+2^{-m}\|x\|,\\
 \|P_{M_{I,n}}J^*y\|&\le\|P_{A_{B,m}}y\|+2^{-m}\|y\| .              \tag{4}
 \end{split}
```
第一式把 $x$ 分为在 $A_{B,m}$ 上的正交投影和余项，在投影上用修正项估计；第二式对 $M_{I,n}$ 的单位向量 $z$ 用 (3) 和到 $A_{B,m}$ 的正交投影。

上述泛函延拓其实对任意理想 $I$ 都成立。反复延拓的范数平方至多乘 $\prod_{m>n}(1+4^{-m})$，故 $M_I\cap K_n=M_{I,n}$。对 $I\subsetneq I'$，取 $i\in I'\setminus I$，则 $A_{i,n}$ 在商空间中单射，维数无界。一般地，$I'\nsubseteq I$ 蕴含 $M_{I'}\nsubseteq M_I$。此外 (3) 对任意晚的偶数层成立，故
```math
 \overline{\bigcup_{n:i\in F_n} A_{i,n}}=M_{\downarrow i}\quad(i\ne0),\qquad
 \overline{\sum_{i\in B}M_{\downarrow i}}=M_{\langle B\rangle}
 \quad (B\text{ 有限}).                                            \tag{5}
```

**一致逼近与紧性。** 记 $P_n=P_{K_n}$。对任意 $n$ 与消去 $M_{I,n}$ 的单位泛函 $f$，极限延拓 $F$ 满足
$\|F-fP_n\|^2\le\prod_{m>n}(1+4^{-m})-1\le4^{-n}$，见[几何补证 §1](finite-geometry.md)的同一估计。这给出
```math
 \|(1-P_{M_{I,n}})P_n P_{M_I}\|\le2^{-n}.
```
取伴随，并注意 $M_{I,n}\subseteq M_I$，所以对每个 $z\in H$
```math
 \|(P_{M_I}-P_{M_{I,n}})z\|\le 2^{-n}\|z\|+\|z-P_nz\|.             \tag{6}
```
右端与 $I$ 无关。理想的公理每次只涉及有限个成员，故理想族是紧空间 $\{0,1\}^P$ 的闭子集。有限层投影只依赖有限坐标，(6) 证明 $I\mapsto P_{M_I}$ 强连续。由紧性、单射性和强拓扑的 Hausdorff 性，得到到其像的同胚。

## 3. 递增颜色数下的链和多项式

取 $B_n=2p_n$，$d_n>B_{n+1}+1$。目标空间按[主稿 §4](finite-join.md)取每色独立的 $T_{i,n}^{B_n}\mathbb C[T_{i,n}]$，按整体范数计。初层同主稿。在第 $n$ 步，端点取 $1,1/2,\ldots,1/B_n$，在旧色上完全照主稿取 $D,\epsilon,W_i$ 和 $q^0$，另要求 $d_nD\ge 2d_n^2+B_{n+1}$ 并保证下一层的维数要求。每个单项式的次数至少 $B_n+d_n-1\ge B_{n+1}$，所以得到下一步所需的高阶消失。

在偶数新层中，固定实际多项式的系数界 $C$ 之后，取与主稿相同的 $Z_h=X_h^{-1}W_iX_h$ 及小范数界。每个关系的 $r$ 份新正交坐标上都放同一个 $Z_h$，则 (1) 的所有列仍与 $Z_h$ 交织。新色若没有旧链，则只由新增列和补块组成。补齐维数后每色至少有一条链，逐色按主稿串联，仍可把扰动做得任意小。新正交块的算子范数取最大值，不乘关系数。故主稿 (8) 成立，代表多项式属于 $z^{B_{n+1}}\mathbb C[z]$。后续复制延拓仍为首末嵌入的全部槽复制、新坐标取零。

按主稿 (12) 取扰动，$\delta_n$ 中的 $\mu_k$ 由下节在每个奇数层结束时确定。于是得到拟幂零严格压缩 $S$、同一代表族的主稿 (13)，且 $S$ 保持每个 $M_I$。最后一点对固定 $A_{i,n}$ 的向量先在更高有限层看保色，再取范数极限。

## 4. 以所有子集替代所有单色的检验

奇数层 $k$ 的检验条件改为 $\|x\|,\|y\|\le2$ 且
```math
 \min_{B\subseteq F_{k-1}}\max\{
 \operatorname{dist}(V_k^-x,A_{B,k-1}),\
 \|P_{A_{B,k-1}}V_k^+y\|\}\ \ge 1/k.                              \tag{7}
```
这里 $V^\pm$ 是主稿的 $\sqrt2$ 倍首末取槽映射。选 $B$ 为 $V_k^-x$ 的**代数**颜色支撑，则第一项为零，故第二项非零。若 $V_k^+y$ 正交于该支撑中的每个颜色，就正交于它们的和，矛盾。所以至少有一个匹配的颜色。按主稿 (7)、(11) 及有限维紧性得到 $\mu_k>0$。检验集为空时可置 $\mu_k=1$。

令 $N$ 是闭不变空间。定义 $I_0=\{i:M_{\downarrow i}\subseteq N\}$。由 (5) 知 $I_0$ 是理想，$M_{I_0}\subseteq N$。若严格，取单位 $v\in N\setminus M_{I_0}$。依 §5 先选有限层 $F_t$，令 $E=F_t\setminus I_0$，再在 $N^\perp$ 中避开有限个真闭子空间，得到同时检测 $E$ 的单位 $w$ 及统一下界 $c>0$：
```math
 \max\{\operatorname{dist}(v,M_I),\|P_{M_I}w\|\}\ge c
 \qquad(I\in\operatorname{Id}P).                                  \tag{8}
```
此处不要求 $w$ 检测所有缺失主理想，也不取理想族上的极小值。

取充分大的偶数 $m$，写 $n=m-1,\ k=m+1$。令 $x_0=P_m v,\ y_0=P_m w$。对每个 $B\subseteq F_m$ 用 (4)，$J^*x_0=P_n v,\ J^*y_0=P_nw$。因 $M_{I,n}\subseteq M_I$，
```math
 \operatorname{dist}(P_n v,M_{I,n})\ge\operatorname{dist}(v,M_I)-\|v-P_nv\|,\quad
 \|P_{M_{I,n}}P_nw\|\ge\|P_{M_I}w\|-2^{-n}-\|w-P_nw\|.
```
代入 (8)，对所有 $B$ 同时有
```math
 \max\{\operatorname{dist}(x_0,A_{B,m}),\|P_{A_{B,m}}y_0\|\}>3c/4. \tag{9}
```
此外可要求 $1/k<c/2$，且 $v,w$ 的第 $m$ 层截断误差均小于 $\alpha/4$，其中 $0<\alpha<\min(1/4,c/8)$。固定 $k$。

对 $l>k$ 取 $P_lv,P_lw$ 沿随机首末槽退回第 $k$ 层，至少一半的分支分别距 $x_0,y_0$ 小于 $\alpha$，这是主稿 §7 的均方估计。再作用 $V_k^-,V_k^+$ 至多把偏差放大至 $\sqrt2\alpha$。由于正交投影与距离都是 1-Lipschitz，(9) 对这些分支给出 (7)。每个好分支据此选择单位球中的算子，其余取零。由主稿 §7 的逐层合并和 §3 的代表误差，
```math
 \operatorname{Re}\langle q_l(S)v,w\rangle\ge
 \mu_k/2-\mu_k/32-2^{-l}-\|v-P_lv\|-\|w-P_lw\|>0
```
对充分大的 $l$ 成立，矛盾。故 $N=M_{I_0}$。由忠实性和分类，所得序同构自动保持任意交和闭并。证毕。

## 5. 不用 Baire 定理的有限见证

取上文的 $I_0,v$，令 $a=\operatorname{dist}(v,M_{I_0})>0$。因 $I_0\ne P$，先固定 $i_*\notin I_0$。再选一层 $t$，使 $i_*\in F_t$，且
```math
                \|v-P_tv\|+2^{-t}<a/2 .
```
写 $E=F_t\setminus I_0$。对任意 $I$ 满足 $E\cap I=\varnothing$，有 $M_{I,t}\subset M_{I_0,t}$。因为 $P_{M_{I,t}}v=P_{M_{I,t}}P_tv$，用 (6) 得
```math
 \operatorname{dist}(v,M_I)\ge
 \operatorname{dist}(v,M_{I,t})-\|(P_{M_I}-P_{M_{I,t}})v\|>a/2 .
```
此时 $E$ 非空。只须在 $N^\perp$ 中避开 **有限个** 真子空间 $M_{\downarrow i}^\perp\cap N^\perp$（$i\in E$），选出单位 $w$。若 $I$ 遇到 $E$ 中某个 $i$，则 $\|P_{M_I}w\|\ge\|P_{M_{\downarrow i}}w\|$。故 (8) 中的最小值可直接换为正下界
```math
 c_*=\min\left(\{a/2\}\cup\{\|P_{M_{\downarrow i}}w\|:i\in E\}\right).
```
此后再根据 $c_*,w$ 取更晚的 $m$，不再改变 $E,w$。这条证明只用 (6) 的一致估计，既不要求 Baire 定理也不需要在全部理想上取极小值。理想族紧性仍用于定理中另述的同胚性质。

## 6. 核对范围

[独立手审](../notes/countable-join-geometry-audit.md)核对了多列修正、统一投影估计、紧性与配对，以及第 3 节和有限格证明的接口。此处没有从强连续性推出算子范数连续性。对 $I\subsetneq I'$，正交投影的范数距离恰为一。

运行 `python -B -X utf8 operator-powers/check_countable_join.py` 可重建[精确有理数记录](countable-join-checks.json)。[程序](check_countable_join.py)在 $r=1,\ldots,6$ 的 24 个非标量模型上验证了逆序恢复、相消和交织，覆盖 504 个选列模式。另在三个斜坐标样例的 48 个子集上，分别给出 $(1-P_A)JP_M$ 与 $(1-P_M)J^*P_A$ 的 Frobenius 范数平方上界，由此对样例中的所有向量同时检验 (3) 和 (4)。

具体对照：在三点布尔格中，旧窗口只含顶元和前两个单点，新加入第三个单点。顶元的旧坐标与两个单点正交。只安排一、二元关系时，三个单点中任两者的并都达不到顶元，三者的列在旧顶元上的投影均为零，故该单位向量到三者和的距离为 1。保持原参数，只补一组“顶元小于等于三个单点的并”的列，距离平方就降至 $165888/97844889601<1/4096$。这排除了在这个窗口中只用二元关系来证明同一步的 (3)，不排除采用不同窗口或多步办法。这些单层算例没有检验无限维极限。

同一命令会重建 [Lean 记录](countable-join-lean.json)。[六条局部引理](CountableJoin.lean)验证首个缺失位置、逐段修正、列系数恢复、望远镜相消、匹配颜色与有限见证的离散逻辑。泛函延拓的解析界和闭不变空间分类不在这些引理内。
