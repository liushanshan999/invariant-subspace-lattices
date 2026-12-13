# 用两个 $L^1$ 检验同时分离 Jordan 坐标与理想

2026-12-13 · 候选手证。[原题第 8.7 问](https://aixiv.online/pdf/2612.04107#page=17)的无原子函数空间方向。本文重新选择[加权模型 §7](lp-join.md)的误差预算。基础输入为[多列几何 §§1–2](countable-join.md)、[链构造 §3](finite-join.md)、[合流提升 §§2–4](join-analytic.md)及其[加权版本](lp-join.md)。下文不使用原稿的无限维分类结论。

## 1. 候选定理与边界

在单位区间上取复值函数，配对为 $\langle x,w\rangle=\int xw$。称同时作用在 $L^1,L^\infty$ 上的相容线性算子为双端有界算子，记两范数之最大值为 $\|T\|_D$。设 $X$ 是 Banach 函数格，连续嵌入 $L^\infty\hookrightarrow X\hookrightarrow L^1$，且存在 $C_X<\infty$ 使
```math
                     \|T\|_{X\to X}\le C_X\|T\|_D
```
对所有双端有界算子成立。记 $X'$ 为积分对偶，即 $\sup_{\|x\|_X\le1}\int|xw|<\infty$ 的 $w$ 构成的空间。这里 $X'\subset L^1$。闭性取 $\sigma(X,X')$，在有限次直和上取乘积拓扑。

给定含零、至少两个元素的至多可数并半格 $P$，候选结论是：有**同一个**双端有界算子 $S$，$\|S\|_D<1$，在每个上述 $X$ 上均拟幂零；对每个非常数解析芽 $f$ 和每个 $m\ge1$，
```math
 \operatorname{Lat}_{\sigma(X,X')}J_m(f(S|_X))
 =\left\{\bigoplus_{a=1}^m(X\cap M_{I_a,L^1}):
 I_1\supseteq\cdots\supseteq I_m,\ I_a\in\operatorname{Id}P\right\}. \tag{1}
```
其中 $J_m(B)=1_m\otimes B+N_m\otimes1$，$N_m$ 的第一条上副对角为一，其余为零。$M_{I,L^1}$ 是有限层 $M_{I,n}$ 并集的 $L^1$ 闭包。严格区间的商均无限维。若 $C_X=1$，同一 $S|_X$ 也是严格压缩。

* 若 $X$ 范数序连续，则 (1) 是全部范数闭不变空间。事实上，每个连续泛函在指示函数上给出绝对连续的可数可加测度（用序连续性处理余集），在有限分割上选相位知其全变差有限。由 Radon–Nikodym 得密度；用简单函数、相位及单调逼近得积分对偶界，再由序连续性得到表示。
* $X=L^\infty$ 时只分类弱星闭不变空间。两元格时，任取非零向量，其多项式轨道的范数闭包可分，必为非零真不变空间，因为 $L^\infty$ 有不可数个两两距离一的区间指示函数。故这里**不能**把弱星闭换成范数闭。

## 2. 双端压缩的重排估计

写 $x^*$ 为 $|x|$ 的递减重排，$H(x,w)=\int_0^1 x^*(s)w^*(s)\,ds$。对任意 $x,w\in L^1$ 及 $\|T\|_D\le1$，
```math
 \int |(Tx)w|\le H(x,w),\qquad H(Tx,w)\le H(x,w).                  \tag{2}
```
第一步，对质量 $s$ 的任意集合，将 $x$ 在高度 $h$ 截断，分别使用两端范数，得
```math
 \int_0^s (Tx)^*\le\inf_{h\ge0}\big(sh+\int (|x|-h)_+\big)=\int_0^s x^* .
```
首式左侧是该质量上积分的上确界（取上水平集并在等值集上补齐），右侧在 $h=x^*(s)$ 取到，端点取极限。对 $w^*$ 的各个上水平集积分即得第二个不等式；改对 $|w|$ 的上水平集积分即得第一个。未假定 $T$ 为正。

若 $x\in X,w\in X'$，则 $H(x,w)\le C_X\|x\|_X\|w\|_{X'}$。证明：先从下方取 $|x|,|w|$ 的非负简单函数。把两者各自从大到小排，合并两种累积质量的断点，在原区间上分别切出对应的等质量小块。取第一列各块的平均值送到第二列对应块，得到双端压缩。简单函数的重排乘积积分等于这样传送后的配对，故有上述上界。再单调逼近，用两重层蛋糕公式 $\int\!\int \min(\mu\{|x|>s\},\mu\{|w|>t\})\,ds\,dt$ 即得结论。

**配对尾界。** 若 $\|T_j\|_D\le C$ 且 $\|T_j x\|_1\to0$，则对固定的 $H(x,w)<\infty$ 有
```math
 |\langle T_j x,w\rangle|
 \le R\|T_j x\|_1+C\int_0^1 x^*(s)(w^*(s)-R)_+\,ds\longrightarrow0. \tag{3}
```
先取大 $R$，再取大 $j$。这是对截断的 $w$ 及其余项分别用初等界和 (2)。对一族 $T_j$，只要两前提一致，结论也一致。特别是 $P_l$ 为加权模型的条件平均兼截断时，$U(1-P_l)$ 对全部双端压缩 $U$ 满足上述一致条件。这里没有用 $P_lx\to x$ 的 $X$ 范数收敛。

**同一转置。** 先在 $w\in L^\infty$ 上定义 $T^\natural w=(T|_{L^1})^*w$，取复线性对偶。除最大范数界外，还有
```math
 \|T^\natural w\|_1=\sup_{\|z\|_\infty\le1}|\langle Tz,w\rangle|
 \le \|T\|_{\infty\to\infty}\|w\|_1.
```
故唯一延拓到 $L^1$，且 $(T^\natural|_{L^1})^*=T|_{L^\infty}$：固定有界 $z$，用有界截断逼近 $w\in L^1$ 即得。两次转置是原算子，故 $\|T^\natural\|_D=\|T\|_D$。在 $X'$ 上有 $\|T^\natural w\|_{X'}\le\|T\|_{X\to X}\|w\|_{X'}$：对有界密度把 $x$ 乘上适当相位后用积分配对，对一般密度先截断、取 $L^1$ 收敛的几乎处处收敛子列，再用 Fatou。对 $x\in X,w\in X'$，令 $x_h=x1_{\{|x|\le h\}}$。等式 $\langle Tx_h,w\rangle=\langle x_h,T^\natural w\rangle$ 左侧用 (3) 于 $T1_{\{|x|>h\}}$（指先乘指示函数再作用 $T$），右侧用支配收敛。这证明 $T$ 在指定弱拓扑下连续。

对质量矩阵分别为 $D_a,D_b$ 的源、靶，有限层转置为 $U^\natural=D_a^{-1}U^{\mathsf t}D_b$。特别地 $J^\natural=R$，逐槽复制的质量比例在转置时相消，故 $\rho(U)^\natural=\rho(U^\natural)$。在任意更高有限层验证配对，先固定一侧阶梯函数，再用条件平均逼近另一侧，即得 $(\widehat U)^\natural=\widehat{U^\natural}$ 于 $L^1$。算子范数极限保留此式。对 $1\le p<\infty,\ 1/p+1/q=1$，由前段的配对恒等式，$(T|_{L^p})^*=T^\natural|_{L^q}$，包含 $p=1$。这只用同一函数值实现，不声称 $T|_{L^1}$ 与 $T^\natural|_{L^1}$ 相等。

## 3. 同时有界的修正投影

用[加权模型 §7](lp-join.md)，预先固定初层总质量 $1/2$，从第 $j-1$ 层到第 $j$ 层恰好新增 $2^{-j-1}$（$j\ge1$）。内部各槽有正质量；有补块和关系列时，各分一半预算给内部槽及槽外坐标，同类中均分，槽内按旧质量比例分配。没有槽外坐标时全给内部槽。首末槽各取旧质量一半。总质量恰为 1，各层检验使用的绝对质量不依赖未来参数。记标准回缩为 $R_j:K_j\to K_{j-1}$，两端取平均，其余置零。对理想 $I$ 定义
```math
 L_{I,j}z=R_jz-
 \sum_{\lambda=(i,C)}R_j^{\rm old}X_\lambda
             \sum_{s<h_\lambda} z_{\lambda,s}.                    \tag{4}
```
这里 $R_j^{\rm old}$ 只作用于旧槽，$h_\lambda$ 是 $C$ 中首个不属 $I$ 的位置；若 $C\subseteq I$，整组略去。无新列时求和为空。该式就是[首缺修正](countable-join.md)的转置，定义在整个空间，不必先挑一个湮灭泛函。

对每个选中列逐项代入：缺位之前的首列恰好抵消旧分量，中间列相消，缺位之后的新坐标均未计入。整组入选时 $i\in I$，旧分量回缩已属旧理想。故
```math
 L_{I,j}M_{I,j}\subseteq M_{I,j-1},\qquad L_{I,j}J=1,\qquad
 \|L_{I,j}-R_j\|_D\le\beta_j .
```
末式由 [$L^p$ 稿 (2)](lp-join.md) 两个端点及三角不等式得到；其中同一关系的各份坐标等质量。令
```math
 Q_{I,n}=\lim_{l\to\infty} L_{I,n+1}\cdots L_{I,l}P_l,\qquad
 b_n=\prod_{j>n}(1+\beta_j)-1.
```
相邻差至多 $\beta_{l+1}\prod_{n<j\le l}(1+\beta_j)$，因为 $R_{l+1}P_{l+1}=P_l$。故在双端算子范数下收敛，$\|Q_{I,n}-P_n\|_D\le b_n$。在 $K_n$ 上它是恒等，值域为 $K_n$。任一固定有限层理想上的值从足够高层起稳定且属于 $M_{I,n}$，故
```math
 Q_{I,n}M_{I,L^1}\subseteq M_{I,n},\qquad M_{I,L^1}\cap K_n=M_{I,n}.   \tag{5}
```

由 (3)，$Q_{I,n}x\to x$ 于 $\sigma(X,X')$：双端一致有界，在 $L^1$ 逐向量收敛。反向包含用 $M_{I,L^1}$ 的 $L^\infty$ 湮灭泛函，它们都在 $X'$。故
```math
 M_{I,X}:=\overline{\bigcup_n M_{I,n}}^{\,\sigma(X,X')}
          =X\cap M_{I,L^1}.                                          \tag{6}
```
特别地 $M_{I,\infty}^{w^*}=L^\infty\cap M_{I,L^1}$。[端点初审](../notes/weakstar-endpoint-audit.md)的最小质量条件是另一种估计的充分条件，本证不需要它。

[多列闭并估计](lp-join.md)在 $p=\infty$ 可用：对偶数层 $j$，$B\subseteq F_j,\ I=\downarrow\bigvee B$，每个 $z\in M_{I,j-1}$ 都有
```math
                 z_B\in A_{B,j},\quad
                 \|z_B-z\|_\infty\le\beta_j\|z\|_\infty .          \tag{7}
```
固定低层向量后让 $j\to\infty$，得到纯色稠密及有限闭并公式。由 (5) 的精确交，每个漏掉的颜色均在商中注入任意大的有限维空间；这也给出序忠实。

## 4. 只依赖两个 $L^1$ 范数的有限测试

在奇数层 $k$ 构造完成时，取 $1\le m\le k+1$。把向量和泛函密度均写成函数值坐标，$V^\pm$ 分别取首、末槽原值。令
```math
 D_j(u,v)=\min_{B\subseteq F_j}\max\!\left\{
   \operatorname{dist}_1(u,A_{B,j}),\
   \sup_{\substack{z\in A_{B,j}\\ \|z\|_\infty\le1}}|\langle z,v\rangle|
 \right\}.
```
对 $x,y\in K_k^m$，测试条件为
```math
 \sum_b\|x_b\|_1,\ \sum_a\|y_a\|_1\le 8,\qquad
 \max_{a\le b}D_{k-1}(V^-x_b,V^+y_a)\ge 1/k .                      \tag{8}
```

选一对见证 $a\le b$，再用输入 $V^-x_b$ 的代数颜色支撑作 $B$，第一项为零。于是有一色输入首槽非零、输出泛函在同色末槽不恒零。输出在该槽的积分多一个非零因子 $1/2$，不影响非零性。由[整数分离 §6](join-analytic.md)得到一条上对角线和一个该色的高次幂，整体调相、缩放后配对实部为正。注意这里只需**匹配一种颜色**，无须 $\langle V^-x_b,V^+y_a\rangle\ne0$。在有限维紧集 (8) 上取最小值得
```math
 \max_{0\le t<m,\ U\in(\mathcal W_k)_1}
       \operatorname{Re}\langle (N_m^t\otimes U)x,y\rangle
          \ge \nu_{k,m}>0 .                                       \tag{9}
```
单位球取加权稿的统一算子范数，空测试集置 $\nu=1$。每个 $D_j$ 对两个变量的 $L^1$ 误差都是 1-Lipschitz，故紧性不牵涉未来各层的最小质量。

取[合流稿 §4](join-analytic.md)的 $\delta_n$ 再与
```math
  2^{-n-7}\min\big(\{1\}\cup\{\nu_{k,m}/m:
            k\le n\text{ 奇},\ 1\le m\le k+1\}\big)
```
取小。系数全部已知之后再选下一步。特别是 $m\sum_{j\ge k}\delta_j<\nu_{k,m}/32$。有限矩阵复制延拓先在 $L^1$ 取极限，对有界输入由 $P_n$ 的一致最大范数界及 $L^1$ 收敛保留最大范数界。因此复制延拓保双端范数、保乘；合流稿 (3)、(8) 对双端范数成立。极限 $S$ 的 $d_n$ 次幂满足 $\|S^{d_n}\|_D\le2^{-(n+1)d_n}$，故在每个 $X$ 上拟幂零。每个 $M_{I,L^1}$ 由有限层保色和 $L^1$ 极限保持，故 (6) 及其嵌套直和给出 (1) 的充分性。

## 5. 一个向量和一个泛函足以检测额外空间

设 $Y$ 为左侧的不变空间。令
```math
 I_a=\{i\in P:e_a\otimes M_{\downarrow i,X}\subseteq Y\}.
```
由 (6)、(7) 及 $Y$ 的闭性，它们是理想，且 $\bigoplus_a M_{I_a,X}\subseteq Y$。如果对每个 $x\in Y$ 和每个 $a\le b$ 都有 $x_b\in M_{I_a,L^1}$，则取 $a=b$ 给出等号，再取 $e_b\otimes M_{I_b,X}$ 得 $I_b\subseteq I_a$。否则固定这样一对 $a\le b$ 及 $x\in Y$，满足
```math
                  d=\operatorname{dist}_1(x_b,M_{I_a,L^1})>0 .
```
先将 $x$ 缩放至 $\sum_b\|x_b\|_1\le1,\ \sum_b\|x_b\|_X\le1$，$d$ 取缩放后之值。取足够大 $r$ 使 $E=F_r\setminus I_a\ne\varnothing$ 且
$\|x_b-P_rx_b\|_1+2b_r<d/2$。若理想 $I$ 避开 $E$，则
```math
                         \operatorname{dist}_1(x_b,M_{I,L^1})\ge d/2 .
```
否则有 $\|x_b-z\|_1<d/2,\ z\in M_{I,L^1}$，因 $d\le1$ 知 $\|z\|_1<2$。由 (5)，$Q_{I,r}z\in M_{I_a,r}$，而其到 $x_b$ 的距离至多 $\|x_b-P_rx_b\|_1+\|x_b-z\|_1+2b_r<d$，矛盾。

对每个 $i\in E$，由 (6) 有有限层的 $z_i\in M_{\downarrow i,s}$ 满足 $\|z_i\|_\infty=1,\ e_a\otimes z_i\notin Y$；可取同一 $s$。由弱闭分离及有限个真子空间不能覆盖复向量空间，选一个 $y\in(X')^m$ 湮灭 $Y$，使 $c=\min_i|\langle z_i,y_a\rangle|>0$。缩放 $y$ 使
```math
        \sum_a\|y_a\|_1\le1,\qquad \sum_{a,b}H(x_b,y_a)\le1 ,
```
其中 $c$ 同样按缩放后取。这一步只须对给定的有限个向量对控制 $H$。

对充分大的偶数 $j>s$ 以及任意 $B\subseteq F_j$，令 $I=\downarrow\bigvee B$。若 $I$ 避开 $E$，则 $A_{B,j}\subset M_{I,L^1}$ 给出距离下界 $d/2$。否则选 $i\in I\cap E$，由 (7) 及 $\|y_a\|_1\le1$ 得检测下界 $(c-\beta_j)/(1+\beta_j)$。于是用同一公式把 $D_j$ 的两输入允许取在整个 $L^1$ 上，有
```math
 D_j(x_b,y_a)\ge \min(d/2,c/2)=:\theta>0
 \quad(j\text{ 充分大且为偶数}).                                  \tag{10}
```
这一步把标量格分类与 Jordan 坐标分解并成了一次检验。

## 6. 从平均到分离多项式

将 $P_lx,P_ly$ 从 $l$ 层按同一串独立公平符号退回奇数层 $k\le l$，得 $x^\omega,y^\omega$。函数值坐标中每次均只取相应端槽，不乘系数。两端质量各减半，故
```math
 \mathbb E\|V^\omega z\|_1\le\|z\|_1,\quad
 \mathbb E\|V_k^\pm V^\omega P_lu-P_{k-1}u\|_1
       \le 2\|u-P_{k-1}u\|_1 .                                     \tag{11}
```
第二式先减去逐层精确恢复的旧向量，再对指定一端付出因子 2。

固定足够大的奇数 $k$，令 $m\le k+1,\ 1/k<\theta/2$。由 (11)，两组分支总范数超过 8 的概率合计至多 $1/4$。指定首槽的 $x_b$ 及指定末槽的 $y_a$ 到原函数的两项 $L^1$ 误差和，其期望至多
```math
 3\big(\|x_b-P_{k-1}x_b\|_1+\|y_a-P_{k-1}y_a\|_1\big)<\theta/8 .
```
由 Markov 界，误差和达到 $\theta/2$ 的概率小于 $1/4$。因此对全部 $l\ge k$，至少一半分支由 (10) 满足 (8)。这里没有估计分支上的两个 $X$ 或 $X'$ 范数，也没有把两个 $L^1$ 小误差相乘。

**叶内检验和叶外合并。** 记 $B_\omega=V_{k+1}^{\omega_{k+1}}\cdots V_l^{\omega_l}$，空路为恒等。检验 (8) 读的是 $V_k^- B_\omega P_l x_b,V_k^+ B_\omega P_l y_a$。由 (9) 选到的是作用在整个 $K_k$ 上的 $U$，其下界针对 $\langle(N_m^t\otimes U)B_\omega P_l x,B_\omega P_l y\rangle$，这里对直和逐坐标取槽。两者之间用的是链幂的唯一命中，并没有把 (8) 的两项相乘或拿它们的交叉配对当作 (9) 的值。

每条好分支在选定的第 $t$ 族放入这个 $U_{\omega,t}=U$，其余族及坏分支均放零。对每族从 $k$ 向 $l$ 逐步作精确的两端直和，得到 $D_{l,t}$。每一步
```math
 \langle\Delta(U,V)z,w\rangle=
 \tfrac12\big(\langle UV^-z,V^-w\rangle+\langle VV^+z,V^+w\rangle\big),
```
因此对任意 $z,w\in K_l$，按 $l-k$ 归纳有
```math
 \langle D_{l,t}z,w\rangle_l
 =2^{-(l-k)}\sum_{\omega}\langle U_{\omega,t} B_\omega z,B_\omega w\rangle_k.
 \tag{11a}
```
起点 $l=k$ 是一个叶算子本身；归纳步按最外层 $\omega_l$ 分组，两侧取相同符号，各付一次 $1/2$。式中从未合并 $k-1\to k$，因而没有要交换的输出路径。将 (11a) 用在每一对 $b=a+t$ 再相加，得 $\sum_t N_m^t\otimes D_{l,t}$ 在 $P_lx,P_ly$ 上的实配对至少为 $\nu_{k,m}/2$。同时用合流稿 (3) 的第零行和恒等芽作近似合并，得单位球中 $U_{l,t}$ 满足 $\|U_{l,t}-D_{l,t}\|_D\le\sum_{j=k}^{l-1}\delta_j$。这是因为两端直和的误差取最大值。

先令 $f$ 减去常数并除首项系数。对足够大 $l$ 它属于当步函数类。在第 $l\to l+1$ 步把第 $t$ 行两端均指定为 $U_{l,t}$（$t<m$），更高行置零。合流稿 (3)、(8) 给**同一个**多项式 $q_l$，令 $G_{l,t}=q_l^{[t]}(f(S))$，则
```math
 \|G_{l,t}-\widehat{\Delta(D_{l,t},D_{l,t})}\|_D
       \le \sum_{j=k}^{l}\delta_j+2^{-l-1}.                         \tag{12}
```
记式 (12) 左侧的模型算子为 $A_{l,t}=\widehat{\Delta(D_{l,t},D_{l,t})}$，它是双端压缩，在 $K_l$ 上正好等于 $D_{l,t}$。故
```math
 \langle A_{l,t}P_lx_b,y_a\rangle
          =\langle D_{l,t}P_lx_b,P_ly_a\rangle .
```
由 (2)、(12) 及 $\sum_{a,b}H(x_b,y_a)\le1$，将模型换成 $G_{l,t}$ 时在原输入上的误差至多 $m(\sum_{j=k}^l\delta_j+2^{-l-1})$。由 (3) 将 $A_{l,t}P_lx_b$ 换成 $A_{l,t}x_b$ 时误差和为 $o_l(1)$，允许模型随 $l$ 改变。于是有限 Taylor 公式给出
```math
 \operatorname{Re}\langle q_l(J_m(f(S)))x,y\rangle
 \ge\nu_{k,m}/2-m\Big(\sum_{j=k}^l\delta_j+2^{-l-1}\Big)-o_l(1)>0
```
对固定 $k$ 后充分大的 $l$ 成立。与 $Y$ 不变、$y$ 湮灭 $Y$ 矛盾。若原芽为 $g=c+\lambda f$，则 $J_m(g(S))$ 与 $c+\lambda J_m(f(S))$ 由对角矩阵 $\operatorname{diag}(1,\lambda,\ldots,\lambda^{m-1})$ 相似（左乘此矩阵，右乘其逆）；该矩阵及逆保持所有列出的坐标空间。故 (1) 对原芽同样成立。

## 7. 逆序格与交换算子

**逆序实现。** 在 $L^1$ 上取 $T=S^\natural$。由 §2，$T^*=S|_{L^\infty}$，不是把 $S|_{L^1}$ 当成自己的加权转置。写
```math
 Z_I=\{w\in L^1:\langle x,w\rangle=0\quad(x\in M_{I,\infty}^{w^*})\}.
```
取湮灭子给出范数闭空间与对偶中弱星闭空间之间的反序双射，且不变性对应到伴随的不变性。$J_m(f(T))^*$ 反转坐标后等于 $J_m(f(S|_{L^\infty}))$，因为取线性对偶且幂级数范数收敛。故
```math
 \operatorname{Lat}J_m(f(T))=
 \left\{Z_{I_m}\oplus\cdots\oplus Z_{I_1}: I_1\supseteq\cdots\supseteq I_m\right\}.
```
特别是 $m=1$ 时，$S|_{L^1}$ 与 $T$ 分别实现 $\operatorname{Id}P$ 和它的逆序格。严格区间仍为无限维：对两个嵌套的 $Z$，商的对偶为对应弱星闭湮灭子之商。例如取 $P=\{0,1,2,\ldots\}$ 及最大值作并，两个格依次是 $\omega+1$ 和 $(\omega+1)^{\mathrm{op}}$；前者零元有紧邻后继、顶元无紧邻前驱，后者正好相反。

同理可在每个 $X$ 上以 $X\cap Z_I$ 代 $Z_I$，取 $\sigma(X,X')$ 闭性。理由是 §§2–6 的正向证明也适用于对偶对 $(X',X)$：两边均夹在 $L^\infty,L^1$ 之间，双端有界算子保持两边，$H$ 对称，且有界函数足以分离 $L^1$ 闭空间。§5 的弱闭分离只需所指定的对偶对。因此 $S|_{X'}$ 的 $\sigma(X',X)$ 闭列表是 $X'\cap M_{I,L^1}$ 的嵌套直和。它们在 $X$ 中的湮灭子由 (6) 的有限层稠密性恰为 $X\cap Z_I$；转置和反转坐标即得结论。此处不假定 $X=X''$。

**保持弱闭空间的交换子。** 在 (1) 的情形，若有界算子 $R$ 与所讨论的 Jordan 块交换，且在 $\sigma(X,X')$ 下连续，则每个列出的空间都被 $R$ 保持。证明不需要格上的距离拓扑：先说明每一色的成员资格对可逆小扰动局部不变。固定 $i\ne0$，取 $i\in F_n$ 及一个非零 $z\in A_{i,n}$。若 $i\notin I$，由 (5) 得
```math
 \operatorname{dist}_1(z,M_{I,L^1})\ge
 \frac{\min_{B\subseteq F_n,\ i\notin B}\operatorname{dist}_1(z,A_{B,n})}{1+b_n}>0 .
```
分子为正由代数直和及有限性。用嵌入 $X\hookrightarrow L^1$ 即得 $X$ 范数下的统一正间隔。在给定轴上放置 $z$，用最大值直和范数；若 $V$ 把一个列出的空间可逆地送到另一个，且 $V,V^{-1}$ 都充分接近恒等，则两空间中该轴的 $i$ 成员资格必相同。

对实数 $t$，$e^{tR}$ 及其逆弱连续：转置保持 $X'$，而积分对偶作为 $X^*$ 的子空间范数闭（密度范数等于泛函范数，Cauchy 列先在 $L^1$ 中取极限再用 Fatou）。故 $e^{tR}Y$ 仍在列表中。对每一轴每一色，以上间隔使成员资格随 $t$ 局部恒定，因实线连通而恒定。于是路径恒定，在零点求导即可。范数序连续时此结论适用于全部有界交换子；这条路径证明在 $L^\infty$ 上只处理弱星连续交换子。对 $T$ 的范数闭列表，任一有界交换子取伴随后弱星连续，同样得到全部超不变性。

## 8. 加强选参：全部有界交换子

以下结论使用**额外的几何小量**。它加强[端点手审 §§6–7](../notes/dual-endpoint-recheck.md)的相对估计：把一个小限制范数改成整个双端算子的小扰动，从而免去在斜子空间上插值。对正向 $S$ 及逆向 $T$，(1) 和 §7 所列空间都被相应 Jordan 块的**每个有界交换子**保持，甚至当 $X=L^\infty$ 且交换子不弱星连续时。此断言不分类列表之外的范数闭空间。

**准备。** 在 (8) 的 $m=1$ 测试里，最大值可以只在单色目标上取：§4 的证明确实只用了匹配色。令 $\mu_k\le1$ 为这种最大值的统一正下界，纳入 §4 的预算，使
```math
 d'_k=\sum_{j\ge k}\delta_j\le 2^{-k-6}\mu_k .
```
新层 $j+1$ 的几何预算另要求 $\sum_\lambda r_\lambda\|X_\lambda\|_D\le\delta_j$，此处取从相应新坐标块到全体旧槽的两个范数。只须在相似变换选好后整体缩小，再选 $\eta_\lambda$。奇层的匹配色可限制如下：若输出密度在整层消去 $M_{I,k}$，必须在 $I$ 外取；若输入纯属某个色，则只能取此色。为避免“最大值”选中无首末配对的色，第一种情况只须观察 $I$ 内目标配对全为零，第二种情况其余目标作用全为零。

**把精确模型改为消去整个理想。** 假定 $k$ 层所有叶目标都在 $M_{I,k}$ 上为零。对每个 $j\to j+1$，把 (4) 中的 $R_{j+1}^{\rm old}$ 换成旧槽上的恒等，得到从新层到全体旧槽的 $B_{I,j+1}$。若 $\Pi$ 是普通旧槽截取，则
```math
 \|B_{I,j+1}-\Pi\|_D\le\delta_j,\quad B_{I,j+1}|_{\rm old}=1,\quad
 B_{I,j+1}M_{I,j+1}\subseteq M_{I,j}^{D}.
```
在 §6 的**精确模型**中，每次两端合并、最后一次等端放置及其后每次全槽复制都把 $\Pi$ 换成 $B_{I,j+1}$，即先作此修正，再把各个旧算子按所需槽排列。修正模型逐层消去对应理想。若前一层各节点到原模型的最大双端误差为 $e_j$，则
```math
             e_{j+1}\le (1+\delta_j)e_j+\delta_j,\qquad e_k=0 .
```
因为原节点范数至多一、槽直和范数取最大值。故 $e_j\le e^{d'_k}-1\le2d'_k$。进入全槽复制后在每个旧层上的作用保持不变，因修正固定旧槽且复制与 $J$ 交织。由 $L^1$ 稠密性和 §4 的最大范数传递得到极限 $\widetilde A_l$，消去 $M_{I,L^1}$，且距原模型 $A_l$ 的双端误差至多 $2d'_k$。若反过来所有叶目标的**值域**落入 $M_{I,k}$，根本无需修正：旧理想的所有槽都在新理想内，所以 $A_l(L^1)\subseteq M_{I,L^1}$。

**正向与逆向的检测。** 取 $A=f(S|_X),\,Y=M_{I,X}$ 或 $A=f(T|_X),\,Y=X\cap Z_I$。给定 $v\in X\setminus Y$，可将其缩小一个固定正倍数。下面证明存在固定 $w\in X'$，对任意充分大的奇数 $k$ 和 $t=0,1$，有多项式列 $q_l$ 满足
```math
 \begin{aligned}
 \liminf_l\operatorname{Re}\langle q_l^{[t]}(A)v,w\rangle&\ge\mu_k/3,\\
 \limsup_l\|q_l^{[t]}(A)|_Y\|&\le3 C_X d'_k,\\
 \|q_l^{[1-t]}(A)\|&\to0 .
 \end{aligned}                                                      \tag{13}
```
正向按 §5 对 $x=v$ 和参考理想 $I$ 取 $w$ 湮灭 $Y$ 并检测缺色见证。具体地，若 $i\notin I$，由 (5) 取有限层非零纯色 $z_i$，它不在 $Y$ 内，故可作 §5 的有限分离。令 $E_\omega$ 逐层将 $K_k$ 向量只放到指定端槽。则 $E_\omega M_{I,k}\subseteq M_{I,l}$，且
```math
 \langle z,B_\omega P_lw\rangle_k
 =2^{l-k}\langle E_\omega z,w\rangle_l=0\qquad(z\in M_{I,k}).
```
右侧指在整个区间上的积分。于是任一仅作用在 $I$ 内一色的叶目标实配对为零，好分支选出的正配对单色目标一定在 $I$ 外，故消去 $M_{I,k}$。

逆向因 $v\notin Z_I$，由 (6) 可取 $i\in I$ 及某个有限层的纯色 $w\in A_{i,s}$ 使 $\langle w,v\rangle\ne0$。在正向塔中改用输入 $w$、输出密度 $v$。按 §§5–6 缩放两者。对充分大 $j$，若 $i\le\bigvee B$，(7) 用 $w$ 给检测正下界；否则 $w\notin M_{\downarrow\bigvee B,L^1}$，且到这批空间有统一正距离，见 §7 的纯色间隔。故同样有 (10)。输入在每条分支都精确恢复为旧纯色 $w$，于是叶目标值域均在 $M_{I,k}$ 内，模型的转置消去 $Z_I$。

两向均按 §6 用标量测试，最后一次合流只把指定的第 $t$ 行给模型，另一行指定为零。由 (12)，指定行相对原模型的双端误差至多 $d'_k+2^{-l-1}$，另一行至多 $\delta_l+2^{-l-1}$。对 $f=c+\lambda F$，用 $\lambda^t q_l^0((z-c)/\lambda)$，则指定行不变，另一行误差乘固定因子 $|\lambda|^{2t-1}$。在逆向使用双端转置，范数不变。正配对由 §6 同一尾界得到；限制范数则用上段消去理想的模型与插值常数。于是得 (13)。

**交换子的后果。** 若 $B$ 有界且 $AB=BA$，但 $x\in Y,\ Bx\notin Y$，同比缩小 $x$ 后取 $v=Bx$。由 (13) 的 $t=0$，
```math
 \mu_k/3\le 3C_Xd'_k\,\|B\|\|x\|_X\|w\|_{X'} ,
```
而 $d'_k/\mu_k\to0$，矛盾。若 $[A,B]=C,\ [A,C]=0$，且 $Cx\ne0$，在零空间上取 $t=1,v=Cx$（正向 $I=\{0\}$，逆向 $I=P$）。固定 $k$，由 $[q_l(A),B]=q_l'(A)C$ 及 $\|q_l(A)\|\to0$ 与 (13) 矛盾。故 $C=0$。这里只排除**有界** $B$。

若 $R$ 与 $J_m(A)$ 交换，则
$[A,R_{ab}]=R_{a,b-1}-R_{a+1,b}$，越界取零。按 $b-a$ 递增归纳，右边与 $A$ 交换，故为零。于是 $R$ 是上三角 Toeplitz 块矩阵，各块均与 $A$ 交换，反向显然。由嵌套性和单块保持性，所列各空间均超不变。没有对任意传递算子或闭无界交换子作推论。

## 9. 核查范围

用 `python -B -X utf8 operator-powers/check_paired_test.py` 重建[有理数检查](paired-test-checks.json)和 [Lean 记录](paired-test-lean.json)。[程序](check_paired_test.py)中 24 组模型在叶内把首槽的第一坐标送到末槽的第二坐标，原来的交叉内积为零，作用后为正。深度 0 至 5、Jordan 阶数 1 至 4 的直接配对与 (11a) 一致；非零深度的 20 组交换外层路径都得到错误结果。它们是秩一叶模型，不是完整的幂零链。另有 3,888 项加权转置，普通转置在其中 3,692 项给错结果。

[五条 Lean 引理](PairedTest.lean)包括 `samePath`：假设单步平均恒等式，对任意有限深度，递归合并等于两侧取同一路径后对叶值求平均。用统一类型表示各层（可取层的带标号不交并）。未形式化单步积分、链幂分离、无穷层极限、弱闭分类或 §8 的加强。另见[分支复核](../notes/paired-branches-audit.md)和[端点复核](../notes/dual-endpoint-recheck.md)，两者仅涉及部分接口。原题和适用空间见[文献记录](gap-literature.md)，[序列空间](sequence-branches.md)另论。
