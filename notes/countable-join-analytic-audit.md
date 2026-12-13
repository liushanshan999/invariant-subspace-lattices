# 可数并半格的解析函数加强：转移审读

> AI-assisted supplementary derivation. This is not external peer review.

2026-12-13。审查问题：能否把 `countable-poset.md` §§3–4 的“全部非常数解析芽保留同一不变格”移到 `countable-join.md`，使每个固定的 $f(S)$ 仍有 $\operatorname{Lat}f(S)=\operatorname{Lat}S\cong\operatorname{Id}P$。本审读只核代数、有限层和误差预算接口，不把当前可数并半格定理的陈述扩大为已证结果。

## 1. 插值的代数条件

第 $n$ 层令 $A=n+1,\ p=p_n,\ B_n=2pA$，令 $d_n>B_{n+1}+1$ 是 $1,\ldots,A$ 的公倍数（初层也按此重新选取）。取 $d_nD\ge 2d_n^2+B_{n+1}$。奇数新层可增大槽数 $D$ 满足下一层所有整除及维数条件，偶数新层也可在各色补齐后再补相同数目的零链。端点直接从
```math
 u_1,\ldots,u_{2p}=1,\frac12,\ldots,\frac1{2p}
```
取值，分别标记每色的首、末槽；不需要 `countable-poset.md` 用来分离坐标的 $c_i$。对归一芽 $f(z)=z^h\phi(z)$、$1\le h\le A$、$\phi(0)=1$，以及 $B_n\le e<d=d_n$，取
```math
 r_0=(e-1)\bmod h+1,\quad r=r_0+hs\ (0\le s<2p),\quad
 a=(e+(d-1)r)/h .
 ```
因 $h\mid d$，$r\equiv e\pmod h$，故 $a$ 是正整数。且 $1\le r\le2ph\le B_n\le e$，所以 $0\le e-r<d$。若 $W^d=\epsilon y$，理想模型内部槽的 $y$ 为零、端点为 $uT$，则
```math
 \epsilon^{-r} f(W)^a
 =W^{e-r}y^r\phi(W)^a
```
经 $W\mapsto x=T^{\oplus D},\ y\mapsto Z$ 代换后，在端点 $u$ 上为 $u^r T^e\phi(T)^a$。只有 $y$ 的代换带端点因子。固定 $e$，上述 $2p$ 列去掉非零因子 $u^{r_0}$ 后为 Vandermonde 矩阵
```math
 \big((u^h)^s\big)_{u,\ 0\le s<2p}.
```
所有 $u>0$ 且互异，所以节点 $u^h$ 也互异，矩阵可逆。由于 $\phi(T)^a=1+O(T)$，从 $e=B_n$ 到 $d-1$ 逐阶消元可匹配每个颜色的首、末目标，内部槽各项本来就为零。

同一 $a$ 不会在不同的 $(e,r)$ 重复：若 $a(e,r)=a(e',r')$，则 $e-e'=(d-1)(r'-r)$；而 $B_n\ge2$ 给 $|e-e'|\le d-1-B_n<d-1$，故必有 $r=r'$、$e=e'$。最小 $S$-次数满足 $ha=e+(d-1)r\ge B_n+d-1$，因此只要预先选 $d_n\ge B_{n+1}-B_n+1$，就有 $q(f(S_{n+1}))\in S_{n+1}^{B_{n+1}}\mathbb C[S_{n+1}]$。

准确的同余可解条件是 $\gcd(h,d-1)\mid e$。令 $d$ 为 $1,\ldots,A$ 的公倍数是充分条件，且覆盖所有 $h\le A$ 与 $e$。不可省去这个可解性检查；例如 $h=2,d=13,e=5$ 无解。对本构造的正互异端点，Vandermonde 不发生节点碰撞；复端点若允许 $u_i^h=u_j^h$，则该步可能失败。

## 2. 从理想模型回到循环幂零链

每个旧颜色各自应用 `finite-join.md` §3 的两端循环幂零扩张。全体 $2p$ 个端点一起编号，但每个色的链仍独立构造。所得一个共同多项式 $q$ 在所有旧颜色的首、末槽上分别逼近所指定目标，在内部槽上逼近零；这正是后续配对论证需要的“首末端算子族”。

对固定阶段 $n$，$\phi$ 的系数限制 $|\phi_j|\le A^j$ 虽是无限列，但理想模型的插值只依赖有限阶系数。它们构成有限个闭圆盘之积；$h\le A$ 也只有有限种。因此逆 Vandermonde 矩阵和逐阶消元产生的组合系数有与 $D,\epsilon,\tau$ 无关的阶段一致上界。此处尚未乘入 $\epsilon^{-r}$。

**统一扰动估计。** 若 $X,Y$ 均为压缩，$X^b=0,\ \rho=\|Y-X\|,\ b A^b\rho\le1/2$，记
```math
 M=2\sum_{j=0}^{b-1}A^j,\qquad C=\sum_{l=1}^{b-1}lA^l+bA^b M .
```
任意 $|g_l|\le A^l$ 的解析级数 $g(z)=\sum_l g_lz^l$ 满足
```math
 \|g(X)\|,\|g(Y)\|\le M,\qquad \|g(Y)-g(X)\|\le C\rho .
```
事实上 $\|Y^b\|\le b\rho$，按 $l=jb+s,\ 0\le s<b$ 分组，$j\ge1$ 的项范数和至多
$(M/2)bA^b\rho/(1-bA^b\rho)\le MbA^b\rho$，其余项用 $\|Y^l-X^l\|\le l\rho$。这也说明这里的级数绝对收敛。

**旧色。** 先固定本步给定的 $\gamma=\gamma_{n+1},\delta=\delta_n$（取法见 §3）。用上式 $b=d,\ X=x,\ Y=W,\ g=\phi$。旧色中 $W,y,x,Z$ 均为压缩，故单项式相对于理想代换的误差至多
```math
 ((e-r)+2r)\tau M^a + aM^{a-1}C\tau .
```
把这一界乘各组合系数的上界再求和，最后乘旧色合成映射的条件数；这个条件数逐槽正交复制后不变。所以先取 $\tau$ 使 $dA^d\tau\le1/2$ 且整体误差小于 $\delta/8$，同时使 $\|W-S_n^{\oplus D}\|<\gamma/3,\ \|W\|<1$（这里 $W$ 表示各色合成后的算子）。再选共同 $D,\epsilon$。至此把 $\epsilon^{-r}$ 乘入得到未归一化的实际多项式 $q^0$，其次数和系数才有阶段一致有限界。

**几何坐标与串联。** 令 $W_0=W\oplus0_R$，上式改用 $b=dD,\ g=f$（$|[z^l]f|\le A^l$），按这个 $b$ 重算 $M,C$。确定
```math
 T=\sup_{q^0}\sum_{a\ge1} a|[z^a]q^0|M^{a-1}<\infty .
```
取 $\rho>0$ 使 $b A^b\rho\le1/2,\ TC\rho<\delta/4,\ \rho<\min(\gamma/2,1-\|W_0\|)$。对每个几何关系 $\lambda$ 先用相似缩放使 $Z_\lambda=X_\lambda^{-1}W_iX_\lambda$ 范数小于 $\rho/2$。同一关系每列都用同一个 $Z_\lambda$，则交织恒等式仍成立。按可数稿 (2) 再缩小 $X_\lambda$ 的整体倍数并选择 $\eta_\lambda$。新增空间正交直和上的范数取各块范数最大值，故到 $W_0$ 的扰动小于 $\rho/2$。链基固定后取足够小的非零连接权，使串联的整体扰动也小于 $\rho/2$；这里只涉及有限个有界秩一项。于是 $S_{n+1}$ 是严格压缩且 $\|S_{n+1}-W_0\|<\rho$。由幂差恒等式，
```math
 \|q^0(f(S_{n+1}))-q^0(f(W_0))\|\le TC\rho<\delta/4 .
```
因 $f(0)=q^0(0)=0$，后项在新增坐标上为零。奇数层直接取 $S_{n+1}=W$。两种情形下，未归一化误差均小于 $3\delta/8$，除以 $1+\delta/2$ 得 $\|q(f(S_{n+1}))\|\le1$、目标误差小于 $\delta$，并保留 §1 的消失阶。这里要求高阶消失的是复合 $q\circ f$，不要求 $q$ 本身有同样消失阶。

## 3. 极限与分类接口

保留 `countable-join.md` 的逐层理想几何和全子集检验；只把每层目标族换为
```math
 \mathcal W_n=U_n\Big(\bigoplus_{i\in F_n}T_{i,n}^{B_n}\mathbb C[T_{i,n}]\Big)U_n^{-1}
```
其中 $U_n$ 为各色合成映射；两端提升改为 $q(f(S_{n+1}))$。固定的 $f=z^h\phi$ 在所有足够大的阶段均属于所控的指数系数类，因为 $\limsup_j|\phi_j|^{1/j}<\infty$。

**先定半径再构造。** 第 $n$ 层完成后，按有限稿选 $\delta_n$ 和 (12) 中前三项的半径条件。若 $n\ge1$，用 §2 的估计取 $b=d_n,\ A=n,\ X=\widehat S_n$，重新计算 $M,C,T$，此处 $T$ 用上一步实际归一化代表族计算。把 (12) 最后一项换成
```math
 2\gamma_{n+1} bA^b\le1/2,\qquad
 2\gamma_{n+1} C(1+T)\le2^{-n}.
```
再用 §2 构造 $S_{n+1}$。初层没有上一轮代表。由 $\|S-\widehat S_n\|\le2\gamma_{n+1}$ 与拟幂零条件，可知每个固定芽在 $S$ 上绝对收敛，并对上一轮所有实际配对 $(q,f)$ 有
```math
 \|q(f(S))-\widehat{q(f(S_n))}\|\le2^{-n}.
```
复制延拓不一定保单位，故这里使用归一芽及无常数项代表。一般非常数芽减去常数再除以首个非零系数不改变不变空间。

**配对下界不依赖芽。** 奇数层 $k$ 的 $\mu_k$ 只对 `countable-join.md` (7) 的有限维检验集、独立颜色目标单位球取极值。目标本身无需由某个芽表示。改用 $B_k$ 的有限稿 (7) 仍适用，因为 $d_{k-1}D\ge 2d_{k-1}^2+B_k$。若 $N$ 为额外的 $f(S)$-不变空间，按可数稿 §5 选有限见证 $E,v,w,c_*$，再取足够大的奇数测试层 $k$，使检验成立且此后该固定芽一直属于允许类。好分支上取原来 $(\mathcal W_k)_1$ 中的目标，逐层合并时始终使用这个固定芽。所得 $G_l=q_l(f(S_l))$ 属于下一步的目标单位球，最后一步的 $q_l$ 是上式管辖的实际代表。故与可数稿相同有
```math
 \operatorname{Re}\langle q_l(f(S))v,w\rangle
 \ge\mu_k/2-\mu_k/32-2^{-l}-\|v-P_lv\|-\|w-P_lw\|>0
```
对充分大的 $l$ 成立，矛盾。反向包含由每个 $M_I$ 对 $S$ 不变及绝对收敛直接得到。

## 4. 当前结论及复核点

在有限稿及可数稿其余引理成立的前提下，上述迁移未发现阻断性障碍。[精算记录](../operator-powers/join-analytic-checks.json)使用多项式 $\phi$ 和 $\phi(z)=1/(1+Az)$ 的截断，核对 30 组、2,688 个端点系数，还在 12 个独立双链模型上核对了 24 项误差界。它们仅为有限算例。这里是模型手审，未做完整形式化、独立同行评议或首创性判定。
