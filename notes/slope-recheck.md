# 坐标分离与范数恢复：独立复核

> AI-assisted supplementary derivation. This is not external peer review.

2026-12-13 · 对 `operator-powers/join-analytic.md` §§6、8 的逐项复核。结论限于内部代数和估计，不涉及优先权或外部同行核验。

## 1. §6 的无理斜率分离

设 (11) 给出的匹配色和坐标为 $(b_*,a_*)$，令 $t=b_*-a_*\ge0$。令 $\alpha_b$ 是同色输入 $x_{b,i}$ 在整条长度 $dD$ 链基上的首个非零坐标，$\beta_a$ 是输出泛函 $z\mapsto\langle z,y_a\rangle$ 在这条链基上的最后一个非零坐标。匹配的原坐标对给出
```math
 \alpha_{b_*}<d^2,\qquad \beta_{a_*}\ge dD-d^2.
 ```
零输入、零泛函按稿中约定排除于极值。取 $2d^2<\lambda<2d^2+1$ 为无理数，并分别最大化
```math
 F_b=-\alpha_b+\lambda b,\qquad G_a=\beta_a-\lambda a.
 ```
每个有限最大点唯一：不同下标的差含非零整数倍的无理数，不能抵消整数；相同下标只有一个所定义的首项或末项。若 $b<b_*$，则
```math
 F_{b_*}-F_b=\alpha_b-\alpha_{b_*}+\lambda(b_*-b)
 >-d^2+2d^2>0,
```
故唯一最大点 $b'\ge b_*$。类似地，若 $a>a_*$，则
```math
 G_{a_*}-G_a=\beta_{a_*}-\beta_a+\lambda(a-a_*)
 \ge -d^2+\lambda>0,
```
故 $a'\le a_*$。于是 $t'=b'-a'\ge t\ge0$，且 $u+v\le m-1$，其中 $u=b'-b_*\ge0,\ v=a_*-a'\ge0$，因为
```math
u+v=t'-t\le m-1.
```
分别使用两个极值不等式而不是单独声称极值坐标的 $\alpha,\beta$ 单调，可得
```math
 \alpha_{b'}\le\alpha_{b_*}+\lambda u,\quad
 \beta_{a'}\ge\beta_{a_*}-\lambda v,
```
所以
```math
 r:=\beta_{a'}-\alpha_{b'}
 \ge dD-2d^2-\lambda(u+v)
 \ge dD-2d^2-\lambda(m-1)\ge B_k.
```
末项由稿中 $dD\ge(k+2)(2d^2+B_k)$、$m\le k+1$、$\lambda<2d^2+1$ 得到；更明确地，右侧至少
```math
2d^2+(k+2)B_k-k\ge B_k,
```
其中 $B_k\ge k$。

对同一条对角线 $b-a=t'$，
```math
 F_b+G_a=(\beta_a-\alpha_b)+\lambda t'.
```
独立最大点 $(b',a')$ 使此和严格最大；故任何另一同对角项均满足 $\beta_a-\alpha_b<r$。而 $W_i^r x_{b',i}$ 与末端泛函的配对恰有一个非零项：链移位把输入首项 $\alpha_{b'}$ 送到末项 $\beta_{a'}=\alpha_{b'}+r$；更后的输入坐标移到泛函已为零的坐标。于是 $W_i^r$ 消除该对角线上所有其他项，不会发生求和抵消。$r\le dD-1$，且 $r\ge B_k$，所以它是合法的 $\mathcal W_k$ 目标。

固定 $k,m$ 后，集合 (11) 是有限维紧集。其上
```math
 (x,y)\mapsto\max_{0\le t<m,\ U\in(\mathcal W_k)_1}
       \operatorname{Re}\langle(N_m^t\otimes U)x,y\rangle
```
连续（单位球紧）。上面的构造在每个可行 $(x,y)$ 上给出严格正值；因此紧性给出统一正下界 $\nu_{k,m}$。调相使选中项实部为正，并按其整体范数归一化，不影响非零性。

**可补强的一处文字。** 原稿从两个分别最大化的扰动目标直接写出 $r\ge dD-2d^2-\lambda(m-1)$，省略了 $u+v=t'-t\le m-1$ 这一必要桥接。补上上述三行后不等式成立；仅以 $b'\ge b_*,a'\le a_*$ 还不足以说明 $\alpha_{b'},\beta_{a'}$ 单调。未发现该处有反例。

## 2. §8 的常数项与范数

在奇数返回层，令 $A_n=S_{n+1}^{d_n}/\epsilon$。每个颜色链上 (2) 给出的理想模型在首、末槽分别为 $uT_{i,n}$，其中 $u\to1$；其余槽包括专用于坐标分离的第三槽权重趋于 0。节点选择使全体 $3p_n$ 权重互异。可把普通插值步骤的 $\tau$ 再缩小至同时满足 $\,2\kappa_n\tau\le\eta_n$ 及原步骤对 $\delta_{n+1},\gamma_{n+1}$ 的误差预算，故
```math
 \|A_n-\Delta(S_n,S_n)\|\le2\eta_n\longrightarrow0.
```
对任意固定矩阵多项式 $Q$，有限维连续性给出
```math
 \|Q(A_n)-Q(\Delta(S_n,S_n))\|\longrightarrow0.
```
模型 $\Delta(S_n,S_n)$ 在两个端槽上取 $S_n$，其余槽为零。因此
```math
 \|Q(\Delta(S_n,S_n))\|
 =\max\{\|Q(S_n)\|,\|Q(0)\|\}
 =\|Q(S_n)\|.
```
最后等式成立是因为 $S_n$ 是非零幂零算子，故有单位核向量；在 $\mathbb C^r\otimes\ker S_n$ 上，矩阵多项式 $Q(S_n)$ 就是常数矩阵 $Q(0)$。并且由 $\widehat S_n\to S$ 的范数收敛，$\|Q(S_n)\|\to\|Q(S)\|$；这里 $Q(S_n)$ 的记号是原有限层上的矩阵多项式。

$C_n=Q(A_n)-Q(0)\otimes1$ 的每一项均是 $S_{n+1}^{d_n}$ 的正次幂的线性组合，故在每个颜色链上至少含 $T_{i,n+1}^{d_n}$ 因子。由于 $d_n>B_{n+1}$，确实属于 $\mathcal W_{n+1}$。端槽模型与 $J$ 及 $J^*$ 双边交织；复制延拓一致有界。因此其延拓对稠密旧层强星收敛到 $Q(S)-Q(0)\otimes1$。后一步用 (3) 把 $C_n$ 放在新端槽，并补回全空间常数算子 $Q(0)\otimes1$，得到逼近 $Q(S)$ 的算子。若先得 $P_n\to Q(S)$ 强星且 $\|P_n\|\to\|Q(S)\|$，取
```math
 c_n=\min\{1,\|Q(S)\|/\|P_n\|\}
```
（零范数情形单独置零）可同时保证 $c_n\le1$、$c_n\to1$ 和 $\|c_nP_n\|\le\|Q(S)\|$，故范数恢复逻辑成立。

矩阵元逐项提升时，目标每个矩阵元的范数不超过矩阵算子范数，有限个元的误差至多增加因子 $r$，而固定 $Q$ 下 $L_n=\max(1,\|C_n\|)$ 有界。这与稿中误差预算形式相容。固定正阶导数的误差来自 (3) 中其余行目标为零，再乘有界的 $L_n$；补常数矩阵不改变正阶导数。

## 3. 复核边界

本文只补出了 §6 被略写的斜率误差桥接，并核算 §8 的常数项、单位球和非含幺复制延拓。无限层参数选择、(11) 的来源及 $\mathcal C$ 的分类依赖原稿 §5 和此前可数稿；未在本文重新证明完整无限维定理。有限演算或该审读均不构成 Lean 对分析部分的形式验证。
