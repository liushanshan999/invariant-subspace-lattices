# 有限格的单算子实现：命题、构造与 Lean 审计

2026 年 12 月 14 日　·　[最终定理](JoinTheorem.lean)　·　[完整编译记录](join-cycle-lean.json)　·　[中文证明](finite-join.md)　·　[英文论文](../output/pdf/finite-lattice-realization.pdf)

**核验结论。** 对每个至少有两个元素的有限格 $L$，Lean 已证明存在复 Hilbert 空间 $H=\ell^2(\mathbb N,\mathbb C)$ 上的一个有界线性算子 $T$，使

```math
  \|T\|<1,\qquad r(T)=0,\qquad
  e:L\overset{\mathrm{ord}}{\cong}\operatorname{Lat}T,\qquad
  a<b\ \Longrightarrow\ \dim_{\mathbb C}(e(b)/e(a))=\infty.
```
所有性质都由同一个 $T$ 和同一个序同构见证。调用 `JoinTheorem.explicit` 只需格结构、有限性和非平凡性；不需要预给算子、向量、有限层、无穷序列、插值条件或其他研究中的主定理。单元素格不可能实现，因为任一算子都至少有两个不同的闭不变子空间 $0,H$。`necessary` 在不要求谱半径或范数的情况下证明了这点，`exact_scope` 给出 `Goal L ↔ Nontrivial L`。

## 原题和形式化命题

Tomar 在[第 1 页](https://aixiv.online/pdf/2612.04107#page=1)用按包含排序的全部闭不变子空间定义可实现性；[第 17 页问题 8.4](https://aixiv.online/pdf/2612.04107#page=17)先问五元菱形 $M_3$，再问所有有限格能否在 ℓ² 上实现。前者答案为能；后者的精确条件是至少两个元素。谱半径、严格压缩和全部严格区间的维数是附加结论。

| 要核对的地方 | Lean 表述 | 对应范围 |
|---|---|---|
| 复 Hilbert 空间 | `H := ℓ²(ℕ, ℂ)`，`Op := H →L[ℂ] H` | 不是有限矩阵，也没有量化一族算子 |
| 闭不变子空间 | `Lat T` 取所有满足闭性和 `∀ x ∈ N, T x ∈ N` 的复线性子空间 | 没有要求正交补也不变；没有限制生成元或坐标支撑 |
| 精确实现 | `L ≃o ↥(Lat T)` | 双射且双向保序；`classify` 排除额外空间，`exact_lattice` 给出序同构。序同构自动保持格运算 |
| 强化 | `spectralRadius ℂ T = 0`、`‖T‖ < 1`、`¬ FiniteDimensional ℂ (Gap A B)` | `Gap A B` 是 B 除以 A 在 B 中的逆像，A ≤ B 时正是 B/A |
| 菱形 | `JoinTheorem.diamond : Goal Diamond`、`JoinTheorem.five` | `Diamond` 只有 `low, a, b, c, high`；`five` 另逐项列出零、三个中间空间、全空间，并证明不同中间空间互不包含、交零、和的闭包为全空间 |
| 量词 | `finite_lattice (L : Type) [Lattice L] [Finite L] [Nontrivial L] : Goal L` | 不要求事先指定底元、枚举或可判等实例。`explicit` 在定理类型里直接展开空间、闭性、不变性、序同构及商空间 |

`five` 的闭并写成 `(M i ⊔ M j).topologicalClosure = ⊤`，本身不声称代数和等于全空间，也没有单独陈述代数和不闭。`diamond` 与 `five` 是两个存在命题；若同一论证中需要无限维商与菱形关系，可从 `diamond` 的同一个序同构读取各项。

## 从存在性结论回查构造参数

[JoinLimit](JoinLimit.lean) 单独提供的 `recipe_suffices` 和 `diamond_recipe` 都是条件定理。只核对 `#print axioms` 无法识别尚未提供的普通参数，因而还需沿最终声明检查调用链：

1. [JoinTheorem.data](JoinTheorem.lean) 取 $I=L\setminus\{\bot\}$，以子类型的取值映射作颜色标签。有限且非平凡的格提供有限非空颜色集。有限格所需的底元由 `Fintype.toOrderBot` 在 `finite_lattice` 内部取得。
2. [JoinAdvance.path](JoinAdvance.lean) 从初层开始，利用 `advance` 和 [JoinLink.iterate](JoinLink.lean) 构造 `Nonempty (Path label)`。每一层及相邻层的全部相容性证据随递归同时产生。
3. [JoinRealize.assemble](JoinRealize.lean) 从这条路径得到 `Nonempty (LocalData L)`。这里实际构造 `Stages`、`LocalGeometry`、各色不变性、`Frame`、同层性、各层有限维性、`Splits` 和 `Checks`。
4. `diamond` 与 `finite_lattice` 从 `data` 取出见证，交给 `JoinLimit.local_reduction`，经 `reduce`、`from_stages` 和 `infinite_gap` 得到结论。`five` 则将同类数据交给 `diamond_from_stages`。这条路径直接给出 `Checks`，无须另行实例化早期的 `Trial`、`Scheduled` 或 `Recipe`。

## 初层与同步插值

每种非零颜色对应一条幂零链。令 $B=2|I|$，[初层](JoinInitial.lean)的每色维数为 $d_0=B+2$，整体算子范数至多 $1/8$。在[菱形算例](JoinDiamondStep.lean)中，三个原子和顶元共四色，初层总维数为 40，首次扩张后每色链长至少 $2\cdot10^2+8=208$。这是下界，不是指定的维数。

对旧层链长 $d$，[乘子构造](JoinMultipliers.lean)按 $j=1,\dots,d-1$ 依次把当前多项式 $p$ 乘以 $(1-cz^j)^N$，其中 $c=[z^j]p/N$。这样消去第 $j$ 次系数而保留所有低次系数；足够大的 $N$ 使分解后各新乘子足够小。[齐次恒等式](JoinHomogeneous.lean)、[矩形基](JoinExtension.lean)和[循环块](JoinCycle.lean)据此构造实际算子 $Y,W$，各色共用槽数和 $\epsilon>0$，且 $W^d=\epsilon Y$。

[插值文件](JoinInterpolation.lean)对 $B$ 个互异非零端点 $u_i$ 构造基多项式

```math
  p_i(z)=\frac{z}{u_i}\prod_{j\ne i}\frac{z-u_j}{u_i-u_j}.
```
次数至多 $B$，常数项为零，且 $p_i(u_j)=\delta_{ij}$。任意目标 $t_i$ 共用一组系数，即 $\sum_i t_i p_i$ 的系数。`eight` 取 $B=8$，端点为 1 到 1/8 的单位分数。`ideal_slot` 和 `zero_slot` 给出理想槽位上的算子值。对 $1\le r\le B\le e$，`remove_pole` 利用

```math
  \epsilon^{-r} W^{e+(d-1)r}=W^{e-r}Y^r
```
消去小分母，`lift_error` 得出不含 $\epsilon$ 的误差上界。[合成](JoinGlue.lean)的放大倍数至多为旧层的 $\sum_i\|\mathrm{inc}_i\|\|\mathrm{proj}_i\|$，不依赖新增槽数。颜色之间只要求代数直和，槽坐标之间才正交。

[有限层](JoinLayer.lean)中的 `Allowed` 要求整体算子范数至多 1，每色限制允许各自用次数区间 $[B,d)$ 中的幂展开。[扩张](JoinStep.lean)与[扰动稳定性](JoinStable.lean)给出的顺序是：先统一确定扰动上限、次数集合 $J$ 和系数预算 $C$，再量化新增坐标、保乘等距映射及满足扰动界的新层，最后对每对旧目标 $U,V$ 选择系数 $c_j$。同一对目标的全部颜色及两个端点共用一个多项式 $q$，且

```math
   \sum_{j\in J}j|c_j|\le C,\qquad
   q(S_{k+1})\in\mathcal W_{k+1},\qquad
   \|q(S_{k+1})-\Delta(U,V)\|\le r_k-r_{k+1}.
```
这里 $\mathcal W_{k+1}$ 是新层允许的单位球，$\Delta$ 在首、末槽分别取 $U,V$，其余取零。[复用](JoinRepeat.lean)仅在证明成员资格时截去已消失的幂；传到极限时仍为实际所选的多项式代表计入全部系数。

## 同一条无限递归中的两个步骤

[JoinLink.State](JoinLink.lean) 在第 $k$ 层记录插值余量 $r_k>0$ 与算子尾界 $v_k>0$（`width`），二者用途不同。置 $t_k=1/(k+1)$、$w_k=2-t_k$、$\beta_k=(w_{k+1}-w_k)/2$。[JoinEven.choose](JoinEven.lean) 按**旧层**编号 $k$ 决定扩张方式。两类扩张都先做同步插值，均保留两端的读取和复原。

**偶数 $k$：检测。** [两端嵌入](JoinSlotFrame.lean)把旧向量放入首、末槽，各乘 $1/\sqrt2$。左右读取 $P,Q$ 固定嵌入的旧向量，并满足 $\|Px\|^2+\|Qx\|^2\le 2\|x\|^2$。令 $A_{i,k}$ 表示纯色空间，$M_{a,k}=\sum_{i\le a} A_{i,k}$。合格的旧层向量对 $(u,z)$ 要求 $u\notin M_{a,k}$，且对每个 $i\not\le a$ 都有 $z\notin A_{i,k}^{\perp}$。新层检测只取满足以下条件的 $(x,y)$：最大范数至多 $k+1$，且存在某个 $a$ 使 $(Px,Qy)$ 到每一个不合格对的距离至少为 $t_k$。

[单色检测](JoinDetect.lean)与[正配对](JoinPairTest.lean)在首槽按代数分量找到遗漏色，在末槽按 Hilbert 内积找同色目标。`Chain.reach` 使用新链长至少 $2d^2+B$、首槽非零向量不在 $W^{d^2}$ 的像里、末槽支撑向量属于其核，给出从 $W^B x$ 到目标的多项式可达性。调相并按整体范数缩小后得到正实部配对。[JoinWindow.threshold](JoinWindow.lean) 用有限维紧性把逐点正性提升为本层所有切口共用的 $\mu_k>0$，允许按向量对选择检测算子，也允许检测集为空。此时确定

```math
   r_{k+1}=\min\{r_k/2,\mu_k/(4(k+1))\}.
```
因此 $4(k+1)r_{k+1}\le\mu_k$。不要求不同层有同一个正下界，也不读取未来层的数据。

**奇数 $k$：加入闭并关系。** 取 $r_{k+1}=r_k/2$。[相似缩小](JoinSmallCopy.lean)与[副本构造](JoinCopies.lean)保留全部三元组 $h=(i,b,c)\in I^3$。若 $i\le b\vee c$，取可逆映射到第 $i$ 色，再复合包含映射得到 $X_h$；否则令 $X_h=0$。[图变换](JoinGraph.lean)为

```math
 (z,u,v)\longmapsto \left(z+\sum_h X_hu_h,\ u+v,\ (\eta_h v_h)_h\right),\qquad \eta_h>0.
```
[按色分组](JoinGrouping.lean)把两列分别归入 $b,c$，保留旧色。显式反解保证代数直和，每色维数在复制层的基础上乘 $1+2|I|^2$，菱形为 33 倍。对活动行，两列之差逼近旧色向量 $x$，误差至多 $t_k\|x\|$。[按切口修正](JoinGraphCut.lean)只在 $b\le a$ 且 $c\not\le a$ 时从旧坐标扣除相应图项，故回缩 $R_{a,k}$ 固定旧层并把新切口送回旧切口。其范数至多 $1+\sum_h\|X_h\|\le1+\beta_k$。

取 $0<\alpha<1$，新坐标上的模型 $Z_h$ 满足 $\|Z_h\|\le\alpha$ 和 $WX_h=X_hZ_h$，其中 $W$ 为各色循环块合成的算子。由此先得到保持每一新色的幂零块。[秩一接链](JoinSplice.lean)用消去像空间与链首的泛函逐次把幂零阶提升一阶；[整体接链](JoinRechain.lean)控制斜分解下的总扰动。[JoinGeometry.chain](JoinGeometry.lean) 得到每色一条满长链，算子距 $W$ 的补零延拓小于 $2\alpha$。[JoinPad.extend](JoinPad.lean) 可使这一误差小于此前已定的扰动上限，无须预给 Jordan 基。

**算子尾界。** 两类步骤都满足 $r_k/2\le r_k-r_{k+1}$。在新层的链长 $d_{k+1}$ 和本次插值预算 $C$ 均已确定后，[JoinBudget.shrink](JoinBudget.lean) 才选择

```math
  0<v_{k+1}\le\min\{v_k/2,t_{k+1}\},\quad
  d_{k+1}v_{k+1}\le t_{k+1}^{d_{k+1}},\quad
  Cv_{k+1}\le t_{k+1}.
```
同步复制的扰动小于 $v_k/4$，其后新增坐标与接链的总扰动也小于 $v_k/4$。若 $\rho_k$ 表示对算子作正交复制并在新增块补零，则 $\|S_{k+1}-\rho_k(S_k)\|\le v_k-v_{k+1}$。[JoinAdvance.advance](JoinAdvance.lean) 对任意合格状态给出后继和相邻层证据。初层取 $r_0=1$，由同一 `shrink` 取 $v_0\le 1/2$，满足 $\|S_0\|+v_0<1$。

## 无限维部分如何落到同一个 ℓ² 上

1. **嵌入与延拓。** [JoinEmbed.realize](JoinEmbed.lean) 将每层 $K_k$ 等距映到 ℓ² 的 Hilbert 基有限前缀，扩张等距映射以保证 $e_{k+1}J_k=e_k$。层维数严格增长，基展开的部分和给出稠密性。[JoinGlobal.extend](JoinGlobal.lean) 在稠密并上按充分晚层的一致作用定义算子，再连续延拓到全空间。得到的 $E_k$ 保范数、保乘法，且 $E_k(U)e_kx=e_k(Ux)$、$E_{k+1}(\rho_k(U))=E_k(U)$。允许补零，不要求保单位；传送的多项式只有正次幂。
2. **范数极限与谱。** [JoinStages.realize](JoinStages.lean) 给出全空间算子 $\widehat S_k=E_k(S_k)$ 及 $\widehat S_k^{d_k}=0$。相邻误差累加后，`Stages.exists_limit` 得到 $\|T-\widehat S_k\|\le v_k$ 以及 $\|T\|<1$。对每个谱值 $\lambda$，有

   \[
   |\lambda|^{d_k}\le\|T^{d_k}\|
   \le d_k\|T-\widehat S_k\|\le d_kv_k\le t_k^{d_k}.
   \]

   由于 $d_k>0$ 且 $t_k\to0$，谱半径为零。这里使用了幂零阶与尾界的定量关系，单靠幂零算子的范数收敛不够。
3. **闭并、分离与商。** [JoinSpatial.realize](JoinSpatial.lean) 用同一组嵌入实现各色。令 $M_i=\overline{\bigcup_k A_{i,k}}$，底元对应零空间。`columns_join` 在任意晚的几何层用两列 $x+u,-(u+e)$ 逼近 $x$，误差为 $\|e\|$，从而实现闭并。按切口的回缩满足 $w_k\|R_{a,k}\|\le w_{k+1}\le2$。`Cut.pull` 与 `Cut.apart` 使第 $k$ 层距切口至少 $\varepsilon$ 的向量，在后续层距相应切口仍至少 $w_k\varepsilon/2$。`LocalGeometry.distance` 因而排除意外包含。对 $a<b$，`infinite_gap` 把任意高维的 $A_{b,k}$ 单射到实际商 $M_b/M_a$。
4. **同一组检测与插值。** [JoinRead](JoinRead.lean) 用正交投影读取嵌入层。[JoinFrame.realize](JoinFrame.lean) 复用相同的 $e_k,E_k,\widehat S_k$，将 `Fit` 和 `Detect` 送到 `SplitNorm` 和 `Checks`。[JoinObserve](JoinObserve.lean) 中的 `pull` 将判据拉回旧层，`checks` 保证测试层可任意晚。`splits_of_norm` 将算子范数误差换成配对误差；`priced_certified` 以实际系数为证，得到 $\|q(T)-q(\widehat S_{k+1})\|\le Cv_{k+1}\le t_{k+1}$。每个新目标仍在允许单位球内，能够继续参加下一次合并。

## 排除所有额外的闭不变子空间

[JoinLimit](JoinLimit.lean) 中 `Colours.limit_stable` 将同层的各色不变性传给极限。对任意闭 $T$-不变子空间 $N$，`classify` 在满足 $M_a\subseteq N$ 的有限非空集合中取极大元 $a$。闭并保证每个 $i\not\le a$ 都有 $M_i\nsubseteq N$。若 $v\in N\setminus M_a$，则 `common_detector` 可在 $N^\perp$ 中选同一 $w$，使 $w\notin M_i^\perp$ 对所有遗漏色成立。

记 $m(x,y)=\|x\|^2+\|y\|^2$。`Layers.detects` 利用开邻域、颜色递增与有限性，选定充分晚的一个测试层 $j=k+1$、旧层近似 $p,q$、正下界 $\mu$ 与代价 $D\ge0$，使

```math
  Dm(v-p,w-q)+r_jm(v,w)<\mu.
```
具体地，取充分小的邻域半径 $\sigma>0$，使 $m(x-p,y-q)<\sigma^2$ 时进入检测集，令 $D=\mu/\sigma^2$。层号取得足够大，使 $m(v-p,w-q)<\sigma^2/2$ 且 $m(v,w)\le k+1$，再用 $4(k+1)r_j\le\mu$ 即得上述严格不等式。近处使用检测算子，远处用零算子和平方偏差项。`Tower.propagate` 通过左右读取的平方范数和估计与 `Splits` 归纳得到：对每个 $n\ge j$ 和该层每对 $x,y$，存在允许的单位球算子 $A$，使

```math
 \mu\le\operatorname{Re}\langle Ax,y\rangle
       +Dm(x-p,y-q)+(r_j-r_n)m(x,y).
```
若 $n>j$，则 $A$ 距 $T$ 的某个多项式至多 $t_n$。由于每个这样的多项式保持 $N$，它在 $v,w$ 上的配对为零。取各层 $x_n\to v,\ y_n\to w$，`Tower.exclude` 由 $\|A\|\le1$ 和 $t_n\to0$ 推出 $\mu\le Dm(v-p,w-q)+r_jm(v,w)$，与严格余量矛盾。因此 $N=M_a$。这一步给出满射，不预设闭包与取交可交换。

## 可复核证据与边界

在仓库根目录执行：

```powershell
python -B -X utf8 operator-powers/verify_join_limit.py --cycle /path/to/mathlib
```

将 `/path/to/mathlib` 替换为已构建的固定版 Mathlib 检出目录，需有 `lake` 可用；见[复现说明](../VERIFICATION.md)。[脚本](verify_join_limit.py)只传目录时只核对 [JoinLimit 条件归约](join-limit-lean.json)，`--interpolation` 只核对[端点插值](join-interpolation-lean.json)；二者均不能代替 `--cycle`。

| 项目 | 2026 年 12 月 14 日的[全量记录](join-cycle-lean.json) |
|---|---|
| 工具链 | Lean 4.22.0；Mathlib `79e94a093aff4a60fb1b1f92d9681e407124c2ca`，构建前后工作树干净 |
| 编译 | 警告视为错误，项目模块输出到新建空目录；复用已构建的 Mathlib 及其依赖。50 个 `Join*.lean` 模块全部退出码 0，总退出码 0 |
| 覆盖范围 | 共检查 285 条公开定理的公理报告。含 `JoinTheorem` 自身在内的本地导入闭包为 49 个模块，另一个 `JoinDiamondStep` 是独立算例。285 不是主定理直接调用数 |
| 源码一致性 | 50 份源码的 SHA-256 与逐模块记录相符。`JoinTheorem.lean` 为 `a1a14055508fcd0fffdc03d7d592ccf8c9b5d2a2bee32f7239219e84e287d7d8` |
| 证明依赖 | 源码扫描未检出 `sorry`、`admit` 或自定义公理。逐条 `#print axioms` 仅允许 `propext`、`Classical.choice`、`Quot.sound`；最终模块七条定理均只列这三项，未出现 `sorryAx` |

可在 JSON 的 `modules.JoinTheorem.stdout` 中核对公理报告、最终定理类型和 `Goal`、`Lat`、`Invariant`、`Gap` 的展开。`unconditionalRealization` 是脚本写入的标记；无额外构造前提的依据是实际声明、构造调用链和 Lean 的成功检查。

这是使用经典选择的数学存在性证明，不提供可直接数值计算的无限矩阵。核验范围为上述有限格命题；可数推广及其他手稿不在其中。Lean 检查不判定首创性，也不替代外部同行评议。[原题与方法来源](gap-literature.md)和[文献核对](../references.md)保留了已读范围及尚未取得全文的旧文，尚不能排除先行或同期结果。
