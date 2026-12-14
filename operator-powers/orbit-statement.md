# 轨道闭包与全部闭不变集合：命题与证明核对

[论文](../output/pdf/orbit-realization.pdf) · [展开命题](OrbitTheorem.lean) · [复核程序](verify_orbit_theorem.py) · [编译记录](orbit-theorem-lean.json)

给定有最小元、至少两个元素的至多可数并半格 $P$ 和任意 $\varepsilon>0$，存在一张复矩阵，绝对行和与列和有共同上界 $K<1+\varepsilon$。它在全部复 $\ell^p$（$1\le p<\infty$）和 $c_0$ 上同时实现以下分类，且对每一个正整数次幂成立。

- 每个向量的轨道闭包都是闭线性子空间。删除任意有限前缀，或将算子替换为任一正整数次幂，都不改变该闭包。
- 全体轨道闭包恰是全部闭不变线性子空间，按包含关系与 $P$ 的理想空间相同。每个这样的空间内，生成它的向量构成相对稠密的 $G_\delta$ 集。
- 全部范数闭、前向不变的集合，与理想空间中的闭向下族一一对应。对应方式是取该族所标记的子空间之并，逆映射取所有包含于给定集合的子空间的理想指标。

**例子。** 五元菱形的五个理想是底理想、三个原子主理想和全格。闭向下族有空族、底理想加任意原子子族、全族，共 `1 + 2³ + 1 = 10` 个。两个不同的中间空间之并给出非线性的闭不变集。这一计数是一般定理的直接推论，未单列为 Lean 计数定理。

## 直接核对原题

[独立命题 `all_sets`](OrbitStatementCheck.lean) 只导入主定理。固定同一矩阵和同一族子空间后，任取指数、正整数次幂和集合 $C$，它证明：

> $C$ 是闭集，且每个 $x\in C$ 都满足 $T^q x\in C$，当且仅当存在唯一的闭向下理想族 $\mathcal D$，使 $C=\bigcup_{I\in\mathcal D}M_I$。

它还直接写出矩阵的坐标级数、每个向量的唯一轨道理想，以及对任意线性子空间的闭性与不变性判据。[复核程序](verify_orbit_statement.py) 先匹配主报告中的全部项目对象，再编译这一推论。[独立记录](orbit-statement-lean.json) 不计入主定理的模块数。

## 核对展开命题

`OrbitSeq.explicit` 只有 `P`、`SemilatticeSup`、`OrderBot`、`Countable`、`Nontrivial`、实数 `ε` 及 `0 < ε` 这些输入。矩阵 `B`、算子族 `T`、有限支撑集族 `D`、子空间族 `M` 和上界 `K` 均为结论中的存在量。`OrbitSeq.realization` 是同一证明的打包入口，使用 [Realizes](OrbitBatchFinalResult.lean)。

| 需要排除的误解 | 展开命题及其依据 |
| --- | --- |
| 只覆盖了有限维模型或某个稠密子空间 | [Scale 与 Space](OrbitSeqSpace.lean) 用复数自然数序列的 Mathlib `lp`。`nullSub` 要求坐标趋零，`finite_full` 证明有限指数时它就是全空间。[finiteEquiv](OrbitMatrixActionSpace.lean) 是保坐标的复线性等距同构。无穷端正是带最大范数的 $c_0$。 |
| 不同范数下分别找了一张矩阵 | `B` 和 `D` 均无指数参数。`D I` 中每个元素的支撑有限，未要求集合本身有限。`M p I` 是相应范数下的闭包。[matrix_action](OrbitMatrixAction.lean) 对任意向量和任意行给出 `HasSum`，不只核对单位向量。行和与列和分别有 `Summable` 和上界。 |
| 幂次序列依赖指数或向量 | [Approx](OrbitPower.lean) 先给定正整数 `q` 和复多项式，再选 `k` 与趋于无穷的 `n`，最后量化全部指数与向量。上界是 `21 ^ k`。收敛为强收敛，不是算子范数收敛。 |
| 只有某些轨道或部分不变子空间 | [unique_ideal](OrbitExplicit.lean) 对每个 `p,x` 给出唯一理想，先于 `q,N` 选定。闭包中的集合是实际幂轨道的尾部。线性分类对任意闭子模给出双向蕴含；`Below` 就是包含。 |
| 同一空间需要为每个幂重选生成元 | [joint_generators](OrbitExplicit.lean) 在每个 `M p I` 的相对拓扑中给出一个稠密 $G_\delta$ 集，分别等于每个正幂的全部生成元。这里固定了 `p,I`，不把不同空间的相对拓扑混同。 |
| 只有线性或凸集合 | [Idl、down 与 closedEquiv](OrbitClosed.lean) 在布尔乘积拓扑中定义含底、向下闭、对二元并封闭的理想。目标类型是任意 `Set`，只要求 `IsClosed` 和 `MapsTo`。正逆公式与等价一起给出，包含空族与空集。 |
| 仅断言维数没有统一上界 | [infinite_gap](OrbitRealize.lean) 排除每个严格区间上实际商空间的有限维性。下方空间必须闭，上方只需线性且不变。 |

## 构造如何消去额外输入

1. [初层](OrbitTowerSeed.lean)、[普通步](OrbitOrdinary.lean)和[写入步](OrbitTowerWrite.lean)提供相邻两层的全部数据。[递归](OrbitTowerBuild.lean)用可数枚举和逐步存在性建立一条无限路径。没有给定算子、外部无限塔、预设循环向量或统一有界的斜投影族。
2. [坐标与回返](OrbitTowerStages.lean)把同一路径落实到自然数坐标，提供可整除的仿射回返。[颜色、并关系与预算](OrbitTowerPalette.lean)在同一路径上给出所需的闭包关系和收敛估计。有限维开销先按旧层确定，见[预付参数](OrbitGaugePrepay.lean)。
3. [回缩](OrbitCorrections.lean)保留全部交叉项。[检测](OrbitDetect.lean)是对每个理想外向量**存在一个**遗漏颜色，使所有晚层、所有缺该色的理想同时分离；不能预先任取遗漏颜色。[读数](OrbitReaderSignal.lean)使用实际指数，取有限理想迹上的最小距离。
4. [批次组装](OrbitBatchFinal.lean)和[无限路径极限](OrbitTowerLimit.lean)把读数、写入与共同幂逼近合并。固定一次写入先让延续层趋于无穷，再让同一目标的出现轮次趋于无穷。辅助算子界可依赖批次，求值场的 Lipschitz 界需要跨批次成立。
5. [分类证明](OrbitClosed.lean)用有限迹得到闭图。只对可数个颜色应用 Baire 定理，并未把所有理想假定为可数。每个理想都有生成元，保证闭向下族的表示唯一。

## 适用边界

这是一条存在定理，不输出可供数值迭代的有限矩阵。所有闭性均指范数拓扑，前向不变指像包含于原集合。无穷端不是全体有界序列。对偶、实数域、弱星拓扑和任意指定观测时刻的扩展不在展开命题中。另一篇有限格论文的拟幂零严格压缩与本定理采用不同算子；本定理不声称严格压缩。形式核验不替代论文的同行评审或文献优先权判断。
