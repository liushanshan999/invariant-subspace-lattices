# 有限格与函数空间：已有结论到哪一步

原题复核：2026 年 12 月 14 日。Tomar 的第 8.1 至 8.5 问均列于第 1 版。以下只记录已核对的范围，不据此认定优先权。

## 原题与版本

Tejasvi Singh Tomar，*Finite attainable lattices after a counterexample to the invariant subspace problem*。可对读[作者说明](https://www.mefyi.com/papers/finite-attainable-lattices/)、[12 月 12 日 aiXiv 2612.04107v1](https://aixiv.online/abs/2612.04107)、[Zenodo 版本 DOI](https://doi.org/10.5281/zenodo.25136334) 和 [12 月 13 日 Hexagon 2612.01490v1](https://hexagonmath.org/2612.01490v1)。Zenodo 与 Hexagon 标注 CC BY 4.0。aiXiv 与 arXiv 不是同一个站点。

| 原文位置 | 已有结果或所问范围 | 本项目候选证明与它的关系 |
|---|---|---|
| [第 17 页问题 8.4](https://aixiv.online/pdf/2612.04107#page=17) | 五元菱形 $M_3$ 能否实现？每个有限格能否在 $\ell^2$ 上实现？ | [有限格主稿](finite-join.md)与 [Lean 定理](JoinTheorem.lean)给出单算子的全部闭不变子空间格：菱形可实现，一般有限格可实现当且仅当至少有两个元素。[公共不变格稿](reflexive-finite.md)与[可数并半格推广](countable-join.md)另计。 |
| [第 2 页定理 A](https://aixiv.online/pdf/2612.04107#page=2) | 任意有限条全无限维间隙的链；第二因子为有限维循环矩阵时的张量公式，因而还有这类链的有限乘积。 | 全无限维的有限链不计作新结果。 |
| [第 2 页定理 B](https://aixiv.online/pdf/2612.04107#page=2) | 五边形格 $N_5$ 的长边有 $(\infty,1,\infty)$ 三个间隙。另有一个与两个中间元都不可比的空间。 | 第 8.2 问要**全部不变空间只有四个**。已有长边不能消去第五个空间。 |

## 双三角与任意有限格：两道不同的问题

[Bračič 综述 v2 第 26 页](https://arxiv.org/pdf/2402.08279v2#page=26)在该版本中把自反双三角的存在性列为未知，并指出任一对子空间代数和闭，或者复 Hilbert 空间上保持该格的代数含非零有限秩算子，都会排除自反性。已重新按原页核对。见 [Longstaff 1983](https://doi.org/10.1017/S144678870002704X)、[Kissin 1991](https://jot.theta.ro/jot/archive/1991-025-001/1991-025-001-006.pdf)、[Lambrou–Longstaff 1992](https://doi.org/10.1112/jlms/s2-45.1.153) 及[三图限制和出处](../notes/m3-literature.md)。[几何补证](finite-geometry.md)直接核对原三空间代数直和、两两和不闭和对偶侧三项相消。自反表示只要求一族算子；Tomar 还要求单个算子。

2026 年 12 月 13 日，Hexagon 的 `attainable lattices` 重查仍只显示 Tomar，`double triangle` 此前为零；GitHub 仅按仓库名及说明精确检索 `attainable lattices`，未找到相符仓库。OpenAlex 的前 20 项中有 [B. S. Yadav，1977，Attainable lattices](https://zbmath.org/3738339)，已按 [zbMATH 题名记录](https://api.zbmath.org/v1/document/3738339)核对刊名、卷页（Aligarh Bull. Math. 7, 1–8），尚未取得全文。另查 zbMATH 的 `ti:double triangle`，其中 [Yuan 2026](https://arxiv.org/abs/2609.25871) 讨论由给定双三角生成的自反格，不能以题名认定原五元格本身自反。OpenAlex 后续请求 429，作者网页和部分 aiXiv 查询超时。对可数并半格的代数格推广尚缺系统的历史查重。这些检索不足以判断优先权或成果级别。

## 第 8.6–8.7 问及 Banach 空间边界

原稿第 17 页把两件事分开问：[第 8.6 问](https://aixiv.online/pdf/2612.04107#page=17)问传递 $B$ 是否必有持续幂，或至少是否必有标准二阶 Jordan 分类；[第 8.7 问](https://aixiv.online/pdf/2612.04107#page=17)问该文构造能否推广到 Banach 空间，并点名 Read 的 $\ell^1$。原文第 6 页引理 3.1、推论 3.2 给出持续幂的充分性，第 7 页命题 4.3 给出持续幂蕴含所有有限 Jordan 块分类；两者都不把充分条件说成必要条件。

Banach 方向已有直接相关的新文献。Mathur–Gupta 于 2026 年 12 月 7 日提交 [arXiv:2612.12033](https://arxiv.org/abs/2612.12033)，其摘要报告 $1<p<\infty$ 的复 $L^p(\mathbb N\times[0,1))$ 上无非平凡闭不变子空间的压缩算子及 [Lean 形式化](https://github.com/DaidipyaMathur/ISP-LP)。原文使用 [arXiv 非独占分发许可](https://arxiv.org/licenses/nonexclusive-distrib/1.0/)，此处据摘要核对范围，未运行作者的 Lean 项目。本文候选的差别是试图分类带零的非平凡至多可数并半格的**全部理想**（理想本身的数目可能不可数）、同时控制 Jordan 块，包含 $p=1$，并在加权模型中让各有限 $p$ 的算子在共同单位区间上相容。候选证明还依赖合流插值、全部格分类和无限维极限，不能由该论文的 Lean 形式化自动覆盖。摘要没有给出 Read 指定算子的结论，也不能把无原子 $L^1$ 与序列空间 $\ell^1$ 混为一谈。

第 8.6 问方面，[幂衰减稿](vanishing-powers.md)尝试构造传递拟幂零算子，使所有归一化单幂强星趋零，同时每个有限 Jordan 块仍有标准分类，借此分离“持续幂”与“二阶分类”。这只是候选反例手证，并非对第二个全称问题的回答。另一条较强的普遍路线是排除满足 $\Gamma B-B\Gamma=I$ 的稠密定义闭无界算子 $\Gamma$，且要求其定义域对 $B$ 不变；目前没有完成。有限层分离的新整数引理只消除了斜率唯一化的一项技术，不涉及此闭图障碍。

[序列空间的相关构造和核验范围](../references.md)。

## 序列空间、轨道闭包与无理旋转（2026 年 12 月 14 日，北京时间）

[差坐标稿](atomic-join.md)使用 [Komorebi 的序列空间构造](https://github.com/KomorebiP/Komorebi-Invariant-Subspaces/blob/6ca2fd64d19f9ea38201be93db2a2b0adf555c44/manuscript/Komorebi_Invariant_Subspaces_Complete.tex#L902-L1318)和 [CoolRmal 的标量插值](https://github.com/CoolRmal/transitive-operators/blob/370686330be62860af62527c9f4aa1683fb56afe/TransitiveOperators/SeqSpace/Interpolation.lean)。本稿尝试固定一张矩阵，同时处理所有有限指数、$c_0$、指定的理想格及解析 Jordan 块。首版的三槽链仍只处理有限支撑，不能据此推出无限尾部的结论。

[轨道稿](orbit-join.md)另用一张矩阵。[Grivaux–Roginskaya 的定理 1.1、1.3](https://arxiv.org/pdf/1301.6143v2#page=3)已涉及平凡闭不变集合和轨道闭包全序等例子。[Reis 的登记](https://delphi.science/r/palomar/PALOMAR-2026-12-05-000022)和[所读源码](https://github.com/lua-vr/invariant-subsets/tree/54766ebf8904ebf1fa25c4604edca0488a7c9313/lean/Hyp)是两元格情形与行链构造的来源。这里尝试把轨道闭包指定为给定理想格，并允许预先选择可数族观测时刻。上述上游 Lean 项目并不认证本稿的推广。

[实塔稿](irrational-strip.md)使用 [Badea 的实伴随构造](https://arxiv.org/pdf/2612.11974v1#page=10)和 [Bang 符号引理](https://arxiv.org/pdf/math/9201218v1#page=4)。[BCNR 命题 6.4 后的问题](https://arxiv.org/pdf/2612.15738v1#page=25)是无理旋转下的 $(R_2)$。本稿尝试给出一族反例，未判定其余实塔。以上各稿均未核定优先权。
