# 五元菱形的三项关系，以及任意有限格的交

2026-12-13。以下只用[单算子稿 §2](finite-join.md)或[公共不变格稿 §§1–2](reflexive-finite.md)的几何步骤。这里给出一种额外选参，直接控制完备化产生的线性关系。它不依赖“已经排除其他不变空间”的结论。

## 1. 同时控制代数坐标和正交投影

令 $P_n$ 为到 $K_n$ 的正交投影，$Q_{J,n}$ 为按旧色代数直和取出指标集 $J\subseteq I$ 的斜投影。记
```math
 \Lambda_n=\max_{J\subseteq I}\|Q_{J,n}\|,\qquad
 b_m=\frac{2^{-m}}{1+\max_{0\le n<m}\Lambda_n}\quad(m\ge1).
```
这些常数在选第 $m$ 层的几何列之前都已知。把该层的条件加强为
$\sum_h\|X_h\|^2\le b_m^2$，其他条件不变。只需整体缩小各 $X_h$，再选 $\eta_h$，不会改变相似后的任何算子。

每个消去 $M_{a,n}$ 的单位泛函 $f$ 依照原稿逐层延拓，得到消去 $M_a$ 的 $F$。因为 $F|_{K_n}=f$，在对偶 Hilbert 空间里
```math
 \|F-fP_n\|^2=\|F\|^2-1\le\prod_{m>n}(1+b_m^2)-1
 \le 2\sum_{m>n} b_m^2 \le \frac{2\cdot4^{-n}}{3(1+\Lambda_n)^2}.
```
这里用了 $\sum b_m^2\le1/3$ 和 $e^s-1\le2s$（$0\le s\le1/3$）。由有限维对偶距离公式，对每个 $x\in M_a$ 得
```math
 \operatorname{dist}(P_nx,M_{a,n})
 \le \frac{2^{-n}}{1+\Lambda_n}\|x\|. \tag{1}
```
若 $J$ 与 $\downarrow a$ 不交，则 $Q_{J,n}$ 消去 $M_{a,n}$，因而
```math
                 \|Q_{J,n}P_nx\|\le 2^{-n}\|x\|. \tag{2}
```
普通的有限层代数直和并不能保证 (2)；这里需要在每个旧层的斜投影已知后才缩小未来的误差。

## 2. 完备化后的交与有限项关系

给定 $a_1,\dots,a_r$ 及 $x_j\in M_{a_j}$，若 $x=\sum_j x_j$，则对避开全部 $\downarrow a_j$ 的 $J$，由 (2) 有
```math
          \|Q_{J,n}P_n x\|\le 2^{-n}\sum_j\|x_j\|. \tag{3}
```
若 $x\in M_a\cap M_b$，将 $I\setminus\downarrow(a\wedge b)$ 分为 $I\setminus\downarrow a$ 与 $(I\cap\downarrow a)\setminus\downarrow b$。分别应用 (2)，得到 $P_nx$ 距 $M_{a\wedge b,n}$ 至多 $2^{1-n}\|x\|$。令 $n\to\infty$，即得
```math
                     M_a\cap M_b=M_{a\wedge b}.
```
更一般地，对 $x\in M_a\cap(\sum_{j=1}^r M_{a_j})$，第二个集合改取 $(I\cap\downarrow a)\setminus\bigcup_j\downarrow a_j$，在该集合上用 (3)。剩余颜色正好属于 $\bigcup_j\downarrow(a\wedge a_j)$。故有
```math
   M_a\cap\Big(\sum_j M_{a_j}\Big)
       \subseteq M_{\bigvee_j(a\wedge a_j)},\qquad
   \overline{M_a\cap\Big(\sum_j M_{a_j}\Big)}
       = M_{\bigvee_j(a\wedge a_j)} . \tag{4}
```
等号的反向包含用 $\sum_j M_{a\wedge a_j}$ 和闭并公式。注意大括号内的和是**代数和**；先取其闭包一般会改变答案。特别是当 $a\wedge a_j=0$ 对所有 $j$ 成立时，交中只有零向量。

## 3. 双三角的原空间和对偶空间

在 $M_3$ 中记三个原子空间为 $K_1,K_2,K_3$。由 (4)，任一 $K_j$ 与其余两者的代数和零交，所以这三个空间是代数直和。任意两者的和稠密且不闭：若闭则为全空间，与第三个原子非零矛盾。三者的总和也不闭，否则从外直和到 $H$ 的求和映射是有界双射，由有界逆定理任意两者之和也闭。

对偶侧则存在非零三项关系。取旧层的非零泛函 $f_1,f_2,f_3$，使 $f_j$ 消去第 $j$ 个原子，且 $\sum_j f_j=0$。例如在初层取两个线性无关的顶色泛函 $u,v$，令三者为 $u,v,-u-v$；若初层顶色仅一维，可改用 $u,u,-2u$。在每次复制时先取 $g_j=f_jJ^*$。对于每个新关系 $h=(i,b,c)$：

* 若 $b$ 不是原子或 $b=c$，不作修正。后一情形若 $b$ 为原子，则 $i\le b$，已有 $g_b X_h=0$。
* 若 $b$ 是原子且 $b\ne c$，选一个异于 $b,c$ 的原子 $t$。在 $E_h$ 上分别给 $g_b,g_t$ 加 $-g_bX_h,+g_bX_h$。其余坐标上均补零。

这使三项继续相消，各自消去对应的原子列，因为 $t$ 不是该关系的任一归属色。三泛函的范数平方和至多乘 $1+2b_m^2$，故可连续延拓到极限，保留初层非零值。在任意晚的有限层上可以从任意顶色泛函 $u$ 的三元组 $(u,u,-2u)$ 起步；由限制到该层可知这些关系的空间是无限维的。于是原空间无三项关系、对偶空间有无穷多个独立三项关系，符合[双三角的历史排除条件](../notes/m3-literature.md)。

上述交公式、代数和公式与对偶构造适用于两份手稿中按本节加强选参的版本。它们是几何性质，不能单独替代算子部分的分类证明。
