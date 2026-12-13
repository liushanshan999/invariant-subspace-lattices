# 任意有限格作为一个拟幂零算子的全部闭不变子空间

2026-12-13 · 候选证明，供逐步核查。针对 [Tomar，第 17 页问题 8.4](https://aixiv.online/pdf/2612.04107#page=17)。所用循环幂零扩张及两端平均源于 [Anthropic 的原稿](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.tex)，下文给出所需版本的证明。来源和未核对范围见[文献记录](gap-literature.md)。

**定理（候选）。** 设 $L$ 是至少含两个元素的有限格。存在复 Hilbert 空间 $\ell^2$ 上的有界线性算子 $S$，满足
```math
  \|S\|<1,\qquad r(S)=0,\qquad
  \operatorname{Lat}S=\{M_a:a\in L\},\qquad
  M_a\subseteq M_b\ \Longleftrightarrow\ a\le b .
```
每个 $a<b$ 都有 $\dim(M_b/M_a)=\infty$。这里 $\operatorname{Lat}$ 只计闭线性不变子空间。单元素格不可能在非零空间上出现。

特别地，取 $L=M_3$，恰有三个非零真不变空间。任意两者交零，代数和稠密但不闭。这也将给出一个自反双三角格：若 $\mathcal L=\operatorname{Lat}S$，则 $S\in\operatorname{Alg}\mathcal L$，故 $\operatorname{Lat}\operatorname{Alg}\mathcal L=\mathcal L$。这比只要求一族算子共同实现该格更强。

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
奇数新层取 $R=0$，负责检验配对；偶数新层添加几何关系。始终有 $A_{i,n}^D\subseteq A_{i,n+1}$，故通过 $J$ 可把各层及每色视为递增。令 $H=\overline{\bigcup K_n}$，$M_a=\overline{\bigcup M_{a,n}}$。空间 $H$ 可分且无穷维。所有用到的复制和取端点都在**正交槽坐标**上进行。

有限层中 $M_{b,n}+M_{c,n}$ 常严格小于 $M_{b\vee c,n}$。证明的第一步是让这些缺失的并关系恰好在闭包中出现。第二步是让任意额外不变空间的向量与湮灭它的泛函之间，出现一次不可能的多项式配对。

## 2. 在极限里实现并，且不产生意外包含

偶数新层 $m=n+1$ 先记 $K'=K_n^D,\ A'_i=A_{i,n}^D,\ M'_a=M_{a,n}^D$。对每个
```math
        h=(i,b,c)\in I^3,\qquad i\le b\vee c
```
在 $R$ 中安排两份新的、互相正交的 $A'_i$ 的等距副本 $E_h,F_h$。不同 $h$ 的副本也互相正交。识别这两份的坐标。取任意可逆 $X_h:E_h\to A'_i$ 及 $\eta_h>0$，满足
```math
 \sum_h\|X_h\|^2\le 4^{-m},\qquad \eta_h\|X_h^{-1}\|\le 2^{-m}.       \tag{1}
```
把以下两个子空间分别加入颜色 $b,c$，即使 $b=c$ 也照做：
```math
  U_h(x)=(X_hx,x,0),\qquad V_h(x)=(0,x,\eta_h x)
       \quad\text{在 }K'\oplus E_h\oplus F_h .                     \tag{2}
```
保留全部旧色。由 $F_h$ 再由 $E_h$ 分量可依次唯一恢复两项的系数；新旧各列给出整个空间的代数直和。在 $R$ 中再加正交补块，按各色与最大维数的差额补齐，得到等维的 $A_{i,m}$。其维数仅取决于各色出现的次数和 $d_nD$。

**闭并。** 对 $y\in A'_i$ 取 $x=X_h^{-1}y$，则
```math
  \|U_h(x)-V_h(x)-(y,0,0)\|=\eta_h\|X_h^{-1}y\|\le 2^{-m}\|y\|.
                                                                    \tag{3}
```
每个固定旧层的纯色向量在以后仍为该色；令偶数 $m$ 趋于无穷，得 $A_{i,n}\subseteq\overline{M_b+M_c}$ 对所有 $i\le b\vee c$ 成立。因此
```math
 \overline{M_b+M_c}=M_{b\vee c},\qquad
 \overline{\bigcup_n A_{b,n}}=M_b\quad (b\ne0).                       \tag{4}
```
第二式专用 $c=b$：此时 (2) 两项都属于同一纯色。零元参与的并由定义成立。

**分离。** 对任意 $a$，给定 $K_n$ 上消去 $M_{a,n}$ 的连续线性泛函 $f$。在 $K'$ 上先延为 $g=fJ^*$（这里 $J$ 暂取值于 $K'$）；它消去 $M'_a$，且 $\|g\|=\|f\|$。在偶数新层，对每个 $b\le a,\ c\not\le a$ 的关系，在相应 $E_h$ 上加上 $-gX_h$。其余新增坐标全部取零。所得 $f'$ 消去 $M_{a,m}$：若 $b,c\le a$，则 $i\le a$，已有 $gX_h=0$；只选第一项时恰好抵消；只选第二项时不需修正。且
```math
     f'J=f,\qquad \|f'\|^2\le(1+4^{-m})\|f\|^2 .
```
奇数新层只取 $g$。乘积 $\prod_m(1+4^{-m})$ 有限，所以可连续延至 $H$ 并消去 $M_a$。有限维分离给出
```math
                       M_a\cap K_n=M_{a,n}.                         \tag{5}
```
若 $b\not\le a$，则任一 $A_{b,n}$ 都与 $M_a$ 零交，故 $M_b\nsubseteq M_a$，且其在 $H/M_a$ 中的像维数至少为 $d_n\to\infty$。这证明了序的忠实性和严格区间的维数断言。交公式留到排除额外空间后推出，不假设闭包和交可交换。

## 3. 幂零链与两端

给定 $d$ 维单链幂零严格压缩 $T$、两个非零端点 $u,v$（模至多 1）和小量 $0<\tau<1-\|T\|$。在任意充分多的正交槽 $D$ 上可以构造一条长度 $dD$ 的幂零链 $W$，使
```math
 x=T^{\oplus D},\quad Z=\operatorname{diag}(uT,0,\ldots,0,vT),\quad
 W^d=\epsilon y,\quad \|W-x\|\le\tau,\quad\|y-Z\|\le2\tau .         \tag{6}
```
这里 $\epsilon>0$ 可在 $D,y$ 确定后任意充分小，$\|y\|\le\|T\|+\tau$。

取 $u_0=u,u_{D-1}=v$，内部 $|u_j|\le\tau$，使 $\prod_j(1-u_jz)=1\bmod z^d$。确实，把 $((1-uz)(1-vz))^{-1/N}$ 在 0 处展开至 $d-1$ 次，所得多项式在 $|z|\le1/\tau$ 上随 $N\to\infty$ 一致趋于 1。取足够大 $N$，分解为一次因子并重复 $N$ 次，添零乘子即可。令
```math
              (y\xi)_j=u_jT\xi_j+\tau \xi_{j-1},\qquad \xi_{-1}=0.
```
有 $xy=yx$，每乘 $y-u_jx$ 依次清空第 $j$ 槽；结合 $x^d=0$ 及上述系数条件，得 $0=\prod_j(y-u_jx)=y^D$。取循环向量 $b$，则 $e_{rs}=x^r y^s[b]_0,\ r<d,s<D$ 成基：第 $s$ 槽为 $\tau^s T^r b$，更后的槽为零。定义 $W$ 在每串前 $d-1$ 步等于 $x$，把 $e_{d-1,s}$ 送到 $\epsilon e_{0,s+1}$，末项送零。逐基向量得 (6)，因基已定可缩小 $\epsilon$ 控制范数。

记 $\mathcal I(T)=T^B\mathbb C[T]$。若 $dD\ge2d^2+B$，且 $a$ 首槽、$b'$ 末槽均非零，则
```math
                    \exists R\in\mathcal I(W):\quad
                          \langle Ra,b'\rangle\ne0 .               \tag{7}
```
事实上 $W^{d^2}=\epsilon^d y^d$，其像的首槽为零，核包含末槽。故 $a$ 在长链基上首个非零序号 $j<d^2$（从 0 起）。由链的三角性，
$\mathcal I(W)a=\operatorname{ran}W^{j+B}\supseteq
\operatorname{ran}W^{dD-d^2}=\ker W^{d^2}$；取 $b'$ 的末槽分量为目标。

## 4. 在加几何关系时保持多项式提升

设 $\mathcal W_n$ 由保持每色、且在每色上分别属于 $\mathcal I(T_{i,n})$ 的算子组成。这里各色可选不同的多项式，单位球始终按**整体算子范数**取。给定 $\gamma,\delta>0$，可以同时做到
```math
 \|S_{n+1}-\rho(S_n)\|<\gamma,\qquad
 \sup_{U,V\in(\mathcal W_n)_1}
 \|q_{U,V}(S_{n+1})-\Delta(U,V)\|<\delta,                           \tag{8}
```
其中 $\Delta$ 只在首末槽分别取 $U,V$，其余包括 $R$ 取零。每个 $q=q_{U,V}\in z^B\mathbb C[z]$ 是**一个**多项式，$\|q(S_{n+1})\|\le1$，所以可继续作为 $(\mathcal W_{n+1})_1$ 的目标。所选代表的次数和各系数绝对值在本步有统一有限界。

**先定两端插值。** 写 $d=d_n$。按每色取 (6)，端点一起编号为 $1,1/2,\ldots,1/B$，共同用充分大的 $D$ 和充分小的 $\epsilon$，令 $W$ 在 $K'$ 上的各色限制为 $W_i$。正交槽换序后，颜色分解的合成映射是原合成映射的 $D$ 次正交复制，因此从最大色块误差转为整体误差的放大倍数至多为旧合成映射的条件数 $\kappa_n$，与 $D$ 无关。

在每色上将 $U,V$ 的限制按 $T_{i,n}^e,\ B\le e<d$ 展开，系数一致有界（固定有限维，每个限制范数至多 1）。对每个 $e$ 使用 $B$ 个单项式：
```math
 \epsilon^{-r}W_i^{e+(d-1)r}=W_i^{e-r}y_i^r,\quad 1\le r\le B.        \tag{9}
```
在 (6) 的理想模型中，内部槽为零，端点 $u$ 上为 $u^rT_{i,n}^e$。各端点非零互异，所以矩阵 $(u^r)_{u;\,1\le r\le B}$ 可逆。逐 $e$ 解出的组合系数在单位球上一致有界，且不依赖 $D,\epsilon,\tau$。右端的实际误差至多 $(e-r+2r)\tau$，由压缩算子的幂差估计得到。因此先把 $\tau$ 取得足够小，再选 $D,\epsilon$，可使
```math
 \|W-S_n^{\oplus D}\|<\gamma/3,\qquad
 \|q^0(W)-\Delta_{K'}(U,V)\|<\delta/8 .
```
同时保持 $\|W\|<1$。这里 $q^0$ 由 (9) 左端作同系数组合；固定 $\epsilon$ 后，$C=1+\sup_{U,V}\sum_j j|[z^j]q^0|$ 有限。

**再选新坐标。** 若新层为奇数，直接取 $S_{n+1}=W$。若为偶数，对每个 $h=(i,b,c)$，可先选可逆 $X_h$ 使
```math
   Z_h=X_h^{-1}W_i X_h,\qquad
   \|Z_h\|<\min(1/2,\gamma/3,\delta/(8C)).
```
例如把 $E_h$ 的标准正交基第 $j$ 项送到 $s^{-j}W_i^j b_i$，$b_i$ 是循环向量，则 $Z_h$ 是权 $s$ 的移位。再将 $X_h$ 整体乘充分小的正常数，最后选 $\eta_h$，满足 (1)，不会改变 $Z_h$。令
```math
        W^+=W\oplus\bigoplus_h(Z_h\oplus Z_h)\oplus 0_{\rm 补块}.
```
由 $W_iX_h=X_h Z_h$，有 $W^+U_h(x)=U_h(Z_hx)$ 和 $W^+V_h(x)=V_h(Z_hx)$，故保持全部新色。它在**正交**分解上距 $W\oplus0_R$ 小于 $\gamma/3$；由于 $q^0(0)=0$，相应多项式相差小于 $\delta/8$。这一估计不乘新色的条件数。

**最后串联。** 每一新色上，旧链、(2) 中归入该色的各链、补块的一维零链合在一起是一组链基。将每条链的尾接到下一条的首，乘充分小的非零数。全部链基此时已经固定，即使极不正交，也只有有限个有界秩一项。故可令整体扰动小于
$\min(\gamma/3,\delta/(8C),1-\|W^+\|)$。
所得 $S_{n+1}$ 是严格压缩，按色各一条链，由幂差估计所有 $q^0$ 的变化小于 $\delta/8$。于是两种新层都满足整体逼近，未归一化目标误差小于 $3\delta/8$。取 $q=q^0/(1+\delta/2)$，因 $\|\Delta(U,V)\|\le1$，有
```math
 \|q(S_{n+1})\|\le\frac{1+3\delta/8}{1+\delta/2}<1,\qquad
 \|q(S_{n+1})-\Delta(U,V)\|\le\frac{7\delta/8}{1+\delta/2}<\delta .
```
加行后不再要求原来的几何列逐条形成不变块，只要求各色整体不变。

## 5. 在没有新增几何关系的一层测试

记 $V_m^-,V_m^+:K_m\to K_{m-1}$ 为 $\sqrt2$ 倍首、末槽投影，均在新增 $R$ 上为零。对奇数 $k$，给定 $a\in L\setminus\{1\}$，考虑 $x,y\in K_k$ 满足
```math
 \|x\|,\|y\|\le2,\quad
 \operatorname{dist}(V_k^-x,M_{a,k-1})\ge1/k,\quad
 \|P_{A_{i,k-1}}V_k^+y\|\ge 1/k\quad (\forall i\not\le a),          \tag{10}
```
其中 $P$ 一律表示正交投影。此时有某一色 $i\not\le a$ 的**代数分量** $x_i\in A_{i,k-1}^D$ 首槽非零，否则距离为零。因为奇数层没有新增几何块，$V_k^+P_{A_{i,k}}=P_{A_{i,k-1}}V_k^+$，故同一色的 $P_{A_{i,k}}y$ 末槽也非零。对 $x_i,P_{A_{i,k}}y$ 用 (7)，只在第 $i$ 色作用所得多项式，其他色取零，按整体范数归一化并调相位，得到
```math
       \max_{U\in(\mathcal W_k)_1}\operatorname{Re}\langle Ux,y\rangle
                          \ \ge\ \mu_k>0 .                         \tag{11}
```
统一下界存在，因为左边连续而 (10) 是有限维紧集，且 $a$ 只有有限种。空集可跳过，取 $0<\mu_k\le1$。不需要估计斜投影作用在一个小误差上的大小；**检验距离时用原 Hilbert 范数，找到非零分量后才用斜坐标**。

## 6. 选参与极限

在第 $n$ 层完成后，令 $C_n$ 为上一步 (8) 实际所选的 $q$ 的 $\sum_j j|[z^j]q|$ 的统一有限上界，$C_0=0$。取
```math
 \delta_n=2^{-n-6}\min\big(\{1\}\cup\{\mu_k:k\le n,\ k\text{ 奇}\}\big).
```
以 $\delta=\delta_n,\gamma=\gamma_{n+1}$ 做 (8)，其中取正数满足
```math
 \gamma_1<1/8,\quad \gamma_{n+1}\le\gamma_n/2\ (n\ge1),\quad
 2d_n\gamma_{n+1}\le2^{-(n+1)d_n},\quad
 2(1+C_n)\gamma_{n+1}\le 2^{-n}.                                   \tag{12}
```
所有约束均在用到时已经确定。每次都选 $d_nD\ge 2d_n^2+B$。

任意 $U\in\mathcal B(K_n)$ 按后续所有 $\rho$ 延拓为 $\widehat U\in\mathcal B(H)$。因为 $\rho(U)J=JU$ 及伴随的对应等式，延拓等距、保乘、保伴随，不一定保单位。对 $q(0)=0$ 有 $q(\widehat U)=\widehat{q(U)}$。由 (8)、(12)，
```math
 S=\lim_n\widehat S_n,\qquad
 \|S-\widehat S_n\|\le 2\gamma_{n+1},\qquad
 \|S^{d_n}\|\le 2d_n\gamma_{n+1}.
```
故 $S$ 是拟幂零严格压缩，且上一步的所有 $q$ 满足
```math
                   \|q(S)-\widehat{q(S_n)}\|\le2^{-n}.             \tag{13}
```
不能在 $q$ 上任意加本层消失的多项式。另对每个 $x\in A_{i,j}$，在 $n\ge j$ 时 $\widehat S_n x=S_n x\in A_{i,n}$，故极限保持所有 $M_a$。这里不要求某个固定 $\widehat S_j$ 保持后加的几何关系。

## 7. 排除每一个额外不变空间

设 $N$ 是任意闭 $S$-不变子空间，令 $a=\bigvee\{b:M_b\subseteq N\}$。集合非空且有限，由 (4) 知 $M_a\subseteq N$。若严格包含，则 $a\ne1$，可取单位向量 $v\in N\setminus M_a$。对每个 $i\not\le a$，有 $M_i\nsubseteq N$，所以 $N^\perp\cap M_i^\perp$ 是 $N^\perp$ 中的真子空间。有限个真子空间不能覆盖复向量空间，故可取同一个单位向量
```math
               w\in N^\perp,\qquad P_{M_i}w\ne0\quad(i\not\le a).
```
记 $c=\min(\{\operatorname{dist}(v,M_a)\}\cup
\{\|P_{M_i}w\|:i\not\le a\})>0$。写 $P_l=P_{K_l}$，取
$0<\alpha<\min(1/4,c/8)$。由 (4) 的第二式，纯色上的正交投影强趋于 $P_{M_i}$。固定充分大的奇数 $k$，使 $1/k<c/2$，且
```math
 v_0=P_{k-1}v,\quad w_0=P_{k-1}w,\quad
 \|v-v_0\|,\|w-w_0\|<\alpha/4,\qquad
 \min_{i\not\le a}\|P_{A_{i,k-1}}w_0\|>3c/4 .
```
同时 $\operatorname{dist}(v_0,M_{a,k-1})\ge c-\alpha/4$。以下不再改变 $k$。

对 $l>k$ 令 $x=P_lv,\ y=P_lw$。在 $k+1,\ldots,l$ 各独立等概率取首、末槽之一，记 $V^s=V_{k+1}^{s_{k+1}}\cdots V_l^{s_l}$。每个 $V_j^\pm$ 都还原旧向量，且
```math
 \tfrac12(\|V_j^-u\|^2+\|V_j^+u\|^2)\le\|u\|^2 .
```
这在有 $R$ 时仍然成立，因为丢弃了与两槽正交的坐标。故
$\mathbb E\|V^s x-v_0\|^2\le\|x-v_0\|^2<\alpha^2/16$，对 $y,w_0$ 同样成立。至少一半的分支同时满足两误差小于 $\alpha$。在这些分支上，范数均小于 2；再取 $V_k^-,V_k^+$ 偏离 $v_0,w_0$ 至多 $\sqrt2\alpha$。因此 (10) 全部成立。

对好分支取 (11) 的 $U_s$，其余取零。于是
```math
       D_l=\mathbb E_s (V^s)^*U_sV^s,\qquad
       \operatorname{Re}\langle D_l x,y\rangle\ge\mu_k/2 .
```
先合并第 $k+1$ 个符号，再向上逐步合并。每对精确子节点贡献
$\tfrac12(V_j^-)^*U V_j^-+\tfrac12(V_j^+)^*V V_j^+=\Delta(U,V)$，在 $R$ 上正好为零。对近似节点用 (8)；两槽直和的误差取最大值，且每次产生的近似节点仍在相应单位球内。归纳得到
```math
 G_l=q_l(S_l)\in(\mathcal W_l)_1,\qquad
 \|G_l-D_l\|\le\sum_{j=k}^{l-1}\delta_j\le\mu_k/32 .
```
最后的 $q_l$ 属于 (13) 管辖的实际代表族。由 $\|\widehat G_l\|\le1$，
```math
 \operatorname{Re}\langle q_l(S)v,w\rangle
 \ge \mu_k/2-\mu_k/32-2^{-l}-\|v-P_lv\|-\|w-P_lw\|>0
```
对充分大的 $l$ 成立。这与 $v\in N,\ w\in N^\perp$ 及 $N$ 不变矛盾。故 $N=M_a$。至此 (4)、(5) 与分类给出序同构；特别是两个闭不变空间的交也是闭不变空间，只能对应格的交。证毕。

## 8. 交叉检验

[算子部分的独立手审](../notes/finite-join-operator-audit.md)逐项检查了 §§3–7。[独立的公共不变格构造](reflexive-finite.md)省去循环链与多项式插值，但共用并关系的几何列。[几何补证](finite-geometry.md)通过进一步缩小 (1) 的上界，独立推出交和有限项相消关系，特别给出 $M_3$ 原空间三项代数直和、对偶侧存在无限维关系空间的例子。

执行 `python -X utf8 operator-powers/check_finite_join.py` 可重建[有理数复算](finite-join-checks.json)和 [Lean 记录](finite-join-lean.json)。[复算程序](check_finite_join.py)枚举 2–6 元、按自然序给出线性扩张的 50 张格序表（同构可重复），检查 4,239 条关系、81 项对偶抵消、288 个理想模型端点系数及几组斜链串联。省去泛函修正的对照在 2,188 处失败。另有 95 个共同相似缩放检验和 5 组局部幂零检验。[Lean 源码](FiniteJoin.lean)的 8 条引理涵盖最大元选取、以分离为前提的分类、离散误差等，未证明 Hilbert 空间上的分离、紧性或无限极限。
