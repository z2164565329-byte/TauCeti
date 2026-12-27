# 梅纳德原始筛法为什么停在 12

梅纳德研究有界素数间距时，从一组候选位置里筛出至少两个素数。原论文用到的五个位置是 0、2、6、8、12。允许换掉全部位置、优化所有权重，并把素数分布参数任意推近 1，照同一个判据能把跨度降到 10 吗？

**这个判据能达到的最小跨度恰好是 12。** 平移之后，达到 12 的配置只有两种。

| 配置 | 第一个位置 | 第二个 | 第三个 | 第四个 | 第五个 |
| --- | ---: | ---: | ---: | ---: | ---: |
| 原论文 | 0 | 2 | 6 | 8 | 12 |
| 镜像 | 0 | 4 | 6 | 10 | 12 |

[最小跨度定理](TauCeti/NumberTheory/Maynard/Diameter.lean#L50-L61) · [全部取等情形](TauCeti/NumberTheory/Maynard/Diameter.lean#L40-L48) · [验证方法](#verification)

这里研究[梅纳德命题 4.2](https://arxiv.org/pdf/1311.4600#page=6)的数值条件。给定一个有 $k$ 个元素的可容许集合 $H$，考虑

$$\exists\,0<\theta<1,\quad \theta M_k/2>1.$$

$M_k$ 是原始单纯形上所有可容许平方可积权重的变分上确界，$\theta$ 是可自由选取的数值参数。要把这个计算应用到素数上，还需要相应的素数分布定理。本文没有证明 Elliott–Halberstam 猜想，也没有给真实的相邻素数间距规定下限。改变筛法或积分区域后，判据也会改变。

## 为什么恰好是五个位置

1. [加权积分不等式](TauCeti/NumberTheory/Maynard/Weighted.lean#L147-L174)给出 $M_k\le k\log k/(k-1)$（$k\ge 2$）。这是 [Polymath 的推论 6.4](https://arxiv.org/pdf/1407.4897#page=44)。固定其他坐标后，设剩余长度为 $a$。沿自由坐标 $x$，权重 $1/(a+(k-1)x)$ 的积分与正数 $a$ 无关。把所有坐标的不等式加起来，分母之和正好是 $k$。
2. 上界在 $k=4$ 时仍小于 2。在 $k=5$ 时，[梅纳德的多项式](VERIFY-MAYNARD.md)给出下界 $1417255/708216>2$，在六维用一次多项式得到 $107/52$。从七维起，直接使用剩余长度，得到 $3k/(k+3)>2$。这给出[全维数的充要条件](TauCeti/NumberTheory/Maynard/Thresholds.lean#L48-L91)，也就是 $M_k>2$ 当且仅当 $k\ge5$。
3. 在任何 12 个单位长的闭区间里，分别选定模 2、模 3 缺少的余数，只有六种组合。每种最多留下五个位置，能留下五个的仅有上表两种。它们也通过了所有素数模数的可容许性检查。[组合证明](TauCeti/NumberTheory/Admissible/Sets.lean#L124-L189)不预设起点和终点属于候选集。

当 $\theta\le 1/2$ 时，同一判据要求 $M_k>4$。[同一对数上界](TauCeti/NumberTheory/Maynard/Thresholds.lean#L104-L128)能排除 $k\le 50$ 的所有情况。从 51 起，超过 4 的是这个上界，仅此不能推出 $M_{51}>4$。

四个变更模块通过了 Lean 构建、内核重放和 14 项环境检查。69 个声明的传递依赖只使用了 Lean 常规的命题外延、经典选择和商类型公理。

## Verification

The classification of five shifts and the logarithmic upper bound were submitted to Tau Ceti in [#73491](https://github.com/TauCetiProject/TauCeti/pull/73491) and [#73133](https://github.com/TauCetiProject/TauCeti/pull/73133). This branch combines them with the independently verified [five-variable witness](TauCeti/NumberTheory/Maynard/LowerBound.lean). The combined result is published in this fork. Prepared by [z2164565329-byte](https://github.com/z2164565329-byte) with OpenAI Codex.

~~~sh
lake exe cache get
lake build TauCeti.NumberTheory.Maynard.Diameter
lake env lean --stdin <<'LEAN'
import TauCeti.NumberTheory.Maynard.Diameter
open TauCeti.SieveMaynard
#check two_lt_maynardM_iff
#check least_diameter_two
#check extremal_patterns
#check fifty_one_le_of_half_level
#print axioms least_diameter_two
#print axioms extremal_patterns
#print axioms fifty_one_le_of_half_level
LEAN
~~~
