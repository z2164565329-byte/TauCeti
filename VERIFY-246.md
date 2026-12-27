# 素数间距证明里的 246 从哪里来

[Polymath 团队](https://arxiv.org/pdf/1407.4897#page=1)证明过，间距不超过 246 的相邻素数有无穷多对。证明中有一个具体的排布问题。要给素数留下 50 个候选位置，能否把最左和最右的位置挤得更近？

**跨度 246 已经最小。** 把起点平移到 0，所有达到这个最小值的排法恰好有 **22 种**。没有一种左右对称，翻转之后得到 11 对。

![每行 50 个位置，上下两行互为镜像，共 11 对](admissible-246.svg)

一组整数位置称为「可容许」，如果对每个素数 $p$，总有至少一个余数没有出现。否则无论怎样整体平移，都会有一个位置被 $p$ 整除。这里的点是候选位置，不要求它们本身是素数。

## 这一步能说明什么

[梅纳德原始命题 4.2](https://arxiv.org/pdf/1311.4600#page=6)用到的数值条件是 $\theta M_k/2>1$。其中 $k$ 是候选位置数，$M_k$ 是原始单纯形上对所有允许权重优化得到的上确界。若素数分布参数 $\theta\le 1/2$，单靠这个判据能做到 246 吗？

1. [加权积分上界](TauCeti/NumberTheory/Maynard/Weighted.lean#L147-L174)给出 $M_k\le k\log(k)/(k-1)$，适用于 $k\ge2$。对所有 $k\le50$，[Lean 已验证](TauCeti/NumberTheory/Maynard/Thresholds.lean#L104-L128) $M_k<4$。
2. 因此原始判据需要至少 51 个位置。任意 51 个可容许位置的跨度至少为 252。**换遍权重和排法，在这个参数范围内仍然达不到 246。** [Lean 证明](TauCeti/NumberTheory/Maynard/Barrier.lean#L28-L49)还给出严格不等式 $\theta M_k/2<1$。
3. 252 是这里的必要下限。这个论证没有断言 252 可以达到。改变筛法或参数范围会改变结论。允许 $\theta$ 任意接近 1 时，同一数值判据能达到的[最小跨度是 12](VERIFY-TWELVE.md)。

## 已核验的全体最优配置

| 候选数 | 最小跨度 | 只去掉平移 | 再去掉镜像 |
| ---: | ---: | ---: | ---: |
| 3 | 6 | 2 | 1 |
| 50 | 246 | 22 | 11 |
| 51 | 252 | 22 | 11 |
| 54 | 270 | 26 | 13 |

[最小跨度和精确计数](TauCeti/NumberTheory/Admissible/Optimal.lean#L142-L234) · [三元组与反射配对](TauCeti/NumberTheory/Admissible/Mirror.lean#L23-L130) · [镜像计数](TauCeti/NumberTheory/Maynard/Barrier.lean#L51-L62)

把最小位置移到 0。对从 2 到 23 的素数逐个选择缺少的非零余数，删除对应位置。如果剩余位置已经不够，就停止这一支。每个可容许集合都包含在至少一条分支里。Lean 验证了这一步不会漏解，还验证了最后的候选集全部恰有目标大小。因此不用再枚举它们的子集。最后，去掉重复集合，检查可容许性、端点和反射。

[Polymath 论文定理 3.3 的前四项与 §10.1](https://arxiv.org/pdf/1407.4897#page=73)给出表中最小跨度，其中 246、252、270 归功于 Clark 与 Jarvis（2001 年）。本分支给出这些有限结论的 Lean 证明、精确计数及原始判据的限制。这里没有重新证明无穷多对素数的定理，也不主张最先发现这些数值。

## Reproduce

Prepared by [z2164565329-byte](https://github.com/z2164565329-byte) with OpenAI Codex. The three additional Lean modules passed kernel replay for 81 safe declarations and 14 scoped linter checks. The transitive axiom audit included the compiler-generated recursive helper as well. Only the three standard axioms were found.

~~~sh
lake exe cache get
lake build TauCeti.NumberTheory.Maynard.Barrier
lake env lean --stdin <<'LEAN'
import TauCeti.NumberTheory.Maynard.Barrier
open TauCeti.SieveMaynard
#check Diameter.three
#check Diameter.fifty.least (by decide)
#check Diameter.fifty_one
#check Diameter.fifty_four
#check Diameter.polymath_counts
#print axioms Diameter.polymath_counts
#print axioms below_threshold_at_246
#print axioms diameter_ge_252_of_half_level
LEAN
python3 check_diameters.py
python3 check_diameters.py --json
~~~

The [Python script](check_diameters.py) enumerates the coordinates with ordinary sets. The Lean proofs use a separate bit encoding and do not depend on the script.
