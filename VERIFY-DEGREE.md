# 梅纳德的 42 项式，降一维后至少要换几项？

**把 105 维降到 104 维，仍然只给 42 个位置。加权次数最多为 12 或 13 时，必须换掉至少两项。允许 14 次时，换一项就够。**

[Lean 充要条件](TauCeti/NumberTheory/Maynard/SharpDegree.lean#L79-L115) · [两个 12 次项的构造](TauCeti/NumberTheory/Maynard/NewWitness.lean#L26-L91) · [原来 42 项的精确上界](VERIFY-42.md)

这个问题来自菲尔兹奖得主詹姆斯·梅纳德对有界素数间距的研究。他需要让一个积分比值严格大于 4。在[原论文第 412 页的公式 (8.15)](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n1-p07-p.pdf#page=30)，他借助 42 个单项式在 105 维越过了这条线。

我们在 104 维考察同一个积分比值。原来 42 个单项式的最优值约为 3.99868345，怎样调实数系数都无法过 4。允许更换单项式并重新调整所有系数，会怎样？

| 允许的最高加权次数 | 最少换几项才能过 4 | 可核验的例子 |
| --- | --- | --- |
| 11 或更低 | 不可能 | [原来的上界](TauCeti/NumberTheory/Maynard/SharpDegree.lean#L36-L45) |
| 12 或 13 | 2 项 | [整数系数给出大于 4.00055 的比值](TauCeti/NumberTheory/Maynard/NewWitness.lean#L26-L91) |
| 14 或更高 | 1 项 | [去掉常数项，加入一个 14 次项](TauCeti/NumberTheory/Maynard/OneChange.lean#L70-L87) |

令 $P_j=\sum_i t_i^j$，把 $(1-P_1)^b P_2^c$ 记作 $(b,c)$，它的加权次数是 $b+2c$。原来的 42 项是所有加权次数不超过 11 的项。第二行的例子去掉 $(0,0)$ 和 $(3,3)$，加进 $(6,3)$ 和 $(4,4)$。给出的 42 个整数系数都不为零。

最难的是证明“一项绝对不够”。把次数扩到 13，有 14 个新项可供选择。即使保留全部 42 项，再额外加入其中任意一个，所有实系数的积分比值仍至多为 3.99999999。换一项当然也不行，因为相当于在这个更大的空间里把某个旧项的系数设为零。

这条定理刻画的是指定多项式族的最小改动。它没有刷新素数间距纪录。[Polymath 团队](https://arxiv.org/pdf/1407.4897#page=58)已用更丰富的函数族在 54 维越过 4。这里也不主张首次发现。

个人研究分支，由 [z2164565329-byte](https://github.com/z2164565329-byte) 与 OpenAI Codex 共同完成。机器核验和独立同行评议是不同的环节，本页的分类尚未经过同行评议。

## Exact classification in dimension 104

Use the zero extension of the polynomial outside the unit simplex. Let $S_d=\{(b,c)\in\mathbb N^2:b+2c\le d\}$. For arbitrary natural numbers $d,r$, [Feasible](TauCeti/NumberTheory/Maynard/SharpDegree.lean#L79-L85) means that there is a set $S\subseteq S_d$ with $|S|=42$ and $|S\setminus S_{11}|\le r$ on which **some real vector** has Maynard quotient above four. All coefficients can be retuned. The negative results include vectors with zero entries.

$$
\operatorname{Feasible}(d,r) \iff (d\ge14\land r\ge1)\lor(d\ge12\land r\ge2).
$$

[Family.lean](TauCeti/NumberTheory/Maynard/Family.lean#L32-L62) defines the actual functions and proves monotonicity. [SharedColumns.lean](TauCeti/NumberTheory/Maynard/SharedColumns.lean) certifies the original block of the comparison matrix for both 42 and 43 terms. [Rejected.lean](TauCeti/NumberTheory/Maynard/Rejected.lean) rules out 20 possible additions, including every addition of weighted degree 12 or 13. Each such case only requires checking the new row and column. [The soundness argument](TauCeti/NumberTheory/Maynard/Bounds.lean) uses a sum of squares with an explicit allowance for the entrywise error. [ExtendedMoments.lean](TauCeti/NumberTheory/Maynard/ExtendedMoments.lean) links the rational matrix entries to the integral formulas.

## Verification

Use the [existing checkout instructions](VERIFY-42.md#verification), or start with the following commands. Building sequentially reduces peak memory.

```sh
git clone --single-branch --branch proof/maynard-variational https://github.com/z2164565329-byte/TauCeti.git maynard-check
cd maynard-check
lake exe cache get
LEAN_NUM_THREADS=1 lake build TauCeti.NumberTheory.Maynard.SharpDegree
lake env lean -DwarningAsError=true VerifyDegree.lean
python3 check_swaps.py
```

[VerifyDegree.lean](VerifyDegree.lean) specializes the equivalence at the two breakpoints and prints the axiom dependencies. [check_swaps.py](check_swaps.py) independently reconstructs the matrices from factorials, checks the two-change example and considers all 924 single swaps through degree 14. Its exact Schur complement calculation uses no numerical tolerances or Lean certificates.

At a threshold $c$, write $H$ for the original block of $cI-J$ and $(w,h)$ for the new column including its diagonal. The checker certifies that $H$ is positive definite. A negative direction must use the new coordinate, so scale that coordinate to one. Put $q=H^{-1}w$. If old coordinate $i$ is constrained to vanish, the exact minimum is

$$
h-w^\mathsf T q + \frac{q_i^2}{(H^{-1})_{ii}}.
$$

Indeed, completing the square gives the first two terms, and the squared distance to the coordinate hyperplane in the $H$ metric gives the last one. Testing at both $4$ and $3.99999999$ gives the same 46 successful choices. The other 878 cannot exceed the lower threshold.
