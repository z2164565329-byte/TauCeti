# 924 种替换，恰好 46 种能过关

**在梅纳德有界素数间距证明的一个变分问题中，把维数从 105 降到 104，允许换掉原来的一个单项式。把加权次数限制在 14 以内，全部 924 种选择现在都有确切答案。**

[Lean 充要条件](TauCeti/NumberTheory/Maynard/SwapCount.lean#L67-L75) · [精确计数](TauCeti/NumberTheory/Maynard/SwapCount.lean#L77-L96) · [独立的有理数复算](check_swaps.py) · [最少需要换几项](VERIFY-DEGREE.md)

这个问题来自菲尔兹奖得主詹姆斯·梅纳德对有界素数间距的研究。他需要让一个积分比值严格大于 4。在[原论文第 412 页的公式 (8.15)](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n1-p07-p.pdf#page=30)，他借助 42 个单项式在 105 维越过了这条线。

我们在 104 维考察同一个积分比值。原来 42 个单项式的最优值约为 3.99868345，怎样调实数系数都无法过 4。允许更换单项式并重新调整所有系数，会怎样？

令 $P_j=\sum_i t_i^j$。把单项式 $(1-P_1)^b P_2^c$ 简记作 $(b,c)$，加权次数为 $b+2c$。从次数不超过 11 的 42 项中删掉一项，再从 12 到 14 次的 22 个新项中选一项加入。每一种选择都允许重新设置所有实数系数，包括把某些系数设为零。

| 加入的项 | 哪些旧项可以删 | 能超过 4 | 至多 3.99999999 |
| --- | --- | ---: | ---: |
| $(6,4)$ | [第一组完整清单](TauCeti/NumberTheory/Maynard/WinA.lean#L27-L32) | 28 | 14 |
| $(4,5)$ | [第二组完整清单](TauCeti/NumberTheory/Maynard/WinB.lean#L27-L31) | 18 | 24 |
| 其他 20 项 | 全部失败 | 0 | 840 |
| **总计** | **42 × 22** | **46** | **878** |

例如删去常数项 $(0,0)$，上面两项都能让比值超过 4。但如果删掉的是一次项 $(1,0)$，这两项也都无济于事。

**怎样排除无穷多种实数系数？** 把积分写成二次型。对 20 个新项，哪怕保留原来全部 42 项再加一个新项，积分比值也无法超过 3.99999999。对余下两个新项中的失败情形，逐一检验证明二次型非负的证书。成功的情形只需 12 组整数系数，因为一些向量能同时适用于多种删除方式。

结论的范围是这个 104 维多项式族。[Polymath 团队](https://arxiv.org/pdf/1407.4897#page=58)已在更大的函数族中使 54 维的比值超过 4。这里没有改变任何素数间距纪录。

本页和证明由 [z2164565329-byte](https://github.com/z2164565329-byte) 与 OpenAI Codex 在个人分支上完成。这里给出了机器可核验的推导，尚未经过同行评议。

## All one-term replacements through weighted degree fourteen

Write $S_d=\{(b,c)\in\mathbb N^2:b+2c\le d\}$. For $a\in S_{11}$ and $v\in S_{14}\setminus S_{11}$, consider the zero extension from the unit simplex of polynomials supported on $(S_{11}\setminus\{a\})\cup\{v\}$. Does some real coefficient vector give the [Maynard integral quotient](TauCeti/NumberTheory/Maynard/Family.lean#L32-L62) strictly greater than four?

The [equivalence](TauCeti/NumberTheory/Maynard/SwapCount.lean#L67-L75) answers yes precisely for the two lists in the table. The [negative theorem](TauCeti/NumberTheory/Maynard/SwapCount.lean#L44-L63) gives a uniform bound for every coefficient vector outside the lists. The proof combines

* [shared original columns](TauCeti/NumberTheory/Maynard/SharedColumns.lean) and [20 exclusions on supersets](TauCeti/NumberTheory/Maynard/Rejected.lean),
* [38 certificates](TauCeti/NumberTheory/Maynard/Border.lean#L977-L1021) for the remaining losses, rechecking just the row and column at the new coordinate,
* [six witness vectors for the first insertion](TauCeti/NumberTheory/Maynard/WinA.lean#L346-L365) and [six for the second](TauCeti/NumberTheory/Maynard/WinB.lean#L359-L378).

The [coefficient comparison](TauCeti/NumberTheory/Maynard/Bounds.lean) allows for entrywise errors with an explicit positive margin. The use of rational data inside the certificates places no arithmetic restriction on the real coefficients in the upper bounds. The [count](TauCeti/NumberTheory/Maynard/SwapCount.lean#L77-L96) filters the finite set of choices by the existence of a real witness, then proves this filter equal to the explicit finite lists.

## Verification

Use the [existing checkout instructions](VERIFY-42.md#verification), or start with the following commands. Building sequentially reduces peak memory.

```sh
git clone --single-branch --branch proof/maynard-variational https://github.com/z2164565329-byte/TauCeti.git maynard-check
cd maynard-check
lake exe cache get
LEAN_NUM_THREADS=1 lake build TauCeti.NumberTheory.Maynard.SwapCount
lake env lean -DwarningAsError=true VerifySwaps.lean
python3 check_swaps.py
```

[VerifySwaps.lean](VerifySwaps.lean) checks examples and prints the axiom dependencies of the main results. The independent [Python checker](check_swaps.py) builds the matrices directly from factorials, using only the standard library. It does not read the Lean certificates. Its [Schur complement test](VERIFY-DEGREE.md#verification) classifies all 924 replacements at both thresholds using exact fractions.
