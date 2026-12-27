# 104 维里，换掉一项就能过 4

**同样是 42 个单项式。沿用梅纳德的选择，怎样调系数都过不了 4。换掉其中一项，重新求系数，就能过。**

[一条定理看完整对比](TauCeti/NumberTheory/Maynard/OneChange.lean#L70-L87) · [42 个整数](TauCeti/NumberTheory/Maynard/Swap.lean#L27-L98) · [严格上下界](TauCeti/NumberTheory/Maynard/Tight.lean#L34-L97) · [复核方法](#verification)

菲尔兹奖得主詹姆斯·梅纳德研究有界素数间距时，需要一个积分比值严格大于 4。在[论文第 412 页，公式 (8.15)](https://annals.math.princeton.edu/wp-content/uploads/annals-v181-n1-p07-p.pdf#page=30)，他选了 42 个单项式，在 105 维得到了约 4.0020697 的值。这是证明无穷多对相邻素数相差不超过 600 的一个关键步骤。

我们把维数减到 104，问了两个问题。原来的 42 项是否还有可能？如果不能，最少换几项就可以？

| 维数 | 可选的单项式 | 项数 | 结果 |
|---|---|---:|---|
| 105 | 原论文选取的全部项 | 42 | 最优值约 4.00206976 |
| 104 | 原论文选取的全部项 | 42 | 最优值约 3.99868345 |
| 104 | 去掉常数项，加入一个 14 次项 | 42 | 具体例子大于 4.00043348 |
| 105 | 只保留加权次数不超过 10 的项 | 36 | 最优值约 3.99141964 |

**在 104 维，只需替换一项。** 这里说的是更换一个单项式，所有系数都允许重新优化。上界覆盖全部实数系数。我们为替换后的基给出一组整数系数，它的比值是一个精确分数。表里给这个例子列的是下界，另外三行则给出最优值的近似数。

这里允许把最高加权次数从 11 提高到 14。这组计算没有说明 104 维是极限，也没有刷新素数间距纪录。[Polymath 团队](https://arxiv.org/pdf/1407.4897#page=58)早已用更丰富的函数族在 54 维越过 4。这里给出的是对论文指定函数族的精确比较，以及一个可由 Lean 检验的单项替换方案。

作者为 [z2164565329-byte](https://github.com/z2164565329-byte) 与 OpenAI Codex。个人研究分支，未经过同行评议，不主张首创。[前置证明](VERIFY-MAYNARD.md)介绍了从积分到有理数二次型的推导和已有的 Lean 工作。

## One replacement in Maynard's 42-term family

Put $P_j(t)=\sum_{i=1}^k t_i^j$. Use the simplex $t_i\ge0$, $P_1(t)\le1$, with zero extension outside it. Let $S_D=\{(b,c)\in\mathbb N^2:b+2c\le D\}$.
Write $R(k,D)$ for the supremum of the ratio $\sum_m J_k^{(m)}(F)/I_k(F)$ over **all real** coefficient vectors with $I_k(F)>0$ and

$$
 F(t)=\sum_{(b,c)\in S_D} a_{b,c}(1-P_1(t))^b P_2(t)^c.
$$

The [Lean definition](TauCeti/NumberTheory/Maynard/RealPolynomial.lean#L30-L43) uses this ratio directly. Each row below gives $l < R(k,D) \le u$, with both endpoints exact rationals and $u-l=10^{-50}$.

| $k,D$ | Lower endpoint $l$ | Upper endpoint $u$ |
|---|---|---|
| 104, 11 | `3.99868344712890885770722084900355180868089892672658` | `3.99868344712890885770722084900355180868089892672659` |
| 105, 11 | `4.00206976193804713686805879340335542151374432794973` | `4.00206976193804713686805879340335542151374432794974` |
| 105, 10 | `3.99141963514253235023988487502187834391239647982360` | `3.99141963514253235023988487502187834391239647982361` |

In dimension 104, keep 41 terms of $S_{11}$ and replace $(0,0)$ by $(6,4)$.
The new term is $(1-P_1)^6 P_2^4$, so the maximum weighted degree rises to 14.
[The support theorem](TauCeti/NumberTheory/Maynard/Swap.lean#L77-L98) checks both set differences and nonvanishing of all 42 new coefficients. The ratio of this one vector, computed directly over the rationals, is

```text
14036593053603207708474511761639905725343741088116
/ 3508768016323052720126296788993791097818698997333
```

In particular, [Lean proves](TauCeti/NumberTheory/Maynard/OneChange.lean#L46-L87)
$R(104,11)<4<4.00043348215211<M_{104}$. The upper bound concerns the restricted polynomial family. The lower bound on the right concerns the full square-integrable variational class. Nothing here asserts the optimality of the new vector or a new bound on prime gaps.

## Why the upper bound covers every real vector

For the rational matrices $I,J$ and proposed upper bound $q$, the certificate
uses a positive scale $T$, integers in the columns of $L$ and a padding parameter $B$. In dimension $n$ of the coefficient space it checks every entry of

$$
 E=T(qI-J)-L^{\mathsf T}L-nB\,\mathrm{Id},\qquad |E_{ij}|\le B .
$$

By $2|x_i x_j|\le x_i^2+x_j^2$, the last term costs at most $nB\sum_i x_i^2$.
The diagonal padding covers that cost. The remaining sum of squares is nonnegative.
[The soundness proof](TauCeti/NumberTheory/Maynard/Bounds.lean) is in Lean.
The three certificates check $42^2+42^2+36^2=4824$ ordered entries.
The numerical search supplied candidates only. Lean verifies the integer and rational data using its kernel.

## Verification

Use the checked-in Lean toolchain with elan. The three large, independent
computations can be built separately to limit peak memory use.

```sh
git clone --single-branch --branch proof/maynard-variational https://github.com/z2164565329-byte/TauCeti.git maynard-check
cd maynard-check
lake exe cache get
lake build TauCeti.NumberTheory.Maynard.K104
lake build TauCeti.NumberTheory.Maynard.K105
lake build TauCeti.NumberTheory.Maynard.D10
lake build TauCeti.NumberTheory.Maynard.OneChange
lake env lean -DwarningAsError=true VerifyEnclosures.lean
python3 check_enclosures.py
```

[VerifyEnclosures.lean](VerifyEnclosures.lean) checks the comparison and prints
the axiom dependencies of fifteen declarations. The allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`.
[The optional Python check](check_enclosures.py) recomputes the forms and
verifies all residuals using exact fractions. It also counts negative
pivots of the two matrix pencils by fraction-free symmetric elimination.
The eigenvalue-count diagnostic is separate from the Lean result.
