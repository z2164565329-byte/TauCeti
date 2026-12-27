# 有界素数间距证明里的 105 维计算

**在菲尔兹奖得主詹姆斯·梅纳德的论文中，为什么超过 4 很重要？**

梅纳德证明了有无穷多对相邻素数之差不超过 600。关键步骤之一，是让一个由多重积分组成的比值严格超过 4。配合筛法、素数分布估计和一个含 105 个元素、直径为 600 的可容许集合，这个门槛才会给出关于素数的结论。

我们在 Lean 4 中逐步验证了[原论文](https://arxiv.org/abs/1311.4600)命题 4.3 的前两部分。从单纯形上的积分出发，写成两个有理二次型，再给出具体的多项式。对论文用到的 105 维问题，一张含 42 个整数的表确定了一个满足要求的试验函数。Lean 严格证明

$$
  M_5\ \ge\ \frac{1417255}{708216}\ >\ 2,
  \qquad M_{105}\ >\ \frac{400206974}{100000000}\ =\ 4.00206974.
$$

[最终定理](TauCeti/NumberTheory/Maynard/LowerBound.lean#L70-L98) · [整数表与严格比较](TauCeti/NumberTheory/Maynard/Witness.lean#L30-L103) · [如何复核](#verification)

这是有界素数间距证明中的变分部分。这里的 $M_k$ 采用平方可积函数类。没有在本分支完成从筛法到 600 的全套证明，也没有证明孪生素数猜想。以上数字是下界。

## 同一个积分，为什么从 0 变成了 1/2520？

在[引理 8.1](https://arxiv.org/pdf/1311.4600#page=21)中，按非零坐标数分组时还要考虑没有非零坐标的情形。若总次数为 0，全零向量是唯一的分拆。如果从 1 开始求和，这一项便会消失。

例如，令 $\mathcal R_5=\{t\in\mathbb R_{\ge0}^5:\sum_i t_i\le1\}$，则

$$
  \int_{\mathcal R_5} (1-\textstyle\sum_i t_i)^2\,dt
  =\frac{2!}{7!}=\frac{1}{2520}.
$$

[Lean 中的算例](VerifyMaynard.lean#L10-L26)同时用两条公式复核这个值。这处[已知勘误](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/SieveMethodsAndPrimePatterns/README.md#46-lower-bounds-for-m_k)只需在总次数为 0 时补项。我们证明了[对任意维数成立的修正公式](TauCeti/NumberTheory/Maynard/Simplex.lean#L38-L65)。论文主定理依然成立。

## Small gaps between primes · Maynard's Proposition 4.3 (1) and (2)

The test functions are supported on the coordinate simplex. We use the
[square-integrable version](TauCeti/NumberTheory/Maynard/Basic.lean#L28-L55)
of the variational class from the Tau Ceti roadmap. For the polynomial witnesses
all integrals are ordinary finite integrals.

* [Power-sum moments](TauCeti/Analysis/SpecialFunctions/Gamma/Dirichlet/PowerSum.lean)
  follow from Dirichlet's integral and the multinomial theorem.
* [The first Gram identity](TauCeti/NumberTheory/Maynard/Polynomial.lean#L73-L93)
  expands the square. [The second](TauCeti/NumberTheory/Maynard/Fiber.lean#L71-L130)
  integrates out a coordinate, then expands the square on the smaller simplex.
* For the [five-dimensional polynomial](TauCeti/NumberTheory/Maynard/Five.lean)
  the exact ratio is $1417255/708216$. In dimension 105 the numerical search
  suggested integer coefficients. The inequalities in Lean use exact rational
  arithmetic. [Admissibility and the supremum argument](TauCeti/NumberTheory/Maynard/LowerBound.lean)
  turn these finite checks into variational lower bounds.
* As a comparison, [powers of the unused mass](TauCeti/NumberTheory/Maynard/Power.lean#L119-L144)
  approach 4 along a sequence of dimensions but stay strictly below 4.

The proofs are by [z2164565329-byte](https://github.com/z2164565329-byte)
with OpenAI Codex, formalizing results of [James Maynard](https://arxiv.org/pdf/1311.4600#page=24).
[AxiomMath's PrimeGapsLib](https://github.com/AxiomMath/PrimeGapsLib/blob/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsTheory/Variational/M105.lean)
already gives another Lean proof of the 105-dimensional bound. No priority claim is made.

This personal branch combines three independent upstream submissions
([Gram computations](https://github.com/TauCetiProject/TauCeti/pull/73107),
[variational theory](https://github.com/TauCetiProject/TauCeti/pull/73133),
[corrected moments](https://github.com/TauCetiProject/TauCeti/pull/73140))
with the three files proving the two identities and the bounds.
It does not imply acceptance of the combined work by Tau Ceti.

## Verification

All 169 local declarations across the fifteen new modules passed kernel replay and the axiom audit.
The base tree is [Tau Ceti at 28c6021](https://github.com/TauCetiProject/TauCeti/commit/28c6021624fd8a34249cc749e8da87bafa2424b2).
Use the checked-in toolchain and dependency manifest with Lean installed via elan.

```sh
git clone --single-branch --branch proof/maynard-variational https://github.com/z2164565329-byte/TauCeti.git maynard-check
cd maynard-check
lake exe cache get
lake build TauCeti.NumberTheory.Maynard.LowerBound TauCeti.NumberTheory.Maynard.Power TauCeti.NumberTheory.Maynard.Simplex
lake env lean -DwarningAsError=true VerifyMaynard.lean
python3 check_maynard.py
```

[VerifyMaynard.lean](VerifyMaynard.lean) checks the statements and prints the
axioms of fourteen declarations. The only allowed axioms are `propext`,
`Classical.choice` and `Quot.sound`. [The optional Python cross-check](check_maynard.py)
reads the integer rows from the Lean source, independently integrates the
polynomial in one variable and evaluates both forms with exact fractions.
The Python script is outside the trusted proof.
