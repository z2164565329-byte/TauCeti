# A prime to the right of every real x ≥ 4

**The coefficient is 7/8.** For every real $x\ge 4$ the following interval contains a prime

$$
\left(x,\ x+\frac78\sqrt{x}\log x\right].
$$

The left endpoint is open. Taking $x=p_n$ gives the bound on the next prime directly.
The companion interval $(x-\tfrac78\sqrt x\log x,x]$ works for all real $x\ge 2$.

[Final theorem](SevenEighths.lean#L25-L47) ·
[Reproduction script](verify-with-rh.py) ·
[Lean community statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)

The [four application theorems](SevenEighths.lean#L25-L47) take no RH parameter.
They apply the interval results to the theorem [`riemannHypothesis`](https://github.com/leanprover-community/riemann-hypothesis/blob/cd181234705059a5719c24808d66945e79a23cab/src/Main.lean#L5-L6)
of Levent Alpöge with Claude. This branch contributes the prime interval
argument and its Lean formalization. The proof of RH is external.

[Parameterized Lean proofs](TauCeti/NumberTheory/LSeries/RiemannZeta/PrimeIntervals.lean#L37-L118) ·
[Check the types and axioms](CheckSevenEighths.lean) ·
[Original Theorem 5, page 5](https://arxiv.org/pdf/1708.04122#page=5) ·
[Tau Ceti roadmap §2.5](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/TauCetiRoadmap/ExplicitPrimeCounting/README.md#25-short-intervals-under-the-riemann-hypothesis)

## What the comparison means

Carneiro, Milinovich and Soundararajan proved the interval theorem with
coefficient $22/25=0.88$. The Lean proof here uses $7/8=0.875$, a reduction
of $1/176$ of that length. The [two corollaries](TauCeti/NumberTheory/LSeries/RiemannZeta/PrimeIntervals.lean#L63-L75)
give their interval and gap conclusions. The roadmap's additional finite
verification input `PrimeGapLogSquareVerified` is unnecessary for this argument.
The comparison is with that specific theorem. For context, [Giraudin, Theorem 1](https://hexagonmath.org/pdf/2611.00992v1#page=1)
gives a smaller coefficient, $0.8513$. This is a formal proof of the stated
bound, with no claim to priority or to the best published constant.

## How the proof works

| Starting point | Main argument |
| --- | --- |
| $4\le x<65536$ | [A finite chain of primes](TauCeti/NumberTheory/LSeries/RiemannZeta/PrimeIntervals/Small.lean) with rational certificates for the logarithmic inequalities |
| $65536\le x\le e^{64}$ | [One geometric second difference](TauCeti/NumberTheory/LSeries/RiemannZeta/PrimeIntervals/Single.lean) of a first Riesz sum |
| $x\ge e^{64}$ | [Eleven overlapping triangles](TauCeti/NumberTheory/LSeries/RiemannZeta/PrimeIntervals/Ten.lean) and a pair of cosine polynomials |

For the large range put $R=\sqrt x$, $L=\log R$, $D=7L/40-1/1000$ and $r=1+D/R$.
The [choice of step](TauCeti/NumberTheory/LSeries/RiemannZeta/PrimeIntervals/Step.lean) gives
$x r^{10}\le x+(7/8)\sqrt x\log x$.

Suppose $(x,xr^{10}]$ contains no prime. Center triangles at $x r^i$,
for $0\le i\le 10$. The nine interior triangles then see only higher
prime powers. Each end triangle may see primes in its one outer half.
[Weighted Brun–Titchmarsh](TauCeti/NumberTheory/LSeries/RiemannZeta/PrimeIntervals/Wings.lean) controls these halves,
and [local bounds for higher powers](TauCeti/NumberTheory/LSeries/RiemannZeta/PrimeIntervals/Powers.lean)
control the other contribution.

On the zero side, RH makes the spectral weights nonnegative.
A [degree 36 cosine majorant](TauCeti/Analysis/SpecialFunctions/Trigonometric/CosineMajorant.lean)
bounds a degree 5 cosine polynomial in absolute value. The
[transfer theorem](TauCeti/NumberTheory/LSeries/RiemannZeta/Riesz/Transfer.lean) compares the eleven differences with
values near 1 where there are no primes to sum. This uses the full series of zeros.

The [eleven-point inequality](TauCeti/NumberTheory/LSeries/RiemannZeta/PrimeIntervals/Eleven.lean) and the
[lower bounds](TauCeti/NumberTheory/LSeries/RiemannZeta/PrimeIntervals/Local.lean) are incompatible.
Indeed, writing $C=2.01D+0.71(4\log L+1)$, they would imply

$$
65232(D-0.005)-2616C\le 10484(L-\log L+0.75)+114784(r-1).
$$

[Balance.lean](TauCeti/NumberTheory/LSeries/RiemannZeta/PrimeIntervals/Balance.lean) proves the strict reverse
inequality for $L\ge 32$. Thus an empty interval is impossible.

## Reproduce the final statements

Start with this repository and the RH library in sibling directories. Use
Python 3.9 or newer, Git, Elan and the Lean version in `lean-toolchain`.
The RH checkout and its dependencies require substantial space and memory.

```sh
git clone --single-branch --branch research/prime-gaps-seven-eighths https://github.com/z2164565329-byte/TauCeti.git
git clone https://github.com/leanprover-community/riemann-hypothesis.git
cd riemann-hypothesis
git checkout cd181234705059a5719c24808d66945e79a23cab
lake exe cache get
python3 ../TauCeti/verify-with-rh.py
```

The [script](verify-with-rh.py) checks the source revision and the two library
pins, builds `Main` and the imported libraries, and compiles the 28 interval
modules and [the application](SevenEighths.lean) into a temporary directory.
The RH project pins Tau Ceti at `234714a1`. To use this earlier revision the
script supplies an elementary conjugation argument and two counting lemmas
from the later Tau Ceti revision. Neither change introduces a hypothesis.
It does not modify the RH source tree.

The [audit reader](SevenEighthsAudit.lean) reads the full proof terms from
the compiled modules in batches. The script checks the dependency closure
of each final statement for missing references, unsafe or partial definitions
and unexpected axioms. It also checks that every closure reaches the imported
proof of RH. The expected axioms are `propext`, `Classical.choice` and
`Quot.sound`. Set `SEVEN_INTERPRET=1` to interpret the reader instead of
compiling it. On a machine with enough RAM, set `SEVEN_PRINT_AXIOMS=1`
for Lean's monolithic `#print axioms` as an additional check.

## Check just the parameterized version

Use the Lean version and Mathlib revision pinned by this checkout.
From the repository root, with dependencies available, run

```sh
lake build TauCeti.NumberTheory.LSeries.RiemannZeta.PrimeIntervals
lake env lean CheckSevenEighths.lean
```

The check file restates the forward, consecutive and backward conclusions
using Mathlib's definitions. The five axiom reports should list only
`propext`, `Classical.choice` and `Quot.sound`. RH is an explicit argument
in these statements.

## Provenance

Research branch of [z2164565329-byte](https://github.com/z2164565329-byte),
developed with OpenAI Codex. Based on
[Tau Ceti at 4deea3d41f](https://github.com/TauCetiProject/TauCeti/tree/4deea3d41f597524d7b6cdd6b61674423567a762).
The proof builds on Mathlib, the Tau Ceti zeta explicit formula and sieve estimates.
The approach and coefficients here are independent of the finite gap table.

This branch integrates component work from
[#72915](https://github.com/TauCetiProject/TauCeti/pull/72915),
[#73666](https://github.com/TauCetiProject/TauCeti/pull/73666),
[#73721](https://github.com/TauCetiProject/TauCeti/pull/73721) and
[#73765](https://github.com/TauCetiProject/TauCeti/pull/73765).
The integrated theorem is published here for verification, separately from the
upstream review of each component.
