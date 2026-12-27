"""An independent exact-arithmetic check of the three Maynard intervals.

Run with Python 3 from a checkout of proof/maynard-variational. The checker
rebuilds the matrices directly from factorials. In addition to verifying
the integer data used by Lean, it performs exact elimination at both
endpoints to count the eigenvalues in the interval. These extra diagnostics
are independent of the Lean proofs and are not part of the trusted base.
"""
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from math import factorial as fac, lcm
from pathlib import Path
import re

from check_maynard import fiber, inner

BASE = Path(__file__).resolve().parent / "TauCeti/NumberTheory/Maynard"


def coefficients(source, tag):
    lo, hi = [int(re.search(rf"def {tag}{which} : ℚ :=\s*(\d+) / 10 \^ 50", source)[1])
              for which in ("Lower", "Upper")]
    assert hi == lo + 1
    section = source.split("def " + tag + "Vector")[1].split("| _ =>")[0]
    witness = {(int(b), int(c)): int(x)
               for b, c, x in re.findall(r"\| \((\d+), (\d+)\) => (-?\d+)", section)}
    columns = [list(map(int, values.split(",")))
               for values in re.findall(rf"private def {tag}Col\d+ : List ℤ :=\s*\[([^]]+)\]", source)]
    section = source.split("def " + tag + "Column")[1].split("| _ =>")[0]
    mapping = {(int(b), int(c)): columns[int(i)] for b, c, i in
               re.findall(rf"\| \((\d+), (\d+)\) => {tag}Col(\d+)", section)}
    s, k, b = map(int, re.search(
        r"\(10 \^ (\d+) \* \((\d+) : ℕ\).factorial\) \(10 \^ (\d+)\) L", source).groups())
    return Q(lo, 10**50), Q(hi, 10**50), witness, mapping, 10**s * fac(k), 10**b


def gram(k, basis):
    slices = [fiber({u: 1}) for u in basis]
    i = [[inner(k, u, v) for v in basis] for u in basis]
    j = [[k * sum(x * y * inner(k-1, u, v) for u, x in a.items() for v, y in b.items())
          for b in slices] for a in slices]
    return i, j


def form(matrix, x):
    return sum(a*b*r for a, row in zip(x, matrix) for b, r in zip(x, row))


def negative_pivots(matrix):
    # Clear denominators by a common positive factor. Fraction-free symmetric
    # elimination gives leading principal minors, whose successive ratios
    # give the pivots in an LDL^t factorization. No rounding or pivoting.
    n = len(matrix)
    denominator = lcm(*(z.denominator for row in matrix for z in row))
    a = [[int(z * denominator) for z in row] for row in matrix]
    prev = 1
    negatives = 0
    for k in range(n):
        pivot = a[k][k]
        assert pivot != 0
        negatives += prev * pivot < 0
        for i in range(k+1, n):
            for j in range(i, n):
                num = pivot * a[i][j] - a[k][i]*a[k][j]
                a[i][j], remainder = divmod(num, prev)
                assert remainder == 0
        prev = pivot
    return negatives


def check(k, degree, filename):
    raw = (BASE / filename).read_text(encoding="utf-8")
    lo, hi, coeffs, columns, scale, bound = coefficients(raw, f"k{k}d{degree}")
    basis = [(b, c) for c in range(degree//2 + 1) for b in range(degree - 2*c + 1)]
    n = len(basis)
    assert set(basis) == set(columns) == set(coeffs)
    assert all(len(columns[u]) <= n for u in basis)
    i, j = gram(k, basis)
    x = [coeffs[u] for u in basis]
    assert form(i, x) > 0
    ratio = form(j, x)/form(i, x)
    assert lo < ratio < hi

    def pencil(q):
        return [[q*a-b for a, b in zip(ir, jr)] for ir, jr in zip(i, j)]

    matrix = pencil(hi)
    for m, u in enumerate(basis):
        for p, v in enumerate(basis):
            dot = sum(a*b for a, b in zip(columns[u], columns[v]))
            residual = scale*matrix[m][p] - dot - (n*bound if m == p else 0)
            assert abs(residual) <= bound
    signs = [negative_pivots(a) for a in (i, pencil(lo), matrix)]
    assert signs == [0, 1, 0]
    print(f"k={k}, D={degree}, {n} terms, {n*n} entries, negative pivots {signs}")
    print("lower", Decimal(lo.numerator)/lo.denominator)
    print("upper", Decimal(hi.numerator)/hi.denominator)
    print("witness", Decimal(ratio.numerator)/ratio.denominator)


def check_swap():
    raw = (BASE / "Swap.lean").read_text(encoding="utf-8")
    section = raw.split("def maynardSwapCoeffs")[1].split("| _ =>")[0]
    p = {(int(b), int(c)): int(x)
         for b, c, x in re.findall(r"\| \((\d+), (\d+)\) => (-?\d+)", section)}
    old = {(b, c) for c in range(6) for b in range(12 - 2*c)}
    assert old - p.keys() == {(0, 0)}
    assert p.keys() - old == {(6, 4)}
    assert len(p) == 42 and all(p.values())
    i, j = gram(104, list(p))
    x = list(p.values())
    norm = form(i, x)
    assert norm > 0
    r = form(j, x)/norm
    assert r > Q(400043348215211, 10**14)
    print("replacement", r)
    print("ratio", Decimal(r.numerator)/r.denominator)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    getcontext().prec = 64
    check(104, 11, "K104.lean")
    check(105, 11, "K105.lean")
    check(105, 10, "D10.lean")
    check_swap()
