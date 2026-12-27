"""Independent exact arithmetic check of the two Maynard witnesses.

Reads the integer rows from Witness.lean. No external packages, floating-point
comparisons, or precomputed moments. The Lean proof does not use this script.
"""
from decimal import Decimal, getcontext
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial as f
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
FILE = ROOT / "TauCeti/NumberTheory/Maynard/Witness.lean"


@lru_cache(None)
def coeff(k, n):
    if n == 0:
        return 1
    if k == 0:
        return 0
    return sum(f(2*t) // f(t) * coeff(k - 1, n - t) for t in range(n + 1))


def inner(k, u, v):
    a, b = u[0] + v[0], u[1] + v[1]
    return Q(f(a) * f(b) * coeff(k, b), f(k + a + 2*b))


def squares(k, polynomial):
    return sum(x*y*inner(k, u, v) for u, x in polynomial.items()
               for v, y in polynomial.items())


def fiber(polynomial):
    out = {}
    for (b, c), value in polynomial.items():
        for i in range(c + 1):
            m = 2*(c-i)
            p = b+m+1, i
            factor = Q(comb(c, i) * f(b) * f(m), f(p[0]))
            out[p] = out.get(p, 0) + value * factor
    return out


def witness():
    text = FILE.read_text(encoding="utf-8").split("let row : List ℚ :=")[1].split("row.getD")[0]
    out = {}
    for c, row in re.findall(r"\| (\d+) =>\s*\[([\d\s,\-]+)\]", text):
        for b, value in enumerate(map(int, row.split(","))):
            out[b, int(c)] = value * f(b + 2*int(c) + 1)
    assert set(out) == {(b, c) for c in range(6) for b in range(12-2*c)}
    return out


def main():
    small = {(1, 1): 1, (2, 0): Q(7, 10), (0, 1): Q(1, 14), (1, 0): Q(-3, 14)}
    getcontext().prec = 28
    for k, p in [(5, small), (105, witness())]:
        i, j = squares(k, p), k*squares(k-1, fiber(p))
        assert i > 0
        r = j/i
        if k == 5:
            assert (i, j, r) == (Q(29509, 1222452000), Q(40493, 838252800), Q(1417255, 708216))
        else:
            assert r > Q(400206974, 100000000)
        print(f"k = {k}, nonzero terms = {len(p)}, J/I = {r}")
        print("decimal approximation", Decimal(r.numerator) / Decimal(r.denominator))


if __name__ == "__main__":
    main()
