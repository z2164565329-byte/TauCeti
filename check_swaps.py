"""Classify the 924 swaps using an exact Schur complement, independently of Lean.

Run python3 check_swaps.py in the repository root. No third-party dependencies.
The only imported code evaluates integrals from factorials and performs
fraction-free elimination. No Lean tables, matrices or certificates are read.
"""
from fractions import Fraction as Q
from math import factorial
from itertools import product

from check_enclosures import gram, negative_pivots


def inverse(matrix):
    """Gauss-Jordan with exact fractions. Positive pivots certify definiteness."""
    n = len(matrix)
    a = [list(row) + [Q(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for k in range(n):
        pivot = a[k][k]
        assert pivot > 0
        a[k] = [x / pivot for x in a[k]]
        for j in range(n):
            if j != k:
                c = a[j][k]
                a[j] = [x - c*y for x, y in zip(a[j], a[k])]
    return [row[n:] for row in a]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def classify(I, J, original, extra, threshold):
    # M is a positive multiple of threshold*I - J.
    # M restricted to the old coordinates is positive definite.
    n = len(original)
    factor = factorial(133)
    m = [[factor * (threshold*x-y) for x, y in zip(row_i, row_j)]
         for row_i, row_j in zip(I, J)]
    inv = inverse([row[:n] for row in m[:n]])
    winners = set()
    for j, new in enumerate(extra, start=n):
        # A negative direction must have nonzero new coordinate, so scale it to 1.
        # The old coefficients now minimize the quadratic at -q with value gap.
        w = m[j][:n]
        q = [dot(row, w) for row in inv]
        gap = m[j][j] - dot(w, q)
        # Constraining the removed coordinate to vanish costs q[i]^2 / inv[i,i].
        # This is the squared distance to that hyperplane in the old Gram metric.
        for i, old in enumerate(original):
            minimum = gap + q[i]**2 / inv[i][i]
            if minimum < 0:
                winners.add((old, new))
                x = [-q[k] + q[i]*inv[k][i]/inv[i][i] for k in range(n)]
                assert x[i] == 0
                # Direct substitution also verifies the sign of each witness.
                assert minimum == (m[j][j] + 2*dot(w, x)
                                   + sum(a*dot(row[:n], x)
                                         for a, row in zip(x, m[:n])))
    return winners


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    terms = [(d-2*c, c) for d in range(15) for c in range(d//2+1)]
    old = [(b, c) for b, c in terms if b+2*c <= 11]
    extra = terms[len(old):]
    assert (len(old), len(extra)) == (42, 22)
    I, J = gram(104, terms)
    assert negative_pivots(I) == 0
    winners = classify(I, J, old, extra, Q(4))
    assert winners == classify(I, J, old, extra, Q(399999999, 100000000))
    other = set(product(old, extra)) - winners
    assert (len(winners), len(other)) == (46, 878)
    print("924 choices. Above 4:", len(winners), "At most 3.99999999:", len(other))
    for v in extra:
        deletions = [u for u in old if (u, v) in winners]
        if deletions:
            print("Insert", v, "and remove one of", len(deletions), "terms:", deletions)
    assert all(b+2*c == 14 for _, (b, c) in winners)
    # A two-change family crosses already at degree 12.
    support = (set(old) - {(0, 0), (3, 3)}) | {(6, 3), (4, 4)}
    indices = [i for i, t in enumerate(terms) if t in support]
    assert len(indices) == 42
    assert negative_pivots([[Q(80011, 20000)*I[i][j] - J[i][j]
                             for j in indices] for i in indices]) > 0
    print("The degree-12 two-change family can exceed 4.00055.")


if __name__ == "__main__":
    main()
