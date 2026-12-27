"""List minimal admissible patterns with ordinary sets, independently of Lean.

Run with Python 3.10+ and no dependencies. Use --json for every normalized
pattern, including both orientations. The formal proofs do not use this script.
"""

import argparse
import json
from math import isqrt


def primes_up_to(n):
    return [p for p in range(2, n + 1)
            if all(p % q for q in range(2, isqrt(p) + 1))]


def mirror(t, d):
    return tuple(d - x for x in reversed(t))


def patterns(k, d, expected):
    # Normalize min(H) to zero. A missed residue is then nonzero.
    candidates = {tuple(range(d + 1))}
    primes = primes_up_to(k)
    for p in primes:
        if p > 23:
            break
        nxt = set()
        for row in candidates:
            for a in range(1, p):
                sub = tuple(x for x in row if x % p != a)
                if len(sub) >= k:
                    nxt.add(sub)
        candidates = nxt

    # Each candidate is only a superset until this exact-size check.
    if not all(len(row) == k for row in candidates):
        raise ValueError("a surviving superset needs further subdivision")
    good = {t for t in candidates
            if all(len({x % p for x in t}) < p for p in primes)}
    if len(good) != expected or not all(t[0] == 0 and t[-1] == d for t in good):
        raise ValueError(f"unexpected count or endpoints for {k}")
    if not all(mirror(t, d) in good and mirror(t, d) != t for t in good):
        raise ValueError("unexpected reflection orbit")
    return sorted(good)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args()
    results = {}
    for k, d, n in [(3, 6, 2), (50, 246, 22), (51, 252, 22), (54, 270, 26)]:
        rows = patterns(k, d, n)
        results[k] = rows
        if not args.json:
            print(f"H({k}) = {d}, {len(rows)} orientations, {len(rows)//2} mirror pairs")
    if args.json:
        print(json.dumps(results))


if __name__ == "__main__":
    main()
