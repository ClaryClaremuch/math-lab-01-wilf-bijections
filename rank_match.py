"""Reference implementation for the two insertion-order rank matches.

Uses ordinary one-based values and Python's standard library only.
The Lean definitions use zero-based values and the same order of gaps.
Building the tables enumerates all n! permutations. This code is intended
for small examples and independent finite checks, not large instances.
"""
from __future__ import annotations

import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial

Perm = tuple[int, ...]


def insertion_order(n: int):
    """Generate the list Wilf.perms n, traversing gaps left to right."""
    if n < 0:
        raise ValueError("length must be nonnegative")
    if not n:
        yield ()
        return
    for parent in insertion_order(n - 1):
        for i in range(n):
            yield parent[:i] + (n,) + parent[i:]


@lru_cache(None)
def positions(n: int, k: int):
    return tuple(combinations(range(n), k))


def in_a(p: Perm) -> bool:
    n = len(p)
    for i, j, k, l in positions(n, 4):
        if p[j] < p[i] < p[l] < p[k]:
            return False
    for a, b, c, d, e, f in positions(n, 6):
        if p[d] < p[a] < p[e] < p[b] < p[f] < p[c]:
            return False
    return True


def in_b(p: Perm) -> bool:
    for i, j, k, l in positions(len(p), 4):
        if p[k] < p[i] < p[l] < p[j]:
            return False
    return True


def clean(p: Perm) -> bool:
    for i, j, k, l in positions(len(p), 4):
        if p[j] < p[l] < p[i] < p[k]:
            return False
    return True


def positive_slots(p: Perm, side: str) -> int:
    """Test each physical insertion in the original unrestricted class."""
    ok = {"A": in_a, "B": in_b}[side]
    x = len(p) + 1
    return sum(ok(p[:i] + (x,) + p[i:]) for i in range(1, x))


def components(p: Perm) -> int:
    return sum(min(p[:i]) > max(p[i:], default=0) for i in range(1, len(p) + 1))


def trail(p: Perm) -> str:
    leftmost = len(p)
    previous = -1
    letters = []
    for value in range(1, len(p) + 1):
        index = p.index(value)
        if index < leftmost:
            letters.append("F" if value == 1 else "R")
            leftmost = index
        else:
            letters.append("D" if index < previous else "U")
        previous = index
    return "".join(letters)


def inverse_sets(p: Perm):
    """One-based positions, derived directly from the inverse permutation."""
    q = tuple(p.index(i) + 1 for i in range(1, len(p) + 1))
    desc = tuple(i for i in range(1, len(p)) if q[i - 1] > q[i])
    records = tuple(i + 1 for i, x in enumerate(q) if all(y > x for y in q[:i]))
    return desc, records


def verify_trace(p: Perm, letters: str) -> None:
    desc = tuple(i for i, a in enumerate(letters) if a in "RD")
    records = tuple(i + 1 for i, a in enumerate(letters) if a in "FR")
    if (desc, records) != inverse_sets(p):
        raise AssertionError(("trace", p))


def partition(n: int, side: str):
    ok = {"A": in_a, "B": in_b}[side]
    full, extension = defaultdict(list), defaultdict(list)
    for p in insertion_order(n):
        if not ok(p):
            continue
        t = trail(p)
        verify_trace(p, t)
        full[t, positive_slots(p, side)].append(p)
        extension[t, components(p) if clean(p) else None].append(p)
    return full, extension


def pair_groups(a, b):
    if a.keys() != b.keys():
        raise AssertionError("unequal sets of keys")
    forward, backward = {}, {}
    for key, source in a.items():
        target = b[key]
        if len(source) != len(target):
            raise AssertionError(("unequal fibre sizes", key, len(source), len(target)))
        for x, y in zip(source, target):
            if x in forward or y in backward:
                raise AssertionError(("duplicate permutation", x, y))
            forward[x] = y
            backward[y] = x
    return forward, backward


def tables(n: int):
    """Return ((f, inverse_f), (F, inverse_F)) as four dictionaries."""
    a, a0 = partition(n, "A")
    b, b0 = partition(n, "B")
    return pair_groups(a, b), pair_groups(a0, b0)


def check(n: int):
    a, a0 = partition(n, "A")
    b, b0 = partition(n, "B")
    f, fi = pair_groups(a, b)
    big, inv = pair_groups(a0, b0)
    if f.keys() != big.keys() or fi.keys() != inv.keys():
        raise AssertionError("different domains")
    all_count = good_a = good_b = restricted = 0
    for p in permutations(range(1, n + 1)):
        all_count += 1
        if in_a(p):
            good_a += 1
            q, y = f[p], big[p]
            if fi[q] != p or inv[y] != p:
                raise AssertionError(("left inverse", p))
            if not (inverse_sets(p) == inverse_sets(q) == inverse_sets(y)):
                raise AssertionError(("inverse positions", p))
            if clean(p) != clean(y):
                raise AssertionError(("avoidance", p))
            if clean(p):
                restricted += 1
                if components(p) != components(y):
                    raise AssertionError(("components", p))
        if in_b(p):
            good_b += 1
            if f[fi[p]] != p or big[inv[p]] != p:
                raise AssertionError(("right inverse", p))
    if all_count != factorial(n) or not (good_a == good_b == len(f) == len(fi)):
        raise AssertionError("incomplete enumeration")
    return n, all_count, good_a, restricted, len(a), len(a0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--check", type=int, metavar="N", help="check every length from 0 to N")
    action.add_argument("--image", nargs="*", type=int, metavar="VALUE",
                        help="print the images of a permutation written as space-separated values")
    parser.add_argument("--inverse", action="store_true", help="use the inverse maps for --image")
    args = parser.parse_args()
    if args.check is not None:
        if args.check < 0 or args.inverse:
            parser.error("--check takes a nonnegative length and no --inverse")
        print("n all_permutations each_class each_restriction full_keys extension_keys", flush=True)
        for n in range(args.check + 1):
            print(*check(n), flush=True)
        return
    p = tuple(args.image)
    if sorted(p) != list(range(1, len(p) + 1)):
        parser.error("values must be a permutation of 1 through n")
    if not (in_b if args.inverse else in_a)(p):
        parser.error("input is outside the domain")
    first, second = tables(len(p))
    print("input", p, "trace", trail(p))
    print("full", first[args.inverse][p])
    print("extension", second[args.inverse][p])


if __name__ == "__main__":
    main()
