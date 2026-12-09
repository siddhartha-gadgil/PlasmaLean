"""Small evolutionary search on harmonic polynomial magnetic bottles.

Coefficients are exact fractions. Each fitness is a lower Bernstein enclosure
on an entire physical face; candidates must also pass a volume-wide field floor.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb


def powers(b, c):
    # Keys are powers of u = radius squared and w = z squared in B_z.
    return {(0, 0): 1, (0, 1): 1, (1, 0): -Q(1, 2),
            (0, 2): b, (1, 1): -3*b, (2, 0): Q(3, 8)*b,
            (0, 3): c, (1, 2): -Q(15, 2)*c, (2, 1): Q(45, 8)*c,
            (3, 0): -Q(5, 16)*c}


def lower_bound(terms, endcap):
    # Use Bernstein basis on u in [0,1/4] and w in [0,1]; fix w=1 on a cap.
    def coefficient(i, j):
        total = Q(0)
        for (k, l), value in terms.items():
            if k > i or (not endcap and l > j):
                continue
            weight = Q(comb(i, k), 4**k * comb(3, k))
            if not endcap:
                weight *= Q(comb(j, l), comb(3, l))
            total += value * weight
        return total

    return min(coefficient(i, j) for i in range(4) for j in (range(1) if endcap else range(4)))


def score(candidate):
    b, c = (Q(x, 8) for x in candidate)
    terms = powers(b, c)
    if abs(b) + abs(c) > 1 or lower_bound(terms, False) <= Q(4, 5):
        return Q(-1)
    return lower_bound(terms, True)


def main():
    parents = {(0, 0), (8, 0), (0, -8), (0, 8)}
    seen = set()
    for generation in range(5):
        if generation:
            children = {(b, c) for b, _ in parents for _, c in parents}
            children |= {(b+db, c+dc) for b, c in parents
                         for db, dc in ((2,0),(-2,0),(0,2),(0,-2),(1,0),(-1,0),(0,1),(0,-1))}
            parents |= children
        seen |= parents
        ranked = sorted((p for p in parents if score(p) >= 0),
                        key=lambda p: (-score(p), sum(abs(i) for i in p), p))
        parents = set(ranked[:8])
        print(generation, ranked[0], score(ranked[0]))
    winner = ranked[0]
    grid = [(b,c) for b,c in product(range(-8,9), repeat=2) if abs(b)+abs(c) <= 8]
    assert score(winner) == max(map(score, grid))
    print("unique proposals", len(seen), "admissible-grid size", len(grid))
    b, c = (Q(x,8) for x in winner)
    print("b, c, global B_z floor, cap floor:", b,c,lower_bound(powers(b,c),False),score(winner))
    assert score(winner) > Q(89,40)


if __name__ == "__main__":
    main()
