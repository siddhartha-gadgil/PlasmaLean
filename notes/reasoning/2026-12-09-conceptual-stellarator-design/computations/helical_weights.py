"""Check exact interpolation weights for helical mirror-jet cancellation."""

from fractions import Fraction
from itertools import combinations
from math import prod


def weights(nodes):
    """Lagrange evaluation at zero on a set of positive mode frequencies."""
    return tuple(prod(Fraction(other, other - node) for other in nodes if other != node)
                 for node in nodes)


def optimum(order, largest_mode):
    candidates = []
    for nodes in combinations(range(1, largest_mode + 1), order + 1):
        values = weights(nodes)
        assert sum(values) == 1
        for degree in range(1, order + 1):
            assert sum(value * n**degree for n, value in zip(nodes, values)) == 0
        total = sum(abs(value) for value in values)
        candidates.append((total, nodes, values))
    return min(candidates)


if __name__ == "__main__":
    for order, largest in [(1, 2), (2, 3), (2, 5), (2, 9), (3, 4), (3, 9)]:
        cost, nodes, values = optimum(order, largest)
        print(f"order {order}, cutoff {largest}: nodes {nodes}, "
              f"weights {', '.join(map(str, values))}, unit-budget gain {1 / cost}")
        if order == 2 and largest % 2:
            expected = Fraction((largest - 1)**2, largest**2 + 6 * largest + 1)
            assert 1 / cost == expected
