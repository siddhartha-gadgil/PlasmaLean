"""Exact mutation and crossover calibration on a reduced quarter-turn map."""

from fractions import Fraction
from itertools import product


def defect(coefficients):
    """Fourier coefficient l1 bound in eighths for f - (u shifted - u)."""
    cosine, sine, second_sine = coefficients
    return abs(8 + cosine - sine) + abs(cosine + sine) + abs(4 + 2 * second_sine) + 1


def main():
    grid = range(-4, 5)
    first = min(((a, b, 0) for a, b in product(grid, repeat=2)), key=defect)
    second = min(((0, 0, c) for c in grid), key=defect)
    child = (first[0], first[1], second[2])
    assert defect(child) == min(map(defect, product(grid, repeat=3))) == 1
    for name, candidate in (("seed", (0, 0, 0)), ("fundamental", first),
                            ("second harmonic", second), ("crossover", child)):
        print(name, [Fraction(x, 8) for x in candidate], "bound", Fraction(defect(candidate), 8))


if __name__ == "__main__":
    main()
