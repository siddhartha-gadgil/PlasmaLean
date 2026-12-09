"""Explore the filled Hopf-wall return coefficient using disk Galerkin solves.

Run with Python 3 and its standard library. This is floating-point screening,
not a certificate for elliptic error, interpolation error or positive rotation.
"""

import argparse
import math


A = math.sqrt(2.0)
PERIOD = 2.0 * math.pi
RADIAL_POINTS = 22
AREA_ANGLES = 128
BOUNDARY_ANGLES = 256
DIFFERENCE_STEP = 1e-5


def radial_rule(count):
    """Gauss-Legendre nodes and weights on [0, 1]."""
    result = []
    for index in range(1, count + 1):
        u = math.cos(math.pi * (index - 0.25) / (count + 0.5))
        for _ in range(8):
            previous, value = 1.0, u
            for order in range(2, count + 1):
                previous, value = value, (
                    (2 * order - 1) * u * value - (order - 1) * previous
                ) / order
            derivative = count * (u * value - previous) / (u * u - 1.0)
            u -= value / derivative
        result.append(((u + 1.0) / 2.0, 1.0 / ((1.0 - u * u) * derivative**2)))
    return result


def basis_at(x, z, degree, indices):
    x_powers, z_powers = [1.0], [1.0]
    for _ in range(degree):
        x_powers.append(x_powers[-1] * x)
        z_powers.append(z_powers[-1] * z)
    values = [x_powers[i] * z_powers[j] for i, j in indices]
    dx = [x_powers[i - 1] * z_powers[j] * i if i else 0.0 for i, j in indices]
    dz = [x_powers[i] * z_powers[j - 1] * j if j else 0.0 for i, j in indices]
    return values, dx, dz


def assemble(degree, indices):
    """Assemble the lower triangles of the stiffness and 1/R mass forms."""
    size = len(indices)
    stiffness = [[0.0] * size for _ in indices]
    mass = [[0.0] * size for _ in indices]
    for radius, radial_weight in radial_rule(RADIAL_POINTS):
        for k in range(AREA_ANGLES):
            angle = PERIOD * k / AREA_ANGLES
            x, z = radius * math.cos(angle), radius * math.sin(angle)
            r_major = A + x
            weight = radial_weight * radius * PERIOD / AREA_ANGLES
            values, dx, dz = basis_at(x, z, degree, indices)
            for i in range(size):
                k_row, m_row = stiffness[i], mass[i]
                px, pz, value = dx[i], dz[i], values[i]
                for j in range(i + 1):
                    k_row[j] += weight * r_major * (px * dx[j] + pz * dz[j])
                    m_row[j] += weight / r_major * value * values[j]
    return stiffness, mass


def cholesky(stiffness, mass, mode):
    size = len(stiffness)
    lower = [[0.0] * size for _ in range(size)]
    for i in range(size):
        row = lower[i]
        for j in range(i + 1):
            entry = stiffness[i][j] + mode**2 * mass[i][j]
            if mode == 0 and i == j == 0:
                entry = 1.0  # Fix the constant coefficient of the Neumann solution.
            for k in range(j):
                entry -= row[k] * lower[j][k]
            row[j] = math.sqrt(entry) if i == j else entry / lower[j][j]
    return lower


def solve(lower, right_side):
    size = len(lower)
    solution = list(right_side)
    for i in range(size):
        for j in range(i):
            solution[i] -= lower[i][j] * solution[j]
        solution[i] /= lower[i][i]
    for i in range(size - 1, -1, -1):
        for j in range(i + 1, size):
            solution[i] -= lower[j][i] * solution[j]
        solution[i] /= lower[i][i]
    return solution


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def screen(degree):
    indices = [(i, n - i) for n in range(degree + 1) for i in range(n + 1)]
    stiffness, mass = assemble(degree, indices)
    rhs_c, rhs_s = [0.0] * len(indices), [0.0] * len(indices)
    boundary = []
    for k in range(BOUNDARY_ANGLES):
        sigma = PERIOD * k / BOUNDARY_ANGLES
        x, z = math.cos(sigma), math.sin(sigma)
        r_major = A + x
        t = math.atan2(z / r_major, A - 1.0 / r_major)
        cosine, sine = math.cos(2.0 * t), math.sin(2.0 * t)
        values, dx, dz = basis_at(x, z, degree, indices)
        tangent = [-z * p + x * q for p, q in zip(dx, dz)]
        boundary.append((r_major, cosine, sine, tangent))
        for i, value in enumerate(values):
            rhs_c[i] += PERIOD / BOUNDARY_ANGLES * A * sine * value
            rhs_s[i] -= PERIOD / BOUNDARY_ANGLES * A * cosine * value
    mode_two = cholesky(stiffness, mass, 2)
    c, s = solve(mode_two, rhs_c), solve(mode_two, rhs_s)

    rhs_w = [0.0] * len(indices)
    for r_major, cosine, sine, tangent in boundary:
        flux = r_major**2 / (2.0 * A) * (
            cosine * dot(c, tangent) + sine * dot(s, tangent)
        )
        for i, value in enumerate(tangent):
            rhs_w[i] -= PERIOD / BOUNDARY_ANGLES * flux * value
    w = solve(cholesky(stiffness, mass, 0), rhs_w)

    def traces(t):
        r_major = 1.0 / (A - math.cos(t))
        x, z = r_major - A, r_major * math.sin(t)
        values, dx, dz = basis_at(x, z, degree, indices)
        dt = [r_major * (-z * p + x * q) for p, q in zip(dx, dz)]
        return dot(c, values), dot(s, values), dot(c, dt), dot(s, dt), dot(w, dt)

    samples = []
    for k in range(BOUNDARY_ANGLES):
        t = PERIOD * k / BOUNDARY_ANGLES
        c0, s0, cp, sp, wp = traces(t)
        minus, plus = traces(t - DIFFERENCE_STEP), traces(t + DIFFERENCE_STEP)
        cpp = (plus[2] - minus[2]) / (2.0 * DIFFERENCE_STEP)
        spp = (plus[3] - minus[3]) / (2.0 * DIFFERENCE_STEP)
        samples.append(
            1.0 + wp - cp * math.cos(2.0 * t) - sp * math.sin(2.0 * t)
            - (s0 * cp - c0 * sp) + (cp * spp - sp * cpp) / 4.0
        )
    return min(samples), max(samples), len(samples) / sum(1.0 / d for d in samples)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("degrees", nargs="*", type=int, default=[16, 18])
    args = parser.parse_args()
    print("degree    minimum    maximum    harmonic mean", flush=True)
    for requested_degree in args.degrees:
        if requested_degree < 1:
            parser.error("the polynomial degree must be positive")
        minimum, maximum, mean = screen(requested_degree)
        print(f"{requested_degree:6d}  {minimum:.5f}    {maximum:.5f}    {mean:.7f}", flush=True)
