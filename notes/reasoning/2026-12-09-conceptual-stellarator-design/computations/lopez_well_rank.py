"""Test two necessary near-bottom omnigenity conditions on the López family.

Evaluate partial derivatives after fixing all coordinates not being varied.
The speed comes directly from the published coordinate map in lopez_mirror.
"""
import sympy as sp

from lopez_mirror import squared_speed


def phase_derivative(expression, t):
    return sp.cancel((1 + t**2) * sp.diff(expression, t) / 2)


def main():
    t, r, beta = sp.symbols("t r beta", real=True)
    t0 = -sp.Rational(19, 20)
    r0 = sp.Rational(2, 5)
    beta0 = sp.Rational(13405922335989950, 318797187683347443)
    q = 900 * (r0**2 - sp.Rational(3, 20))**2 + 100 * (beta0 - sp.Rational(1, 50))**2
    assert q < 1
    p = squared_speed(t, r0, beta0)
    first = phase_derivative(p, t)
    second = phase_derivative(first, t)
    curvature = second.subs(t, t0)
    third = phase_derivative(second, t).subs(t, t0)
    assert first.subs(t, t0) == 0 and -2 < curvature < -1

    def derivatives_across_labels(parameter, value, speed):
        partial = sp.cancel(sp.diff(speed, parameter).subs(parameter, value))
        mixed = phase_derivative(partial, t)
        slope = partial.subs(t, t0)
        curvature_slope = (phase_derivative(mixed, t).subs(t, t0)
                           - third * mixed.subs(t, t0) / curvature)
        return slope, curvature_slope

    pr, hr = derivatives_across_labels(r, r0, squared_speed(t, r, beta0))
    pb, hb = derivatives_across_labels(beta, beta0, squared_speed(t, r0, beta))
    determinant = pr * hb - pb * hr
    assert determinant > 1
    print("Q < 1, first phase derivative zero, -2 < second phase derivative < -1.")
    print("d(P at maximum) wedge d(phase curvature at maximum) =", determinant)


if __name__ == "__main__":
    main()
