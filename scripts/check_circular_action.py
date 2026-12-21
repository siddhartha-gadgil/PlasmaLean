"""Outward fixed-point check of the circular-axis sign bracket. No external packages.

Untrusted arithmetic witness for notes/theory/fast-rotation-action.md.
Run with Python 3. Integer endpoints are multiples of 10**-25.
"""
from math import factorial, isqrt

S = 10**25


class Box:
    def __init__(self, lo, hi):
        if lo > hi:
            raise ValueError("reversed endpoints")
        self.lo, self.hi = lo, hi

    def __add__(self, b):
        return Box(self.lo + b.lo, self.hi + b.hi)

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        p = [x*y for x in (self.lo, self.hi) for y in (b.lo, b.hi)]
        return Box(min(p)//S, -(-max(p)//S))

    def __truediv__(self, b):
        if b.lo <= 0:
            raise ValueError("denominator must be positive")
        return self * Box(S*S//b.hi, -(-S*S//b.lo))

    def sqrt(self):
        return Box(isqrt(self.lo*S), isqrt(self.hi*S)+1)

    def bounds(self):
        return (self.lo, self.hi)


def q(n, d=1):
    if d <= 0:
        raise ValueError("nonpositive denominator")
    return Box(n*S//d, -(-n*S//d))


def even_series(x, offset):
    # cos(x) or sinc(x). Taylor through degree 61 for cos, integrate
    # cos(tx) over t in [0,1] for sinc. Each remainder <= |x|^62/62!.
    m = max(abs(x.lo), abs(x.hi))
    err = q(m**62, S**62*factorial(62)).hi
    xx, result = x*x, q(1)
    for j in range(30, 0, -1):
        k = 2*j + offset
        result = q(1) - xx*result*q(1, k*(k-1))
    return result + Box(-err, err)


def cos(x):
    return even_series(x, 0)


def sinc(x):
    return even_series(x, 1)


def sin(x):
    return x*sinc(x)


def integral(theta, panels):
    # n=3, a=5/2, beta=2. Integrate d^(-1/2) G(d/y) M11.
    omega, r = q(11).sqrt()*q(1, 2), q(1)/q(11).sqrt()
    y = q(2)-cos(theta)
    total = q(0)
    for j in range(panels):
        u = Box(q(j, panels).lo, q(j+1, panels).hi)
        t = theta*u*u*q(1, 2)
        phi = theta-q(2)*t
        # d = cos(phi)-cos(theta) = u^2 times D, continuous at u=0.
        D = theta*sin(theta-t)*sinc(t)
        z = u*u*D/y
        G = (q(1)+z)/(q(1)-z).sqrt()
        m11 = cos(q(3)*phi)*cos(omega*phi)+r*sin(q(3)*phi)*sin(omega*phi)
        total = total + q(2)*theta*G*m11/D.sqrt()
    return total/q(panels)


if __name__ == "__main__":
    for angle, sign in [(3, 1), (5, -1)]:
        enclosure = integral(q(angle, 2), 2048)
        print(f"theta={angle}/2: {enclosure.bounds()} / {S}")
        if (q(sign)*enclosure).lo <= S//2:
            raise ArithmeticError("sign margin failed")
