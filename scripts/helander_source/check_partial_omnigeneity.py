"""Numerical checks of Section 3 of Helander et al., arXiv:2405.07085v2 (untrusted; mpmath).

Model: the alpha-derivative of F (the sum of |dB/dl|^{-1} over bounce points) is a given
'defect' D on the deep region [Bmin, B1] (Bmin taken independent of alpha for simplicity).
(3.7) prescribes it on (B1, y]. We check:
  (a) the arctan integral used to derive (3.7);
  (b) (3.7) solves the derivative equation (3.4) for y > B1;
  (c) the J-defect  d/dalpha int_{Bmin}^y F sqrt(y-B) dB  is constant = int D sqrt(B1-x) dx;
  (d) the B2 construction: constant dF/dalpha on [B1,B2] cancels the J-defect at y = B2, and
      continuing with the (3.7)-type solution from B2 keeps it zero for y > B2.
"""
import mpmath as mp
mp.mp.dps = 30
Bmin, B1, B2 = mp.mpf(1), mp.mpf('1.3'), mp.mpf('1.5')
D = lambda x: (x - Bmin) * (mp.mpf('1.7') - x)        # arbitrary smooth deep defect

# (a) arctan identity
def lhs_a(y, B): return mp.quad(lambda x: 1/mp.sqrt((y-x)*(x-B)), [B1, y])
for y, B in [(1.6, 1.1), (2.0, 1.25)]:
    y, B = mp.mpf(y), mp.mpf(B)
    printed = mp.pi - 2*mp.atan(mp.sqrt((B1-B)/(y-B)))      # as printed in the source
    corrected = mp.pi - 2*mp.atan(mp.sqrt((B1-B)/(y-B1)))   # with y - B1 in the denominator
    print("(a) printed residual", mp.nstr(lhs_a(y, B) - printed, 5),
          " corrected residual", mp.nstr(lhs_a(y, B) - corrected, 5))

def g(y, lo=Bmin, hi=B1, d=D, cuts=()):  # (3.7): dF/dalpha at y > hi from the defect d on [lo, hi]
    return -1/(mp.pi*mp.sqrt(y-hi)) * mp.quad(lambda B: d(B)*mp.sqrt(hi-B)/(y-B), [lo, *cuts, hi])

def dF(B):
    return D(B) if B <= B1 else g(B)

for y in [1.4, 1.8, 2.5]:
    y = mp.mpf(y)
    deriv = mp.quad(lambda B: dF(B)/mp.sqrt(y-B), [Bmin, B1, y])          # (3.4)
    Jdef = mp.quad(lambda B: dF(B)*mp.sqrt(y-B), [Bmin, B1, y])          # (3.3)
    const = mp.quad(lambda x: D(x)*mp.sqrt(B1-x), [Bmin, B1])
    print(f"(b) y={y}: (3.4) residual {mp.nstr(deriv, 5)};  (c) J-defect {mp.nstr(Jdef, 8)} vs {mp.nstr(const, 8)}")

# (d) B2 construction: on [B1,B2] use constant c chosen as in the source; beyond B2 use (3.7) from B2
K = mp.quad(lambda x: D(x)*mp.sqrt(B2-x), [Bmin, B1])
c = -mp.mpf(3)/2 * (B2-B1)**(-mp.mpf(3)/2) * K
D2 = lambda x: D(x) if x <= B1 else c                                   # defect on [Bmin, B2]
def dF2(B): return D2(B) if B <= B2 else g(B, Bmin, B2, D2, (B1,))
for y in [B2, mp.mpf('1.7'), mp.mpf('2.4')]:
    Jdef = mp.quad(lambda B: dF2(B)*mp.sqrt(y-B), [Bmin, B1, B2, y] if y > B2 else [Bmin, B1, B2])
    print(f"(d) y={y}: J-defect {mp.nstr(Jdef, 5)}")
