# Examples and explicit checks

All checks are in `scripts/proofs_source/rederive.py` (sympy and mpmath in `.venv-ws`; run with
`.venv-ws/bin/python -I scripts/proofs_source/rederive.py`). The formulas were retyped from the
PDF; no script from the source was run. Result on 15 December 2026: **71 checks, 0 failed.**

Examples checked against the project's definitions:

- **Rational field (claim 27).** The source's potential
  φ + [(F² − 4z²) cos 2φ − z(F(F − 4) − 4z²) sin 2φ]/(16R²), F = R² − 1, equals
  `RationalStellarator.field (1/4)`: the Lean field is ∇φ + (ε/4)∇H with H = `Hnum`/R⁴ and
  `Hnum = Aq·Xd − Bq·Yp`, `Aq = F² − 4z²`, `Bq = F(F − 4) − 4z²`, `Xd = R² cos 2φ`,
  `Yp = zR² sin 2φ`.
- **Solov'ev current (claim 26).** For the Lean `psiT`, Δ*Ψ = 3AR²/L², so J_φ = −3AR/(μ₀L²),
  and by Pappus I = 3AV/(2πμ₀L²). With `p₀ = 3A²/(16μ₀) = 147/(256μ₀)` at A = 7/4 (as in
  `SolovevAlpha`) and V′(0) ≈ 1599 m³ (as in `transport-mhd-coupling.md` §3.1): 10.63 MA at the
  reference size; for the general bound, the minimiser q = 24/55 and the coefficient > 3.698 MA
  give > 6.29 MA.
- **Fixed density (claim 19).** `SolovevBand.dens 1 = 0.9 · 0.2/0.7`; with T ≤ 1.5 keV the edge
  pressure is below 12 kPa, while p₀/12 > 38 kPa.
- **Cylinder multipliers (claim 47).** ∫₀¹(|f′|² + (M²/r² + κ²)f²) r dr = M + κ²/(2(M + 1)) for
  f = r^M, and ∫₁ʰ(M²/r² + κ²) r dr = M² log h + κ²(h² − 1)/2 for f = 1. These are exactly the
  reciprocals in `hp` and `hn` of `CylinderInterfaceGap.nonaxisymmetric_floor`.

## Script output

```text
PASS Q37a semicircle identity (point mass) h=1.0, B=0.25
PASS Q37a semicircle identity (point mass) h=3.0, B=1.5
PASS Q37a new kernel mass = 2 sqrt(delta), delta=0.3
PASS Q37a new kernel mass = 2 sqrt(delta), delta=0.01
PASS Q37a old kernel mass <= 2 sqrt(delta) at (1.0, 0.0, 0.3)
PASS Q37a old kernel mass <= 2 sqrt(delta) at (0.2, 0.0, 2.0)
PASS Q37a old kernel mass <= 2 sqrt(delta) at (5.0, 1.0, 0.01)
PASS Q37a balanced error order eps^(2a/(2a+1))
PASS Q37a Beta integral = pi
PASS Q37a layer cake J = AL/sqrt2
PASS Q38 energy identity d(K'+qV') = 0
PASS Q38 resonance kinematics
PASS Q38 resonance vdot = 0
PASS Q38 flux_excursion comparison ODE
PASS Q10 p0 = 3A^2/(16 mu0) at A=7/4
PASS Q10 zero-offset edge pressure p0/12 > 38 kPa  [38079.1]
PASS Q10 original density edge pressure < 12 kPa (T<=1.5)  [11638.7]
PASS Q10 V'(0) ~ 1599 m^3 (consistent with N-? 1599-1678)  [1599.32]
PASS Q10 current at L=10, A=7/4 exceeds 10.6 MA  [10.6321 MA]
PASS Q10 P = C(10)(0.5/0.43) > 350 kPa  [350864]
PASS Q10 |A| > 1.53 T  [1.53346]
PASS Q10 conservative current > 3.68 MA  [3.68968 MA]
PASS Q10 coefficient > 3.698 MA  [3.69804 MA]
PASS Q10 minimiser q = 24/55  [[24/55]]
PASS Q10 sharper current > 6.29 MA  [6.29428 MA]
PASS Q10 U'(T) = Phi'(T)/T
PASS Q10 decay rate 0.635*0.1*0.015/1.1 > 0.00085
PASS Q10 energy rate 0.635*0.015/(5*1.1) > 0.0017
PASS Q10 Delta* Psi = 3 A R^2/L^2 (Lean psiT)
PASS Q10 similarity: J'xB' and grad'p' both scale r^-3
PASS Q10 similarity: fusion power ~ n^2 V scales 1/r
PASS Q10 rescaled fuel density > 5e19
PASS Q10 hot volume > 104 m^3
PASS N213 covered mass > 4.6e-10  [4.638e-10]
PASS N213 fraction of trapped reference > 8e-9  [8.342e-09]
PASS N213 rotation 12.73 rad > 4 pi
PASS N213 21.6 mm = 0.0009 R0 at R0 = 24 m
PASS Q37b I_0 closed form, t=0.13
PASS Q37b recurrence n=1, t=0.13
PASS Q37b recurrence n=2, t=0.13
PASS Q37b recurrence n=3, t=0.13
PASS Q37b I_0 closed form, t=-0.2
PASS Q37b recurrence n=1, t=-0.2
PASS Q37b recurrence n=2, t=-0.2
PASS Q37b recurrence n=3, t=-0.2
PASS Q37b c_beta identity beta=0.3333333333333333333333333333333333333333
PASS Q37b c_beta identity beta=0.4
PASS Q37b c_beta identity beta=0.7142857142857142857142857142857142857143
PASS Q37b |b0'| <= pi(H-m)/T
PASS Q37b part IV constant 128
PASS QA2R mollifier has unit mass
PASS QA2R D <= 5/eta  [315/64]
PASS QA2R H <= 36/eta^2  [36]
PASS QA2R 1 + 12*300 = 3601
PASS QA2R freezing terms <= 6e-5 at r <= 1e-5
PASS QA2R mollified increase >= 0.0014 r/2
PASS QA2R 0.0014 - 0.00006 = 0.00134
PASS QA2R delta >= 5e-15 r^2  [5.545e-15]
PASS Q30b jump |X|^2 - |Y|^2 = 2p
PASS Q30b omega(c) = c/b
PASS Q30b omega'(c) > 0
PASS Q30b c/b at s=4/25 is a quadratic irrational  [0.426401]
PASS Q30b sheet current ~ 10 MA (a=1 m, Bi=5 T, s=4/25)  [10 MA]
PASS Q30b 100 kA cap needs sqrt(s) < 0.004  [0.004]
PASS Q30b beta s/4 <= 4e-6 when sqrt(s) <= 0.004
PASS Q30b (1-s/32)(s+s^2/8) - s = s^2(3/32 - s/256)
PASS Q30b core test r^M gives M + kappa^2/(2(M+1))  [(M*(M + 1) + kappa**2/2)/(M + 1)]
PASS Q30b shell test 1 gives M^2 log h + kappa^2 (h^2-1)/2
PASS Q30b wall budget at s=1/4
PASS Q30b wall budget at s=4/25
PASS Q30b wall budget at s=1/100

71 checks, 0 failed
```
