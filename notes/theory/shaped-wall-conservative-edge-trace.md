# Fixed-energy wall spectra track the full nominal pressure curve

| Field | Value |
|---|---|
| ID | N-417 |
| Kind | Positive fixed-support construction in physical material momentum space |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-285 operating readouts, N-392/N-396 filled angular belts, N-404 nominal pressure history, N-413 homogeneous-buffer rigidity, N-414 priced startup, N-416 variable thermal refill |
| Requires | A smooth material unit normal, specular momentum reflection, the physical electron occupation ceiling, and a neutral deuterium/electron trace with \(3.00\times10^{22}\) particles of each species per m³ |
| Produces | Smooth, finite spectra at every material point with exactly constant species number and kinetic energy, zero current, pointwise pressure tracking, temperatures below 100 eV and gross incident power below 470 W/m² |
| Status | Angular quadrature, smoothing and the realization as momentum densities are manuscript constructions. The rational replay below checks their SI calibration. Lean verifies convex retuning, constant moments, operating margins and stock cost. |
| Last updated | 11 December 2026 |

**The high-pressure material readouts can be met while keeping the kinetic energy of each species exactly constant.** For the entire nominal 1.5 s burn, choose only D and electrons, with fixed counts \(n_D=n_e=n=3.00\times10^{22}\) m⁻³. At each wall point a single scalar mixing weight gives their total raw pressure \(h(t)\), the actual N-404 core pressure. Each species' temperature rises from 50 eV to below 99.5 eV. Total gross one-way incidence stays below **470 W/m²**. The construction redistributes momenta; changing raw pressure at constant kinetic energy is possible because a relativistic particle's pressure-to-kinetic-energy ratio varies with its Lorentz factor. N-392's earlier positive snapshots fixed counts while varying their energy. [Original angular spectra](shaped-wall-gyrophase-density.md) · [Actual core pressure history](shaped-wall-full-buffer-tracking.md)

## Three smooth belts and one energetic shell

Write \(r=|p|\), \(\mu=(p/r)\cdot n_W\) in the material frame and \(g=2/h_{\rm P}^3\). The electron cold belt fills at \(0.98 g\) the ball \(r<r_0\) and the region \(|\mu|<(r_0/r)^3\) through \(r_0e^L\). Use the three values \(L=3,8.5,9.1\), choosing \(r_0\) separately for count \(n\). The sphere averages of one and of the positive normal cosine on an angular belt \(|\mu|<a\) are \(a\) and \(a^2/4\), respectively. For \(K_0=r_0^2/(2m_e)\) the integrals give

\[
 n=\tfrac{4\pi}{3}(0.98g)r_0^3(1+3L),\qquad
 \overline{K_{\rm nr}}=K_0\frac{1/5+(e^{2L}-1)/2}{1/3+L},\qquad
 Q_{\rm nr}=Q_{\rm ball}(n)\frac{1+6L}{0.98(1+3L)^2}.
\]

On each fixed support the true kinetic energy is \(2K_{\rm nr}/(\gamma+1)\), the raw pressure per particle is \(2K_{\rm nr}/(3\gamma)\), and the true one-way power is at most its nonrelativistic value. N-392's filled-ball calculation gives \(Q_{\rm ball}(n)<5064(3/4.4)^2\) W/m². The following strict bounds leave room for smoothing.

| Electron filling | Raw pressure or mean kinetic energy per particle | Gross incidence before smoothing |
|---|---:|---:|
| \(L=3\) | raw pressure below 0.0032 eV | below 457 W/m² |
| \(L=8.5\) | kinetic energy below 55 eV | below 178 W/m² |
| \(L=9.1\) | kinetic energy above 162 eV | below 168 W/m² |

All three have \(K_{\rm nr}<3090\) eV on their support and hence \(\gamma<1.0061\). For D apply the momentum dilation \(p\mapsto\sqrt{m_D/m_e}\,p\) to each electron distribution, dividing its density by the volume factor. This preserves its count and distribution of \(K_{\rm nr}\), while reducing the nonrelativistic incidence by \(\sqrt{m_e/m_D}<1/60\). The D value of \(\gamma\) at the rescaled momentum is no larger than the electron value, so the lower bound on the warm mean kinetic energy holds for D as well. We use the nonrelativistic upper bound on cold pressure and on the lower warm stock for both species. The ion filling may obey the same cap without imposing an electron Pauli law on nuclei. [Belt quadratures at fixed count](shaped-wall-wall-count-capacity.md)

For each belt use a sufficiently close positive, even smoothing at fixed count, for example convolution with a nonnegative rotationally invariant compact unit-mass momentum mollifier before applying the D dilation. The peak stays below \(g\); the margins permit keeping all three \(\gamma<1.0061\). Choose them so the cold raw pressure is below 0.004 eV, the warm energies straddle 56 and 161 eV, the electron powers stay below 458, 180 and 180 W/m², and the corresponding D powers below 8, 3.1 and 3.1 W/m². The original pointwise estimates are uniform in the material orientation. Rotating an axially symmetric smooth momentum prototype with the local normal defines a smooth wall function, independent of any choice of tangential frame.

Choose one more smooth nonnegative full-count shell for each species. Its radial bump has support in \(M_s<r<2M_s\), disjoint from all three belts, and a positive attained maximum at an interior radius \(r_s\). Multiply by a fixed angular function \(A(\mu^2/\delta^2)\), where \(\delta=10^{-14}\), \(0\le A\le1\), \(A=1\) on \(|\mu|\le\delta/2\) and \(A=0\) for \(|\mu|\ge\delta\). The angular maximum therefore occurs also at ordinary nongrazing directions arbitrarily close to grazing. Normalize to count \(n\). With fixed positive aperture the available momentum volume grows as \(M_s^3\). A sufficiently large finite \(M_s\) supplies \(\gamma\ge1000\), a full-count peak below the occupation cap and mean raw pressure exceeding 50 eV per particle. The shell is already smooth, with the stated angular plateau. All four laws are even under reversal and under specular reflection.

## Retune pressure and energy separately

Work per particle, expressing both raw pressure divided by number and kinetic energy in eV. For each species mix its cold \(L=3\) fill with its own ultra-relativistic shell to obtain a launch distribution \(F_s^0\) with raw pressure 50 eV. The two full-count components straddle the target, so the weight is strictly between zero and one. Every momentum support remains finite. Let \(u_s\) be the kinetic energy of this *actual* mixture. Since an individual with Lorentz factor \(\gamma\) carries kinetic energy equal to \(3\gamma/(1+\gamma)\) times its raw scalar pressure, and the entire mixed cold contribution is below 0.004 eV,

\[
 149.8 < \frac{3000}{1001}(50-0.004)\le u_s<150\quad\text{eV}.
\]

For the upper bound all particles have finite Lorentz factor and the pressure is positive. The two species may have different \(u_s\). Neither energy is retuned in time.

First interpolate between the full-count \(L=8.5\) and \(L=9.1\) spectra of species \(s\) to have exactly that \(u_s\). Their mean kinetic energies respectively lie below 56 and above 161 eV, so the interpolation is positive. Call this warm-only spectrum \(W_s\). Every momentum in it has \(\gamma<1.0061\); therefore

\[
 99.5 < \frac{149.8(2.0061)}{3(1.0061)}
 < \frac{p(W_s)}{n e_{\rm V}}\le \frac23u_s<100 .
\]

Here \(e_{\rm V}=1.602176634\times10^{-19}\) J/eV and \(p(W_s)\) is in Pa. Now choose the unique fixed \(0<\alpha_s<1\) for which \(F_s^+=(1-\alpha_s)F_s^0+\alpha_sW_s\) carries exactly 99.5 eV of raw pressure per particle. This interpolation preserves \(u_s\). On the ultra-relativistic shell \(F_s^+=(1-\alpha_s)F_s^0\), a strict reduction of its peak at each material point.

The common launch pressure is \(p_*=2ne_{\rm V}(50)=480652.9902\) Pa and the common upper endpoint is \(p_+=2ne_{\rm V}(99.5)=956499.450498\) Pa. The actual N-404 history obeys \(p_*\le h(t)<955137\) Pa. With a **single** weight for both species set

\[
 w(t)=\frac{h(t)-p_*}{p_+-p_*},\qquad
 F_s(t,y,p)=(1-w(t))F_s^0(y,p)+w(t)F_s^+(y,p).
\]

The spectra depend affinely, hence smoothly, on the pressure parameter and have the time regularity of \(h\). Counts, both kinetic-energy moments, neutrality, zero current, specularity and occupation follow by linearity and positivity. The total raw pressure equals \(h(t)\) exactly and each thermometer equals \(h(t)/(2n e_{\rm V})\). At \(r_s\) and \(|\mu|\le\delta/2\) the ultra-shell peak is precisely its launch value times \(1-\alpha_s w(t)\), decreasing as the core pressure increases.

In the material frame the mixed ultra shell contributes at most \((3/2)c\delta\,p_{s,\rm ultra}\) in W/m²: \(K\le p\cdot v\), \(|v\cdot n_W|\le c\delta\), and one half of an even pressure-weighted population is on the incoming side. At launch \(p_{s,\rm ultra}\le p_*/2\); its weight only decreases later. The remaining per-species powers are bounded by their largest belt values. Consequently at **every point and time** the total is below \(458+8+(3/2)c\delta p_*<470\) W/m², including the chosen smoothing. No area or time averaging is needed.

## Energy account and kinetic scope

The constant combined material energy density lies between **1,440,000 and 1,441,958.9706 J/m³**. This trace requires zero change in its own kinetic-energy moment to follow \(h(t)\). A macroscopic region carrying these moments would have to charge its *entire initial stock* to startup. The N-414 upper price of \(3p_*\) already covers it. [Whole-vessel startup](shaped-wall-exterior-burn-budget.md)

Prescribing this smooth moment trajectory supplies no collision gain, magnetic orbit access or transport delivering its time-dependent material populations. In a gas-side extension the N-413 isotropy result applies to exact Cartesian homogeneity on the actual prescribed harmonic guide. For the exact compact spectra, a positive-temperature BGK gain on any positive-dose segment reaching an open unoccupied momentum window gives a strictly positive incoming density there, already contradicting that exact window on any positive-measure set of such arrivals. This tests the exact density; a small positive tail need not violate its measured moments.

N-416 tests the physical readouts even for variable matched targets and without any empty angular window. If a neighborhood of the measured patch contains the specified D/e gas throughout its backward paths, with zero matched momentum and gas pressure tracking \(h(t)\), the present count lies within N-416's density interval. At rate at least one per second through 21 cm, the positive thermal electron gain costs over 932 J/m² in the gate, exceeding the 900 J/m² allowance. In the alternate pressure-driven test through 1.9 m, satisfying the allowance requires over 6,614 Pa of cumulative local inward pressure-moment supply under N-416's pathwise bound. The constant kinetic-energy moments of this wall distribution do not control that supply, the gas-side depth or its collision rate. [Homogeneity rigidity](shaped-wall-homogeneous-buffer-rigidity.md) · [Variable-target refill and actual wall paths](shaped-wall-variable-target-refill.md) · [Physical first-arrival test](shaped-wall-buffer-energy-defect.md)

Testing the full prescribed history gives a definite verdict. The empty energy interval forces an adjacent gas collar to have zero relaxation, and a positive-measure family of particles in the high shell returns through that collar with a density exceeding its falling prescribed maximum. This rules out the exact spectra under the stated specular, purely magnetic kinetic evolution even when the collision rate can vary in space and time. [Returning-particle obstruction](shaped-wall-returning-trace-gap.md)

## Reproducible bounds for the three belt radii

The filled-sphere Fermi energy \(E_F\), used solely as a momentum-volume unit, satisfies \(E_F^3=9n^2h_{\rm P}^6/(512\pi^2m_e^3 e_{\rm V}^3)\) in eV³. Thus \(K_0^3=E_F^3/[0.98(1+3L)]^2\). The following rational computation encloses \(K_0\) and \(e^{2L}\). After the last Taylor term, each subsequent ratio is at most \(x/92\) for \(x=2L\).

```python
from fractions import Fraction as F

n, h, e = F("3e22"), F("6.62607015e-34"), F("1.602176634e-19")
mlo, mhi = F("9.10938e-31"), F("9.10939e-31")
def fermi_cube(pi, mass):
    return 9*n**2*h**6 / (512*pi**2*mass**3*e**3)
lo = fermi_cube(F("3.14160"), mhi)
hi = fermi_cube(F("3.14159"), mlo)
for L, a, b, exp_lo, exp_hi in [
    ("3",   ".0000768",  ".000077",   403,      404),
    ("8.5", ".0000401",  ".0000402",  24150000, 24160000),
    ("9.1", ".00003838", ".00003847", 80190000, 80200000),
]:
    L, a, b = F(L), F(a), F(b)
    factor = (F(".98")*(1+3*L))**2
    assert a**3 < lo/factor and hi/factor < b**3
    x = 2*L
    term = total = F(1)
    for j in range(1, 91):
        term *= x/j
        total += term
    assert exp_lo < total
    assert total + term*x/91/(1-x/92) < exp_hi
```

The belt energy and power inequalities, the two exact intermediate retunings and the final common weight are checked in the accompanying module. [Lean declarations](../../PlasmaLean/Design/ConservativeEdgeTrace.lean)
