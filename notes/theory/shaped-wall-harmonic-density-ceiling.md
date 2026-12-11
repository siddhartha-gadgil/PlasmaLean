# A single canonical harmonic cannot carry the late pressure at the wall-power limit

| Field | Value |
| --- | --- |
| ID | N-406 |
| Kind | Sharp ring inequality, occupation-capacity estimate and late finite-pulse exclusion |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-285 operating readouts, N-290 spin occupation, N-392 gyrotropic phase volume, N-395 core pressure history and N-405 canonical harmonic kernels |
| Requires | A physical specular electron trace whose restriction to each pitch ring is a cap-respecting single canonical cosine, or a convex mixture of such populations. The pressure conclusion uses local or averaged charge neutrality, D/T/e thermometry and a common readout measure. |
| Produces | At total gross incidence at most 600 W/m² the three measured species carry less than 604500 Pa. An ash-free 637000 Pa wall requires more than 666 W/m². The bounds allow variable frequencies and phases on every ring. |
| Status | The angular, Bessel and physical phase-volume reductions are manuscript proofs. Lean checks the exact rational Taylor samples, continuum margins, occupation inequalities, combined capacity and operating exclusion. |
| Last updated | 11 December 2026 |

N-405 constructed single-harmonic stationary slabs through 535000 Pa. Can they reach the protected core's late pressure using the same wall thermometers? Under the material incidence cap of 600 W/m², an ash-free electron/D/T trace in this family has pressure **below 604500 Pa**. At 637000 Pa it would require **more than 666 W/m²** from electrons alone. With helium present, the three measured species still carry less than 604500 Pa, so a total of 637000 Pa requires **more than 32500 Pa of helium pressure** on the same readout. These conclusions use the complete spin occupation at the wall. They hold without the bulk Fourier cancellations used to produce a stationary slab. [Stationary canonical construction](shaped-wall-canonical-harmonic.md) · [Protected late pressure](shaped-wall-reactive-field-slew.md)

## The sharp incidence ratio on a pitch ring

Fix momentum radius \(r\), transverse radius \(t\), parallel sign and phase-space location at the material. Write \(p_x=t\cos\phi,\ p_y=t\sin\phi\) with \(x\) normal to the wall and \(y\) tangential and perpendicular to the magnetic field. Normalize occupation by the spin bound \(g=2/h^3\). A cosine of canonical momentum restricts to \(a+b\cos(L\sin\phi+\psi)\), with \(L\ge0\) and \(|b|\le\min(a,1-a)\). Permit \(a,b,L,\psi\) to vary freely from ring to ring. Write \(u\) for its azimuth-mean occupation, and \(q\) for its azimuth-mean occupation weighted by \(w=(\pi/2)|\cos\phi|\), which has mean one. Specularity makes this the ratio of actual one-way energy incidence to the incidence of a fully occupied ring. With \(J=J_0(L),\ S={\rm sinc}(L)\), and \(h=b\cos\psi\), the N-405 angular integrals give
\[
 u=a+hJ,\qquad q=a+hS .
\]
The bound valid on every ring is
\[
                    \frac23 u\le q\le\frac{\pi}{2}u .                 \tag{1}
\]
The upper bound follows pointwise from \(w\le\pi/2\). The lower constant is sharp. It suffices to prove it for occupations \(1+\cos(L\sin\phi)\) and \(1-\cos(L\sin\phi)\), since \(a\ge|h|\). Equivalently, \(|3\,{\rm sinc}(L)-2J_0(L)|\le1\).

For \(0\le L\le3\), put \(y=|\sin\phi|\). The functions \(w\) and \(1+\cos(Ly)\) both decrease with \(y\), so their covariance is nonnegative. This gives even \(q\ge u\) for the plus ray. On the minus ray, weight azimuthal probability first by \(y^2\), then by \((1-\cos(Ly))/y^2=(L^2/2){\rm sinc}^2(Ly/2)\). The second weight decreases with \(y\) since sinc is decreasing and nonnegative on \([0,\pi]\). Under the \(y^2\)-weighted probability, applying this extra weight therefore cannot decrease the mean \(w\). The covariance fact follows by integrating the product of the two same-sign differences at independent arguments. Here \(\langle y^2\rangle=1/2\) and \(\langle w y^2\rangle=1/3\), hence the weighted mean is \(2/3\). The zero occupation on the minus ray at \(L=0\) satisfies (1) directly. For positive \(L\) tending to zero its ratio converges to \(2/3\).

On \(3\le L\le8\), the derivative of \(3S-2J\) is bounded in absolute value by \(7/2\). Use \(S=\int_0^1\cos(Ly)\,dy\) and \(J=\langle\cos(L\sin\phi)\rangle\) to bound the two derivatives by \(1/2\) and \(1\). At the 41 rational nodes \(L=j/8,\ 24\le j\le64\), Lean's kernel directly checks
\[
 |3S_{14}(L)-2J_{0,14}(L)|<0.67 ,
\quad S_{14}=\sum_{k=0}^{14}\frac{(-1)^k L^{2k}}{(2k+1)!},
\quad J_{m,14}=\sum_{k=0}^{14}
        \frac{(-1)^k(L/2)^{2k+m}}{k!(k+m)!}.
\]
For \(m=0,1\) and for sinc, the absolute first omitted term at 8 is below \(10^{-6}\); every subsequent term decreases on this interval. Every argument is within \(1/16\) of a node. Thus the required absolute value is at most \(0.67+5\times10^{-6}+7/32<1\).

Finally \(J_0'=-J_1\), and Bessel's equation gives
\[
 (J_0^2+(J_0')^2)'=-2(J_0')^2/L\le0 .
\]
At 8 the same rational Taylor table and remainder give \(|J_0|<0.173,\ |J_1|<0.236\). The sum of their squares is below \(0.30^2\), so for \(L\ge8\) the desired bound follows from \(3/8+2(0.30)<1\). This proves (1), for every wavelength and phase. [Bessel equation and series](https://dlmf.nist.gov/10.2) · [Angular integral representation](https://dlmf.nist.gov/10.9) · [Recurrence relations](https://dlmf.nist.gov/10.6)

## What a nearly full ring must pay

The vacant occupation \(1-f/g\) has ring count \(1-u\) and ring incidence \(1-q\). Its upper bound gives \(q\ge1-K(1-u)\), \(K=\pi/2\). Combining with the lower bound in (1) and writing \(k=2/3,\ p=(K-1)/(K-k)\) gives
\[
 q\ge k u_1+K u_2,\qquad u_1=\min(u,p),\qquad u_2=(u-p)_+ .
\]
These are two mathematical portions of the occupied number. The first has capacity \(gp\) and the second \(g(1-p)\) per unit momentum volume. No physical subpopulation is claimed to be gyrotropic. Both inequalities are linear in \(u,q\) before taking the maximum. Consequently they hold for convex mixtures of any cap-respecting single harmonics, even with different wavelengths and phases at the same ring. A sum with arbitrary interfering Fourier coefficients and only a bound on the final sum's occupation is a larger class.

For nonrelativistic gyrophase-averaged one-way cost \(C=r^3\sin\theta/(2\pi m_e^2)\), the spin-filled sublevel volume is \(g|\{C<c\}|=Ac\), \(A=(4/3)\pi^3m_e^2 g\). On any radial cutoff the sublevel volume can only decrease. Let \(n_1,n_2\) count the two portions within the cutoff. Applying N-392's layer-cake argument with their respective capacities, the integrated nonrelativistic cost obeys
\[
 Q_{\rm nr}\ \ge\ \frac{1}{2A}\left(
       \frac{k n_1^2}{p}+\frac{K n_2^2}{1-p}\right)
 \ \ge\ \frac{(n_1+n_2)^2}{2A\beta},
 \qquad
 \beta=\frac p k+\frac{1-p}K=\frac32-\frac1\pi <1.182 .
\]
The second inequality is Cauchy–Schwarz. This bound permits each portion to fill its own least expensive momenta independently. It does not require that a single wavelength simultaneously attain all those allocations. The sharp result pertains to the ring ratio in (1). All area or time averages can be included in the measure before applying the layer-cake bound: a normalized measure of material events with their own orientations has the same sublevel capacity. [Spin capacity and nonrelativistic phase volume](shaped-wall-gyrophase-density.md)

## Late operating pressure

Below 10 keV the exact relativistic incident cost is at least \(0.97C\) times the angular incidence weighting. Above 10 keV each electron has \(p\cdot v>19800\) eV, so the 100 eV pressure-per-electron ceiling leaves a cold count \(n_1+n_2\ge0.9848\bar n_e\). The sharp gyrotropic cost at density \(1.505\times10^{22}\) is \(8/\pi^2\) times its radial-ball cost, with the latter above 592 W/m². Hence
\[
 \bar Q_e\ge
 \frac{0.97}{\beta}\frac8{\pi^2}\,592
 \left(\frac{0.9848\bar n_e}{1.505\times10^{22}\ {\rm m^{-3}}}\right)^2
 \ {\rm W/m^2}.
\]
This uses the bound on total electron pressure per count; radial or gyrotropic tails outside the cold cutoff are unnecessary. Positivity gives \(\bar Q_{\rm charged}\ge\bar Q_e\).

Let \(P_m=\bar p_e+\bar p_D+\bar p_T\). Under local or commonly averaged neutrality of electrons, D, T and fully stripped helium, the sum of the three thermometers entails \(P_m\le 2(100\ {\rm eV})\bar n_e\). Density \(10^{22}\ {\rm m^{-3}}\) contributes \(320435.3268\) Pa to that upper bound. Using \(\pi^2<9.87\) and \(\beta<1.182\), the resulting lower bound for gross power already exceeds 600 W/m² at \(P_m=604500\) Pa and exceeds 666 W/m² at \(P_m=637000\) Pa. Both statements apply to pointwise quantities or to ratios of mean pressures and counts with the same measure. A fully time-averaged heat test can use a pressure requirement on its own time average. A late pointwise pressure alone does not supply that average. Applying the result to a bulk scalar-equilibrium pressure requires its physical identification with the material readout. The conclusion leaves the lower-pressure N-405 stationary branch intact. [Relativistic energy and thermometry bounds](shaped-wall-gyrophase-density.md) · [Lean tables and operating bounds](../../PlasmaLean/Design/HarmonicDensityCeiling.lean)
