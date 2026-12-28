# Angular current and a meridional detector of fixed physical width

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-481` |
| Title | Angular current and a meridional detector of fixed physical width |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-7`, `Q-26`, `Q-28` |
| Depends on | [N-475](circular-ten-second-device.md), [N-476](circular-measured-transport.md), [N-479](circular-neutral-paths.md), [N-480](circular-incident-light.md) |
| Dependency requirement | The weak kinetic and Maxwell laws, exact homogeneous bulk, area bound for two collars, and tunable outer circulation |
| Produces | Uniform smallness of two measured currents, including a fixed physical resolution chosen before the amplitude, and a nonzero early local reading on the same runs |
| Difficulty | Research. The detector must be selected before choosing the kinetic solution or observation time. |
| Status | Verified in Lean for the stated measured family |
| Lean evidence | Default library, [ten_second_fixed_width](../../PlasmaLean/Design/CircularMovingGraphRelWindowScenarios.lean), [coexist](../../PlasmaLean/Design/CircularMovingGraphRelWindowCoexist.lean), [turn_winding](../../PlasmaLean/Design/CircularMovingGraphRelToroidalPhysical.lean) |
| Audit evidence | Circular and full declaration checks at [ce0accbe](https://github.com/siddhartha-gadgil/PlasmaLean/tree/ce0accbe), covering 51,804 and 116,385 project declarations respectively. |
| Last updated | 2026-12-29 |

## The order of the choices

Fix a positive tolerance $\eta$ relative to the absolute linked SI winding current $|I|$ and a physical **half-width** $0<w\le 20c$ metres, with $c$ the numerical light speed in metres per second. Choose the field amplitude, then take any sufficiently large physical length $D=c\Lambda$. The [geometry alone](../../PlasmaLean/Design/CircularMovingGraphRelWindowLocation.lean) selects a center $y_0$ in the transverse coordinate. Let $i(t,y)$ be the signed particle current through the half-plane $z_0>0,\ z_1=y$. For every measured run covered by the theorem, every $0\le t\le 10$ seconds and every $w\le u\le20c$,
$$
 \frac{1}{2u}\int_{y_0-u}^{y_0+u}|i(t,y)|\,dy < \eta |I|.
$$
The signed reading equals minus the time derivative of the corresponding mean electric displacement almost everywhere in time. The [formal balance](../../PlasmaLean/Design/CircularMovingGraphRelWindowBalance.lean) gives the integral identity on every interval and a Lipschitz constant $\eta |I|$ for the displacement. The center can depend on size. It is fixed throughout the pulse and shared by all settings. Previously the all-time estimate in [N-476](circular-measured-transport.md) used a width proportional to $D$.

## Keeping the center independent of the run

Write $n$ for the charge-weighted carrier count, in units of $10^{20}\,{\rm m}^{-3}$. Each helium population has weight two and neutrons have weight zero. The reaction and angular terms vanish under this test. Let $J_n$ be the corresponding vector flux divided by $c$. Relativistic speed gives $|J_n|\le n$. Outside the physical collar $S$ of width $13c$ around the two faces the radial bulk gives $J_n=0$ and $n(t)=n(0)$ almost everywhere at every time.

For a smooth window $\psi$ on coordinates in light-seconds with $0\le\psi\le1$ let
$$
 W(t)=\int_S \psi(z/c)n(t,z)\,dz.
$$
The [local continuity law](../../PlasmaLean/Design/CircularMovingGraphRelWindowLocal.lean) follows by cutting off beyond the compact support of the solution, taking a momentum cutoff beyond the support of the raw reaction law, and using the all-time trace equation. Subtract the stationary contribution on $S^c$. If $|\nabla\psi|\le\psi/20$, the [remaining transport](../../PlasmaLean/Design/CircularMovingGraphRelWindowStock.lean) is bounded by $W(t)/20$. Hence
$$
 W(t)\le W(0)+\tfrac12\sup_{0\le s\le10}W(s).
$$
The unweighted collar estimate bounds this supremum. Taking the supremum again gives $W(t)\le2W(0)\le4\int_S\psi(z/c)\,dz$ by the initial density ceiling.

Take the [Cauchy kernel](../../PlasmaLean/Design/CircularMovingGraphRelWindowScreen.lean)
$$
 \psi_s(x)=\frac{1}{1+((x_1-s)/20)^2}.
$$
It satisfies the gradient test, has mass $20\pi$ in $s$, and is at least $1/2$ within twenty light-seconds of the center. Average in $s$ over an interval of length $h\Lambda$ within the common band of half-width $hD$. Fubini and $|S|\le MD^2$ give a center with
$$
 \int_S\psi_s(z/c)\,dz\le \frac{20\pi c MD}{h}.
$$
For $\Lambda h\ge40$ the entire physical strip centered at $y_0=cs$ stays inside the common band. Write $K=10^{20}e c$ for the conversion of count to current density. Pointwise domination of the SI current by $Kn$ and the plane integration bound yield
$$
 \int_{y_0-u}^{y_0+u}|i(t,y)|\,dy
 \le 160\pi c\,KMD/h.
$$
The linked current also scales linearly in $D$. Thus one uses the previous [amplitude criterion](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPopulation.lean) with the smaller tolerance $\eta w/(80\pi c)$ in [Shape.fixed_width](../../PlasmaLean/Design/CircularMovingGraphRelWindowFixed.lean). Since $w$ may be fixed, the relative width tends to zero. Sending $w$ to zero at fixed amplitude loses the bound.

## Angular periods

There is another current that needs no choice of plane. Pair the SI density $J$ with
$$
 \omega=\frac{1}{2\pi}\frac{(-z_1,z_0,0)}{z_0^2+z_1^2}.
$$
This [vacuum field](../../PlasmaLean/Design/CircularMovingGraphRelToroidalAngle.lean) is closed and divergence free off the axis. Along any differentiable lifted path in positive radius with integrable angular velocity, the integral is the change of polar angle in turns. This proves the normalization on meridians and longitudes. Dilation leaves the physical form unchanged. It need not be tangent to the vessel boundary.

The [closed-probe estimate](../../PlasmaLean/Design/CircularMovingGraphRelToroidalResponse.lean) holds for every time and bounds even $\int |\langle J,\omega\rangle|\,dz$ by $\eta|I|$. More generally, work on the annular part of the reference vessel at radius above $\rho$. Take every $C^2$ closed form whose norm there is at most $1/(2\rho)$, and apply the one-form scaling $G(z/D)/D$. A common collar works for this entire family. A compact extension agreeing near the collar is admissible in the weak Maxwell equation. This gives the balance with the change in electric displacement and controls the latter with the same Lipschitz constant. The bound uses the carrier inventory, independently of the momentum cutoff.

## What can still be detected

On the [same canonical runs](../../PlasmaLean/Design/CircularMovingGraphRelWindowCoexist.lean), a pair of localized probes integrating over the two pressure faces gives a different result. At fixed longitude and relative to each active winding, the absolute value of the time integral over $[0,T]$ exceeds $c_0T^3$ for all sufficiently short positive $T$ and sufficiently large sizes depending on $T$. The coefficient $c_0>0$ is [explicit](../../PlasmaLean/Design/CircularMovingGraphRelSpatialConductionPlanarDevice.lean). The probe uses tangential disk averages, arc length and the time-dependent normal light cone. The integrated estimate uses a measurable angular limit selected from the actual readings.

[N-483](circular-section-current.md) defines the current on each central plane almost everywhere in time and controls all positive response times. The raw peak still depends on the kinetic cutoff. The current bounds are for the measured runs with the prescribed bulk. The larger neutral class in [N-482](circular-drift-transport.md) shares the geometry. The argument above uses exact equality to the radial bulk off the two collars, which can fail in that larger class. The scale and field strength remain unrestricted, and the light calculation in [N-480](circular-incident-light.md) still assumes a prescribed absorption law.
