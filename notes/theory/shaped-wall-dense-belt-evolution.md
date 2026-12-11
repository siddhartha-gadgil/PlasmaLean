# The dense cold electron belt rotates into the shaped wall

| Field | Value |
| --- | --- |
| ID | N-393 |
| Kind | Finite-time kinetic exclusion for the compressed wall preparation |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 harmonic guide, N-285 material readouts, N-362 specular characteristics, N-376 counting repeated impacts and N-392 dense electron belt |
| Requires | The N-392 cold electron belt extended by the nearest wall normal into an initial 0.1 μm collar, a sufficiently weak 5 T member at fixed minor length at least 1 mm, or a fixed weak shape at sufficiently large finite uniform dilation, \(E=0\), and specular electron transport. The collisional bounds specify the loss integral on the counted trajectories. |
| Produces | A spatially uniform initial wall-power failure from 1–2 ps, and a separate lower bound on charged incidence averaged over the whole wall and the 1.5 s gate, including unit-rate BGK scattering. |
| Status | Manuscript characteristic and phase-volume proof; Lean checks the temperature-independent SI calibration, turn angle, first-flight bound, transverse impacts, sum of surviving returns and operating margins. |
| Last updated | 11 December 2026 |

The N-392 preparation carries up to 1.4 MPa at launch with less than 539 W/m² gross incidence. In the prescribed guide its low-energy electrons alone already deliver **over 980 W/m² from 1 to 2 picoseconds** in collisionless evolution. At unit electron scattering rate the loss on those first flights is below \(2\,10^{-12}\). Following a separate positive volume of those electrons through all their specular returns gives a **1.5-second mean above 1480 W/m²** without scattering and **above 695 W/m²** at the nominal scattering rate. The 600 W/m² cap applies to gross incidence. A specular return contributes to that readout each time even when the material absorbs no energy. [Definition and initial readouts of the belt](shaped-wall-gyrophase-density.md) · [Gross impact accounting](shaped-wall-emitted-wall-returns.md)

## The part of the distribution being tested

Use the N-392 electron density \(n=4.4\,10^{22}\ {\rm m^{-3}}\), occupation ceiling \(g=2/h^3\) and full cold filling density \(0.98g\). With \(L=6\) and \(\mu=|\hat p\cdot n_W|\), the cold trace is filled to that density inside \(r<r_0\) and in \(\mu<(r_0/r)^3\) through \(e^6r_0\). The count fixes \(r_0^3=3n/[4\pi(0.98g)19]\). Extend the material law into the outer gas using the nearest point's normal. We need only \(6r_0\le r\le8r_0\) and \(\mu\le15/(16\cdot512)\), on which we require a density at least \(0.95g\) throughout the initial collar. This compact band is strictly inside the ideal fill. A small radial mollifier in physical momentum preserves the full cold count and the required floor there. Increasing the radius of the separate high-energy shell reduces its mixing weight at every target pressure in the given interval. The positive floor survives the final retuning to the exact launch pressure. All other electrons, ions and subsequent gains may be dropped in a lower incidence bound.

Use \(v=|v_e(p)|\), \(\gamma=(1+r^2/(m_ec)^2)^{1/2}\), and \(\Omega=|e|B/(\gamma m_e)\). Here \(r_0\) is about \(4.346\,10^{-27}\ {\rm kg\,m/s}\); all tested electrons have \(v<38300\) m/s. Choose a member with the surface magnitude of its guide sufficiently close to 5 T that \(8.7\,10^{11}\le\Omega\le8.9\,10^{11}\ {\rm s}^{-1}\) throughout the tested band at the wall. The vacuum construction tends to the unit-strength reference guide as shaping is weakened. Uniform physical dilation preserves these surface strengths and makes field and normal variations small on each fixed physical neighborhood. Equivalently both the strength bounds and local slow variation can be taken as measured hypotheses. [Guide, curvature and scale dependence](shaped-wall-characteristic-aperture.md) · [SI constants](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf)

The radial integral is conveniently priced by
\[
 Q_0=\frac{\pi(0.98g)r_0^6}{12m_e^2}
 =\frac{Q_{\rm ball}(n)}{0.98\cdot19^2}>14.25\ {\rm W/m^2}.
\]
For exact relativity \(Kv\ge0.999\,r^3/(2m_e^2)\) on this band by the factor \(2/(\gamma(1+\gamma))\). The angular element in coordinates \(u\) (signed normal direction cosine) and \(\phi\) (azimuth in the tangent plane) is \(du\,d\phi\). Both incidence calculations therefore use the same radial integral \(I=\int_6^8 k^5dk=(8^6-6^6)/6\). With the threshold \(0.95g\), the unit factor multiplying an angular flux integral is \(Q_0(6/\pi)I\,0.999(0.95/0.98)\).

## An incoming free flight for a full picosecond window

At a material endpoint use inward normal coordinate \(x\) and tangential coordinate \(y\) perpendicular to the guide, choosing its sign so the frozen equations read \(v'_x=-\Omega v_y,\ v'_y=\Omega v_x\). At each \(r\) select the actual incoming momenta by rotating the following directions through the frozen angle \(\Omega t\). Put
\[
 -v_x(0)/v=u\in[1/(8\cdot512),7/(8\cdot512)],\qquad
 v_y(0)/v=\sqrt{1-u^2}\cos\phi,\quad |\phi|\le\pi/3 .
\]
The third component is parallel to the guide. This parametrizes a material momentum patch of the same angular measure as the displayed launch directions, since the rotation at each radius is orthogonal. For \(10^{-12}\le t\le2\,10^{-12}\) s, the turn lies between 0.87 and 1.78 radians and \(\sin(\Omega t)>0.75\). Hence the incident normal speed \(-v_x(t)=v[u\cos(\Omega t)+(v_y(0)/v)\sin(\Omega t)]\) exceeds \(0.34v\). In the flat model it is strictly directed toward the material at every intermediate time too. Up to angle \(\pi/2\) both summands are nonnegative and their sum is at least the smaller initial coefficient; beyond that angle the sine term dominates the perturbation \(u\). Backward from the endpoint there is no preceding reflection. The entire path lies within 77 nm of the material.

For the actual curved member with sufficiently large dilation, uniform ODE dependence and the strict transverse signs preserve this free flight in signed-distance coordinates. The endpoint velocity is prescribed from the frozen rotation, so its declared incoming cosine bound holds there exactly. At the initial point its angle to the local normal is within the larger occupied belt used above. At fixed minor length \(\ell\ge1\) mm the cylinder limit also has room. In the exact circular cylinder the free velocities rotate as in the planar calculation. Along 77 nm of flight the unit radial normal changes by at most \(77\,{\rm nm}/(\ell-77\,{\rm nm})<0.00008\), by differentiation of the radial unit vector. The smallest outward speed fraction on the frozen flight is at least \(1/4096\), and the gap between \(7/(8\cdot512)\) and \(15/(16\cdot512)\) exceeds 0.00012. Thus the cylinder flight hits no earlier material and starts inside the occupied belt. Finite-time local field and wall convergence as the shaping decreases preserves both strict tests. These statements are uniform over the compact direction patch, material points and stated times. The errors only need be smaller than the explicit gaps between angular cutoffs. The initial-transport term at the material is thus at least \(0.95g\) throughout the patch under collisionless evolution. Its gross flux is bounded below by
\[
 Q_0(6/\pi)I\,0.999(0.95/0.98)
       \frac{3}{2048}\frac{2\pi}{3}\,0.34 > 980\ {\rm W/m^2}.
\]
For a nonnegative gain and electron loss coefficient \(\nu\), multiply this bound by the minimum surviving fraction \(e^{-\int\nu}\) on these free flights. A survival of at least \(2/3\) suffices to exceed 653 W/m². Unit-rate BGK satisfies this with room. The selected D–T nuclear channel has no electron sink. This is a finite-width burst, but its duration alone would give only a small contribution to an average over 1.5 s.

## Which initially occupied trajectories keep returning?

Use the same frozen coordinates. Along flights \(w=v_y-\Omega x\) and \(v_\perp=\sqrt{v_x^2+v_y^2}\) are constant. At \(x=0\) specular reflection reverses \(v_x\) and preserves \(v_y\), so the same invariants continue across each impact. Start instead with \(6\le r/r_0\le8\), \(|v_x(0)|/v\le7/(8\cdot512)\), and \(|\phi|\le\pi/3\). For each such velocity choose all initial inward distances satisfying
\[
 -0.6\le z=\frac{v_y(0)-\Omega x}{v_\perp}\le0.8 .
\]
These distances are positive since \(v_y(0)/v_\perp>0.99\); their width is \(1.4v_\perp/\Omega\). They lie within 71 nm of the material. At every frozen impact the normal speed is \(v_\perp\sqrt{1-z^2}\ge0.6v_\perp\). In a complete flight the phase with \(v_y/v_\perp\ge z\) occupies angle \(2\arccos z\); thus both the first waiting time and every return time are at most \(2\arccos(-0.6)/\Omega<4.5/\Omega\). These are ordinary skipping magnetic orbits, with free streaming along the field in the third coordinate. [Robnik and Berry on magnetic billiards](https://michaelberryphysics.wordpress.com/wp-content/uploads/2013/07/berry136.pdf) · [Transverse return maps on the shaped wall](shaped-wall-emitted-wall-returns.md)

Set \(\Omega_{\min}=8.7\,10^{11}\ {\rm s}^{-1},\ \Omega_{\max}=8.9\,10^{11}\ {\rm s}^{-1}\) and \(h_g=5/\Omega_{\min}\). For \(T=1.5\) s we can use \(N=\lfloor T/h_g\rfloor\ge\Omega_{\max}T/5.2\) impacts on **every** counted trajectory of one sufficiently dilated actual member. To see this, around each footpoint use physical Euclidean coordinates oriented by its normal and guide. On balls of fixed radius greater than \(38300(T+1)\) metres the scaled boundary and field converge, with the derivatives needed for the flight and reflection maps, to their local tangent plane and constant field. The model strengths vary in the compact indicated interval. Each of the first \(N\) plane hitting times is a transverse root of signed distance, with a unique next root following a flight strictly inside the gas. The implicit-function theorem and interior clearance continue these roots and exclude intervening reflections. One first applies this argument on the compact initial phase family, then iterates the transverse return map a *finite* number of times. Uniform chart bounds on the fixed reference wall and the positive time and transversality reserves give a single sufficient dilation. Thus the \(j\)-th actual impact time \(t_j\) is at most \(j h_g\). This existence proof supplies no practical dilation threshold for the enormous number of returns. The normal-tube volume Jacobian on the initially counted depths can simultaneously be made at least 0.99. The launching population is needed only in the indicated collar.

One can also keep each fixed minor length \(\ell\ge1\) mm and reduce the shaping amplitude. In the straight circular cylinder choose the sign of the azimuthal velocity \(v_\theta\) so positive \(v_\theta\) turns an electron outward. The uniform axial field preserves \(r v_\theta+\Omega r^2/2\) and \(v_\perp\) in flights and reflections, using \(r\) here for physical cylindrical radius. Put \(\rho=v_\perp/\Omega<45\) nm. The tangential fraction that conservation requires at a hit is
\[
 z_W=\frac{v_{\theta,W}}{v_\perp}
   =z-\frac{x}{\ell}\frac{v_\theta}{v_\perp}
        +\frac{x}{2\ell}\frac{x}{\rho},\qquad -0.601<z_W<0.801 .
\]
Indeed \(x\le1.6\rho\) and \(x/\ell<0.00008\). The cyclotron center has distance \(d\) from the cylinder axis with \(d^2=\ell^2+2\ell\rho z_W+\rho^2\) (also derived directly at the launch point). Since \(|z_W|<1\), the two circles intersect transversely. The inside angle subtended at the cyclotron center is
\[
 2\arccos\!\left(\frac{d^2+\rho^2-\ell^2}{2d\rho}\right)
 =2\arccos\!\left(\frac{\ell z_W+\rho}{d}\right)<4.5.
\]
Here \(d/\ell\ge 1-\rho/\ell>0.9999\) and the argument is greater than \(-0.602\); \(\cos(2.25)<-0.602\), for example by the degree-eight alternating cosine bound. Hence the cylinder's first and subsequent waiting times satisfy the same bounds as above. The exact normal Jacobian exceeds 0.99 as well. For fixed \(\ell\) and the fixed finite gate, N-220's weak family converges in the local field and wall charts to this axial cylinder. The N-376 finite-transverse-itinerary argument on the compact marked population therefore supplies the same \(j h_g\) hitting-time bounds on sufficiently weak members *without* increasing \(\ell\). The required shaping threshold can depend on the gate and on \(\ell\). [Cylinder limit and finite-flight continuation on this family](shaped-wall-emitted-wall-returns.md)

## Integrating the flux over the full gate

Transport each initial phase element forward. Its initial energy \(K\) times its count contributes to total gross incident energy once at each regular impact, with the appropriate surviving weight if collisions deplete it. This follows from phase-volume conservation and the crossing change of variables \(dx\,d^3p=|v\cdot n|\,dt_{\rm hit}\,dA\,d^3p_{\rm hit}\) on each branch. Summing the first \(N\) branches counts physically distinct impacts of the same particles. The kinetic energy is fixed along every counted unscattered orbit. The measured area is the entire material area and the initial-volume integral uses its normal-tube Jacobian. [Forward counting with multiplicity](shaped-wall-emitted-wall-returns.md)

Integrating over the launch azimuth gives
\(\int_{-\pi/3}^{\pi/3} (v_\perp/v)\,d\phi\ge\sqrt{1-u^2}\int_{-\pi/3}^{\pi/3}\cos\phi\,d\phi>1.72\).
The entire signed \(u\) band has width \(7/2048\). Multiplying the initial distance width by \(N/T\) gives at least \(1.4v_\perp/5.2\). Therefore the counted collisionless gross wall power averaged over the gate and the wall has the lower bound
\[
 Q_0\frac{6}{\pi}I\,0.999\frac{0.95}{0.98}\,
 \frac{7}{2048}\frac{1.4}{5.2}\,1.72\,(0.99)>1480\ {\rm W/m^2}.
\]
At nominal unit relaxation rate, or if the cumulative electron loss to each counted \(t_j\) is at most \(t_j\) in seconds, the survival weight is at least \(e^{-t_j}\). Pair the \(j\)-th return with the \((N+1-j)\)-th. Their times sum to at most \((N+1)h_g\le T+h_g\). Convexity of the exponential makes the average survival over the first \(N\) actual impacts at least \(e^{-(T+h_g)/2}>0.47\). This bound is uniform over initial phase points, so the same forward count exceeds **695 W/m²** even when the entire gate is averaged. Gains from scattering or other populations only add gross energy. Alternatively a uniform surviving fraction above \(600/1480\) gives a sufficient path-integral test.

The exclusion tests the constructed low-energy belt, its gas-side continuation and the prescribed harmonic guide on the stated sufficiently weak or dilated members. It does not require the initial suprathermal pressure shell to return. A changing electric field, a different continuation of the belt in the first 0.1 μm, diffuse or absorbing material, or much larger loss along these orbits calls for a new transport comparison. The surface spectrum alone gives no repeated-impact result without physical incident particles in the adjacent gas. [Lean verification of the bounds](../../PlasmaLean/Design/DenseBeltEvolution.lean)
