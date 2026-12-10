# Collisions at paired points of the shaped wall

| Field | Value |
|---|---|
| ID | N-355 |
| Kind | Geometric obstruction to a colliding finite pulse, with an area certificate on the original vessel |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-220 harmonic guide and helical packet, N-285 operating point, N-292 material readout, N-351 specular derivative, N-354 intrinsic grazing transport |
| Requires | Sufficiently weak positive shaping of the fixed N-220 packet, nonzero original harmonic guide, zero tangential electric field at the material, specular traces with a classical grazing transport equation, and gyrotropic boundary traces of all populations entering the local sources on an open time interval |
| Produces | A positive-area patch of wall isotropy even with local rotation-covariant collisions and reactions. Under the stated operating and wall laws the whole-wall mean gross kinetic power exceeds 1144 W/m² at each qualifying time. |
| Status | Manuscript reduction from the kinetic equation and the one-cell harmonic expansion. Reproducible interval arithmetic verifies the coefficient margins. Lean verifies the sublevel transport domain, cancellation of matched sources, pitch rigidity and the native finite-pulse exclusion for the measured patch. |
| Last updated | 11 December 2026 |

On the original frozen harmonic guide, gyrotropy **only of the particle distributions at the material** over any positive operating interval already conflicts with the 600 W/m² mean gross wall limit, under the hypotheses below. The wall-normal derivative of each distribution is unrestricted. Collisions and fusion can act at the wall. Comparing two different points of equal magnetic strength eliminates their unknown local collision rates. This uses the actual shaped wall. A planar wall admits the anisotropic stationary distributions of N-350. [Cold kinetic slab](shaped-wall-gyrotropic-isobaric-slab.md) · [Earlier collar test](shaped-wall-gyrotropic-wall-compatibility.md)

## What local collision law is used

For species \(i\), write \(f_i(t,x,p)=F_i(t,x,r,s)\) **on the wall**, where \(r=|p|\), \(b=H/|H|\) and \(s=p\cdot b\). Allow odd parallel flows and arbitrary dependence on energy. Assume all species needed by a source have boundary traces of this form, or that the source directly has the matching property derived below. The kinetic equation extends to grazing momenta with the time, tangential position and momentum derivatives used below. At grazing, specular symmetry gives \(\partial_{p_n} f_i=0\). A normal electric force and the magnetic force at tangent momentum therefore drop out. There is no tangent electric force. These are trace regularity hypotheses on the proposed operating solution. Weak or finite-energy existence by itself does not give the required grazing identity. [Intrinsic grazing derivation](shaped-wall-grazing-gyrotropy.md) · [Relativistic specular Vlasov–Maxwell–Landau local theory](https://arxiv.org/abs/2310.07192)

Allow a local source \(\mathcal C_i\) with the following property: when the complete input velocity distributions at two points agree after a rotation, the outputs do too if the local source parameters agree. This holds directly for a spatially homogeneous binary collision or reaction kernel built from rotationally invariant scalar products and isotropic conditional center-of-momentum emissions, provided its integrals and traces exist. A common scalar parameter such as \(|H|\) is allowed. A wall injector, a spatial gradient closure, untracked nongyrotropic ash affecting scattering, or a source varying with material position requires its own comparison. The same covariance at a single point implies that the output is gyrotropic there. It has equal values for the two grazing directions with the same \(r,s\). A nonzero rotationally covariant reaction can therefore be used without setting its rate or its pressure production to zero. [Selected D–T kernel](shaped-wall-collisional-thermal-burn.md)

## Two points that see the same collision law

Normalize the strength \(S=|H|\) and the magnetic wall potential \(\phi\) by the common round-guide strength so that \(\nabla_W\phi=S b\) and \(S=1\) in the straight limit. Work on one lifted cell. Put \(\tau\perp b\) in the tangent plane, \(q=\operatorname{div}_W b\) and \(d=\operatorname{div}_W(Sb)\). For each fixed momentum radius let \(D=m_i\gamma_i(r)\). At the grazing directions \(p=sb\pm\sqrt{r^2-s^2}\,\tau\), the intrinsic kinetic equations have the common source \(D\mathcal C_i\). Their difference gives
\[
 F_\tau+s(\tau\log S) F_s=0 .
\]
Consequently in the coordinate \(z=s/S\), the value of \(F\) is constant along every connected arc of a \(\phi\)-level on which \(|z|S<r\). Locally write it as \(G(t,\phi,r,z)\). The average of the two equations gives
\[
 D G_t+z S^2 G_\phi+
 \left(\frac{r^2 q}{S}-z^2d\right)G_z=D\mathcal C_i .                 \tag{1}
\]
These cancellations use the fact that \(b\) is the direction of a nonvanishing gradient field *on the wall*. The transverse transport exists for arbitrary smooth distributions meeting the boundary gyrotropy hypothesis. [Velocity signs and coordinate change](../../PlasmaLean/Design/GrazingWallGyrotropy.lean)

Choose two points on a \(\phi\)-level with equal \(S=S_*\) and connected by an arc on which \(S\le S_*\). For **every** momentum radius of **each** species, all pitches interior to the physical interval at either endpoint satisfy \(|z|S<r\) throughout the connecting arc. Thus the complete velocity laws at the two endpoints agree after a rotation carrying one \(b\) to the other; take the limiting parallel directions by continuity. For each strictly interior pitch this transfer also holds on a neighborhood of its \((t,\phi,r,z)\) values. Indeed the strict pitch slack on the compact arc persists under small endpoint displacements. The endpoints lie on two regular branches and the geometric arc deforms smoothly. The two local functions \(G\) consequently have identical \(G_t,G_\phi,G_z\). Their kinetic sources in (1) agree by the preceding rotation property, even if the sources depend on other velocities or other species. Pairing points across a higher intervening magnetic maximum would lose this conclusion for some pitch angles.

Subtract (1) at the endpoints. With \(\Delta\) denoting the left-minus-right difference,
\[
 \left[r^2\Delta(q/S)-z^2\Delta d\right] G_z=0 .
\]
It suffices that the polynomial in brackets be nonzero at *one algebraic test value* of \(z\). Continuity then forces \(G_z=0\) on the whole open pitch interval; the finite set of roots cannot support a nonzero continuous derivative. In particular one may evaluate the **polynomial** at \(z=r\), even where \(r/S_*<r\). The proof never evaluates a particle law at an impossible pitch. The wall distributions are isotropic in the laboratory at both ends of every such pair. [Compiled elimination of the exceptional pitches](../../PlasmaLean/Design/PairedGrazingWall.lean)

## An explicit area of pairs on N-220

Let \(\theta\) denote the angle in the original one-cell wall graph and set \(y=\theta-\pi/2\). In the true potential coordinate the fixed-packet expansion and its derivatives give
\[
 S=1+\epsilon f_\sigma+O(\epsilon^2),\qquad q=O(\epsilon),\qquad
 bS=\epsilon f_{\sigma\sigma}+O(\epsilon^2).
\]
Here the derivatives of the reference potential \(f\) are evaluated on the straight unit boundary at \((\theta,\phi)\). The bend is \(O(\epsilon^2)\); the remainders are uniform on the cell at the finite derivative orders used here. The normalized physical wall-area density in these coordinates tends uniformly to that of the flat parameter torus. Going around the device repeats the same cell. [Actual harmonic expansion](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Endpoint geometry](shaped-wall-grazing-gyrotropy.md)

Take the open rectangle
\[
 |\phi-\pi/2|<0.002,\qquad 0.37<y<0.48 .
\]
At the central phase, the first-order strength profile has the form \(g(y)=a\cos y+b_2\cos(2y)\), and the first-order axial derivative has the form \(h(y)=c\sin y+d_2\sin(2y)\). The table gives rigorous open intervals in units of \(10^9\), using the actual 384-bit Fourier–Bessel packet.

| quantity | enclosure |
|---|---|
| \(a,\ b_2\) | \((4.61,4.62),\ (-9.49,-9.48)\) |
| \(c,\ d_2\) | \((95,96),\ (-204,-203)\) |
| bounds on the absolute phase derivatives of \(g,\partial_y^2g,h\) | \(300,\ 910,\ 6500\) respectively |

On \(|y|\le0.65\), the first-order strength profile has second derivative above \(3\times10^9\) over the whole phase interval. Its value at \(-0.10\) is below its value throughout the stated positive patch and its value at \(-0.65\) is above it. The margins exceed \(0.7\times10^9\) and \(10^9\) respectively. For the endpoint bounds one uses monotonicity of the **central-phase** even profile on \([0,0.65]\) followed by the uniform phase error at both points. Thus for each point in the positive rectangle there is a left match with \(y_-\in(-0.65,-0.10)\), and strict convexity puts the connecting arc below the common endpoint strength. Both endpoints are regular because a strictly convex function taking the same value twice has derivatives of opposite sign there. The strict inequalities persist on the actual guide for every sufficiently small positive \(\epsilon\).

Throughout the positive patch \(h<-9\times10^9\), while on the left interval \(h>9\times10^9\), including the phase error. Since \(d=S q+bS\), at the test value \(z=r\) the coefficient from (1) divided by \(r^2\) is
\[
 (1/S-S)q-bS=-\epsilon f_{\sigma\sigma}+O(\epsilon^2).
\]
It has opposite signs on the paired arcs for sufficiently weak positive shaping, uniformly in \(r>0\) after this division. Every species is therefore isotropic on the entire positive rectangle. The interval checker derives the scalar margins directly from the original packet, signed integer intervals and alternating Taylor bounds. The asymptotic reduction to the physical wall has an unevaluated smallness threshold. [Reproducible coefficient and area certificate](../reasoning/2026-12-10-shaped-wall-equilibrium/computations/grazing_wall_pair.py) · [Original packet data](../reasoning/2026-12-09-shaped-wall/packet-certificate.md)

## Finite-pulse consequence on the shaped wall

An area density of at least \(0.99\) times the normalized flat density gives the positive rectangle a whole-wall area fraction greater than \(0.000011\). No area is credited to the second endpoint. The original vacuum field makes the measured scalar pressure constant in space if static scalar force balance holds. The specified core density and pressure-temperature floors give at least 429000 Pa. On this patch the normal kinetic stress of each pressure-carrying species equals its scalar pressure. The N-292 locally neutral, positive semiclassical wall mixture then has gross incident charged kinetic power above **104 MW/m²** on the patch. Incident power elsewhere is nonnegative. The resulting **whole-wall mean exceeds 1144 W/m²**, above the allowed 600 W/m² at every qualifying readout. This already rules out any positive interval of such operating readouts for the original harmonic candidate, without imposing a gyrotropic normal derivative, a collisionless wall or an unevaluated value of the fusion rate. A specular surface can reflect this incident energy with zero net deposition.

For an allowance imposed on a whole time average alone, nonnegative power at other times bounds the fraction of qualifying times by \(600/1144\), below 0.525; an entire qualifying interval used as the averaging window fails. The result permits arbitrary angular distributions in the plasma interior. The additional requirement it imposes on a surviving design is at the material itself: its full kinetic distributions or sources must leave the class tested here during operation, or its wall model, pressure coupling or guide must change. Exact wall gyrotropy is stronger than a gyrotropic fluid pressure tensor and is distinct from a guiding-centre model in which the gyrophase has already been averaged away. [Pulse contract exclusion on the partial aperture](../../PlasmaLean/Design/PairedGrazingWall.lean) · [Wall incidence bound and material assumptions](shaped-wall-harmonic-pulse-wall-exclusion.md)
