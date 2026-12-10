# A full thermal momentum tail reaches the vacuum through a diffuse edge

| Field | Value |
| --- | --- |
| ID | N-324 |
| Kind | Geometric kinetic obstruction on a finite pulse |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-220 shaped vessel, N-242 finite-width kinetic layer, N-318 nominal pressure configuration, N-320 hot-core geometry and thermal measure, N-322 first-contact interpretation |
| Dependency requirement | A hot birth set with a positive density on all momentum cones, an enclosing open annulus required to stay empty, a passive interface traversed by full orbits, and a uniform bound on the electromagnetic force until first exit |
| Produces | A finite-rigidity cone of tritons entering the annulus by 14 ns on the wider N-318 device, and a finite-band obstruction at any time past the supporting plane's light-travel time in bounded electric and magnetic fields |
| Status | Lean checks the rigidity budget, projected flight, triton speed, shaped-slab escape and positive common-time population. The passage from the physical force law to the impulse bound and the thermal weight estimate are manuscript deductions. |
| Last updated | 11 December 2026 |

An exactly empty annulus cannot enclose the wider N-318 plasma through **14 ns** if an ordinary 15 keV Maxwell–Jüttner triton population is present on any open subset of the core. The density may taper smoothly to zero before the boundary. The explicit tritons used here have several GeV of kinetic energy and an extraordinarily small thermal probability. This result decides compatibility with a literal vacuum. The N-322 criterion for excessive material flux uses a separate, much more numerous 15–18 keV edge cohort and a specified liner placement. [Fixed-guide ideal equilibrium](shaped-wall-fixed-guide-tilted-sheet.md) · [Sharp-edge material bound](shaped-wall-thermal-sheet-first-contact.md) · [Lean proofs](../../PlasmaLean/Design/ThermalTailAccess.lean)

## Access through a finite layer in bounded fields

Take an ordinary relativistic particle of positive rest mass \(m\), finite charge \(q\), physical momentum \(p\), and velocity \(v=cp/\sqrt{|p|^2+(mc)^2}\). A uniform field bound gives \(|\dot p|\le F=|q|(\|E\|_\infty+c\|B\|_\infty)\) up to the first exit. No stationarity or field symmetry is used. Assume there is no intervening material, singular reflecting force or instantaneous removal. Select births of magnitude \(P\) in the cone \(p(0)\cdot n\ge\sigma P\) for a fixed unit direction \(n\). For \(0\le t\le h\), the lower projected momentum and upper mass-shell denominator are
\[
 p(t)\cdot n\ge \sigma P-Fh,\qquad
 \sqrt{|p(t)|^2+(mc)^2}\le P+Fh+mc .
\]
Suppose the relevant hot region lies below a plane at projected distance at most \(d\) from the selected births. For \(ch\sigma>d\) choose any finite momentum band above the threshold
\[
 P>\frac{Fh(ch+d)+dmc}{ch\sigma-d}.
\]
The particle's projected velocity exceeds \(d/h\) by a fixed positive margin throughout any flight remaining inside until \(h\). Integration reaches beyond the plane, a contradiction. The constants are uniform on a closed band strictly above threshold. This is the estimate formalized in Lean. The relativistic light-speed bound also gives the converse causal test. If the entire birth population is at distance greater than \(ch\) from an exterior target, this population cannot reach it by \(h\). The plane test need not give the earliest arrival on a particular curved surface. [Relativistic Vlasov–Maxwell characteristics](https://arxiv.org/abs/math/0301175)

There is a local version for a target that occupies only part of a plane. For a central launch \(p(0)=Pn\), lift \(p\) to \((p,mc)\) in Euclidean four-space. For nonzero \(a,b\) the triangle inequality gives \(|a/|a|-b/|b||\le 2|a-b|/|b|\). With \(a=(p(t),mc)\), \(b=(Pn,0)\), integrate the bound on the spatial component to get
\[
 |x(t)-x(0)-ctn|\le \frac{2mc^2t+cFt^2}{P}.
\]
For a launch direction \(u\) with \(|u-n|\le\delta\) add \(ct\delta\). Thus every compact straight flight ending strictly inside an open target, at positive clearance from intervening material, has a tube of finite-band launches ending there at the same time. One first chooses launch and direction neighborhoods smaller than the geometric margin, then a large enough finite \(P\). This argument gives access to visible patches and applies in either field handedness.

## A finite triton band in the actual toroidal tube

In the wider N-318 geometry used by N-320 the plasma is contained in \(|Z|<1.0001(0.70)(4\,{\rm m})<2.801\,{\rm m}\). This is a bound in physical Cartesian height valid around the full torus. Divide the positive hot birth population by the sign of its initial \(Z\). At least one half-space has positive birth mass. On that half choose \(n=e_Z\) or \(-e_Z\) pointing away from the midplane, so \(z(0)=n\cdot x(0)\ge0\). This choice works for a hot patch anywhere inside the core. The general bound above gives access for every \(h>2.801\,{\rm m}/c\) by taking \(\sigma\) close enough to one and the momentum high enough. The time is less than 9.37 ns; for any shorter distance to the chosen plane one can substitute the smaller \(d\). [Physical tube and launch measure](shaped-wall-hot-core-thermal-retention.md)

Take now the actual magnetostatic bound \(E=0,\ |B|\le B_*=5.12\,{\rm T}\) inside the ideal pressure interface. Select
\[
 4\,{\rm m}<\frac{|p|}{|q|B_*}<4.1\,{\rm m},\qquad
 |\widehat p(0)-n|<0.1 .
\]
The first length is the magnetic rigidity divided by \(B_*\). It refers to total momentum and is defined without a local field direction. The cone has positive solid angle. The relativistic magnetic equation gives constant \(P=|p|\), constant speed \(V\), and \(|\dot{\widehat p}|\le |q|B_*V/P\le7.5\times10^7\,{\rm s}^{-1}=:\omega\). The direction bound is independent of magnetic gradients. With \(mc\le(5.02\times10^{-27})(3\times10^8)\) SI and \(|q|\ge1.60\times10^{-19}\,{\rm C}\) one has \(P/(mc)\ge2.1\), so \(V\ge2.69\times10^8\,{\rm m/s}\). [Relativistic mass shell and CODATA constants](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf)

The identity \(\widehat p\cdot n=1-|\widehat p-n|^2/2\) yields
\[
 z(h)-z(0)\ \ge\
 V\left[(1-\alpha^2/2)h-\alpha\omega h^2/2-\omega^2 h^3/6\right],
 \qquad \alpha=0.1 .
\]
At \(h=14\,{\rm ns}\) the right side exceeds \(2.85\) m. A path staying in the hot region would end at \(z(h)<2.801\) m. Therefore it exits the closed hot region strictly before \(h\). There is an open exterior annulus between this surface and an enclosing material liner. By continuity the path spends an open time interval in it before first material contact. The proof does not prescribe how the liner interacts with a particle after first contact. If the fields are specified only inside the hot core, argue by contradiction assuming no path goes outside, using the interior bound and its bounded one-sided boundary values. The actual N-318 fields also have the stated bound through the close liner.

The Maxwell–Jüttner phase-space law \(a(x)\exp[-K/(kT)]\,d^3x\,d^3p\) assigns positive mass to this finite cone wherever \(a(x)>0\) and \(T>0\). An arbitrary smooth edge taper may change the amount but cannot annul the selected interior mass. For transported nonnegative measures use a characteristic representation, for example under classical Vlasov regularity or the superposition hypotheses in N-322. Each selected flight spends an open subinterval of \((0,h)\) in the annulus. Rational times cover this event countably, so at **one common time** the exterior triton population is strictly positive. The conclusion persists under finite-rate Poisson interruptions if the surviving fraction of the selected cohort is positive. This argument does not establish the same pathwise estimate for angular diffusion. [Jüttner equilibrium distribution](https://doi.org/10.1103/PhysRevLett.99.170601) · [Bernard, superposition for the transport equation](https://arxiv.org/abs/math/0701451)

## Size of the tail and consequences for candidate design

A triton at \(P/(mc)\ge2.1\) has \(K>3.6\,{\rm GeV}\) for \(mc^2>2.8\,{\rm GeV}\). At 15 keV this gives \(x=K/(kT)>240{,}000\). For the N-320 rest-frame Jüttner law with \(\tau=kT/(mc^2)<6\times10^{-6}\),
\[
 \mathbb E(e^{x/2})\le 2^{3/2}(1+15\tau/4+15\tau^2/4)<3 .
\]
Indeed the density in \(x\) is proportional to \(x^{1/2}e^{-x}(1+\tau x)\sqrt{1+\tau x/2}\). Its normalizing integral is at least \(\Gamma(3/2)\). In the tilted integral use \(\sqrt{1+\tau x/2}\le1+\tau x/4\) and integrate the resulting three gamma moments against \(e^{-x/2}\). The probability of the entire selected band is therefore at most \(3e^{-120000}\). This upper bound is for the proof's very energetic cohort. It gives no upper bound on losses from lower-energy particles or on total first-incidence power.

The obstruction applies to a literal empty annulus and a full unbounded isotropic momentum law on a hot patch. It also excludes exact stationarity with those two properties. A smooth distribution with compact momentum support, an anisotropic distribution that suppresses the escaping cone, a finite-density exterior, or a plasma separated by material can have different behavior. N-242 realizes the compact alternative in a planar kinetic layer. An observation of positive triton mass alone cannot assert a nonzero total electromagnetic current there, since other populations may cancel the current. Finite allowed number, energy and material-load budgets still require their quantitative tests on the same physical history. [Compact kinetic pedestal](../reasoning/2026-12-10-shaped-wall-equilibrium/tilted-kinetic-layer.md) · [Finite-pulse kinetic and coil specification](../../sources/PlasmaLean_Kinetic_Coil_Research_Brief.pdf)
