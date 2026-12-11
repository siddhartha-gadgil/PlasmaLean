# An angular-momentum population exposes the outer shaped wall

| Field | Value |
| --- | --- |
| ID | N-441 |
| Kind | Transfer of an exact symmetry construction and a finite-pulse material obstruction |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220 for the weakly shaped torus, N-270 for the relativistic pressure inequality, N-285 for the operating budget, N-412 for the area and normal measurements, N-437 for the electron pressure-to-speed comparison, N-439 for the exact curved angular-momentum construction |
| Requires | The measured weak-shape geometry stated below. The virtual electron population at the wall inherits an actual hot-core law expressed in momentum magnitude and mechanical toroidal angular momentum divided by that magnitude. The real trace may fall below the virtual population by a quantified deficit. |
| Produces | An area- and gate-mean heat bound on the original shaped material for this symmetry construction. With full transmission and the 600 W/m² cap, the core's mean meridional pressure per electron is below 0.015 eV, independent of aspect ratio and uniform physical dilation. Separately, dense passive material must show less than 0.0051 eV in mean normal electron stress per particle. |
| Status | Momentum-coordinate transport, the geometric divergence identity and interpretation of the physical traces are manuscript proofs. Lean verifies the angular integral, pitch spreading, numerical geometry, weighted mass-shell support, operating heat bounds and aspect-ratio implication. |
| Last updated | 11 December 2026 |

A toroidal magnetic field admits a natural particle label \(u=L_z/|\boldsymbol p|\). Large \(|u|\) sends a particle in the toroidal direction and can make it graze material. The radius dependence of this label constrains how well it can protect the original shaped wall. If a hot electron population at the central cylindrical radius is carried to that wall by the label, the specified \(600\ {\rm W/m^2}\) mean operating cap forces its **gate-mean meridional pressure per electron below 0.015 eV**. An isotropic pressure tensor at the 15 keV core temperature supplies at least 30,000 eV to this same two-component measurement and forces over **1.75 TW/m²** of mean wall incidence. The proof permits arbitrary correlation of energy with pitch and arbitrary imbalance of the two directions around the torus. [Exact curved auxiliary population](shaped-wall-curved-angular-transport.md) · [Core and material contract](shaped-wall-protected-pulse-performance.md) · [Lean proofs](../../PlasmaLean/Design/ToroidalMomentumExposure.lean)

## Which trace is measured

Use the physical cylindrical frame. Write \(R_c=N\ell\) for the central cylindrical radius, \(R\) for the local cylindrical radius, \(r=|\boldsymbol p|\) and \(\mu=p_\phi/r\). The symmetry construction uses \(u=R\mu\). In an axisymmetric toroidal magnetic field \(B=C e_\phi/R\) with \(E=0\), \(r\) and \(L_z=Rp_\phi\) are constant during flights and at reflections on an axisymmetric wall. This gives the auxiliary construction its physical meaning. On the original nonaxisymmetric vessel the following test compares two measured spectra and does not assume such a characteristic invariant there.

At one reference core location with \(R=R_c\), take the actual electron momentum law and average it over the remaining momentum angle around \(e_\phi\). This operation preserves number, scalar pressure and the sum of the two meridional diagonal pressures. Write the resulting density as \(F_t(r,u)\), supported on \(|u|\le R_c\) at the reference. Define its virtual continuation on outgoing material momenta by evaluating the same function of \(r,R\mu\) when \(|R\mu|\le R_c\), and zero otherwise. Turbulence, collisions, guiding-field errors and orbit disconnection can all change the real outgoing trace. For a nonnegative material distribution define \(\Delta\) to be its missing incident electron power relative to this template, integrating
\[
 K(v\cdot n)_+\,\big[F_t(r,R\mu)\mathbf1_{|R\mu|\le R_c}-f_{\rm mat}(t,y,\boldsymbol p)\big]_+
\]
over momenta, normalized material area and normalized time on the pulse. One can also use the deficit restricted to the outer band in the proof. The nonnegative power of any extra population increases the actual readout. Both \(\Delta\) and the actual gross power \(\bar Q\) use the material rest frame. [Common-spectrum deficit comparison](shaped-wall-hot-core-thermometry.md)

## Average the true material normals without toroidal parity

Let \(n_\phi=n\cdot e_\phi\) and \(n_m=\sqrt{1-n_\phi^2}\). With \(\eta\) the meridional momentum angle chosen from the local projected material normal, the incident-cosine factor at fixed \(r,u\) is
\[
 \left[(u/R)n_\phi+\sqrt{1-(u/R)^2}\,n_m\cos\eta\right]_+ .
\]
The mean over \(\eta\) of \([a+b\cos\eta]_+\) is at least \(a/2+b/\pi\) for \(b\ge0\). Integrate the signed expression on the half-circle with positive cosine and retain nonnegativity elsewhere. Using \(d^3p=r^2dr\,du\,d\eta/R\) transfers core number with the factor \(R_c/R\). The contribution from \(a/2\) need not be positive at a single wall point.

Select the band \(G=\{y\in W:R(y)\ge R_c+0.49\ell\}\). For each fixed \(u,r\), the integral of \((R_c/R)(u/R)n_\phi\) over \(G\) vanishes. Indeed every smooth vector field \(g(R)e_\phi\) is divergence free in this solid torus, which lies away from the cylindrical axis. Multiply \(R_c u/R^2\) by bounded smooth cutoffs converging pointwise to the band indicator, apply the divergence theorem and pass to the limit. Thus the sign of the toroidal velocity, its size and time-dependence cost nothing in the *total* estimate. Arbitrary nonnegative energy weights may be integrated after this identity.

Use meridional angle \(\theta\) and the actual dimensionless minor-radius range \([0.99966,1.00034]\). The material sector \(\cos\theta\ge1/2\) lies in \(G\). In the reference round geometry it occupies at least \(1/3\) of total area, since its toroidal area factor is \(R_c+\ell\cos\theta\). The actual normalized area density is at least 0.99 times the reference one and \(|n_\phi|\le0.01\) by the measured weak-shape normal comparison. Therefore \(|W|^{-1}\int_G n_m\,dA\ge0.32\). Also \(R_c/R\ge0.99\) since \(N\ge101\). Let \(d\lambda_t\) be the full core number measure on momentum, in physical density units. After averaging in time, indicated by brackets, the preceding bounds give
\[
 \bar Q+\Delta\ge
 \frac{0.32(0.99)}{\pi}
 \left\langle\int K|v|\sqrt{1-(u/R_c)^2}\,d\lambda_t\right\rangle_t .
 \tag{1}
\]
Here \(R\ge R_c\) on \(G\), so using \(R_c\) under the square root weakens the bound in the required direction. \(K\) in (1) is in joules. [Measured weak-shape comparison](shaped-wall-toroidal-normal-coverage.md) · [Actual radius bounds](shaped-wall-protected-core-continuation.md)

## A transverse pressure measurement decides the heat test at every scale

Use the core probability law for each time, put \(s=\boldsymbol p\cdot\boldsymbol v\) in keV, \(w=1-(u/R_c)^2\) and \(y=K/(c r)\) in consistent units, including \(y=0\) at rest. The sum of the two meridional pressures divided by electron number is \(\mathbb E_t[s w]\). As \(0\le w\le1\), \(\sqrt w\ge w\) and \(K|v|=csy\). Take \(n_e(t)\ge10^{20}\ {\rm m^{-3}}\) on the whole pulse. The coefficient in (1), after multiplication by this density, \(c\) and the joules per keV, exceeds \(4.84\times10^{11}\). Consequently
\[
 \bar Q+\Delta\ge 4.84\times10^{11}\left\langle\mathbb E_t[s y w]\right\rangle_t
       \quad{\rm W/m^2}.
\]
To extract this energy-speed moment from pressure use the relativistic supporting line for every \(0\le z\le1\):
\[
 2(1+z^4)\mathbb E_t[syw]\ \ge\
 z(3+z^4)\mathbb E_t[sw]-4Mz^3,\qquad M=m_ec^2\le512\ \mathrm{keV}.
\]
This follows by multiplying the pointwise supporting line by \(w\) before integrating. Replacing \(\mathbb E_t[w]\) by one in the negative rest-energy term preserves its direction. All time means in this estimate are ordinary means over the declared finite gate. [Relativistic support inequality](shaped-wall-electron-accommodation.md)

With \(z=0.000085\), a gate mean \(\langle\mathbb E_t[sw]\rangle_t\ge0.000015\) keV forces \(\bar Q+\Delta>600\ {\rm W/m^2}\). With \(z=0.12\), the isotropic-tensor floor of 30 keV forces \(\bar Q+\Delta>1.75\times10^{12}\ {\rm W/m^2}\). The tensor hypothesis is only required for that last application. A measured lower bound on the sum of the two meridional stress components suffices even if the tensor is anisotropic, has off-diagonal entries, or varies during the pulse. The insensitivity to correlation between \(r\) and \(u\) is essential for spectra built by mixing angular populations at different energies.

## Even strictly toroidal pressure pays a radius cost

On \(G\), the factor \(\sqrt{1-(u/R)^2}\) is also at least \(\sqrt{1-(R_c/R)^2}\), uniformly over all the inherited core pitches. Since \(R/\ell\ge N+0.49\), its product with \(\sqrt{N+1}\) is at least 0.98. For a core electron density of \(10^{20}\ {\rm m^{-3}}\) or greater and scalar pressure temperature at least 15 keV, the radial mass-shell estimate gives \(\int K|v|\,d\lambda_t>4(8\times10^{12})\ {\rm W/m^2}\) for arbitrary angular law. The same geometry now implies
\[
 (\bar Q+\Delta)\sqrt{N+1}>3.16\times10^{12}\ {\rm W/m^2}.
\]
With \(\Delta=0\), satisfying a mean cap of \(600\ {\rm W/m^2}\) would require \(N+1>2.77\times10^{19}\). For example, \(N+1\le10^{10}\) would give more than \(31.6\ {\rm MW/m^2}\). This aspect-ratio estimate allows a core with arbitrarily little meridional pressure. The preceding meridional-moment estimate applies even at arbitrarily large \(N\). Both inequalities are independent of uniform physical dilation at fixed \(N\); they test the transmitted spectrum. A cold edge prepared by a different physical mechanism has its own measurable \(\Delta\). [Core energy-speed moment](shaped-wall-hot-core-thermometry.md)

## Canonical toroidal momentum and a poloidal magnetic flux

More general axisymmetric static magnetic fields with \(E=0\) conserve energy and the canonical toroidal momentum \(R p_\phi+q\psi(R,Z)\), in the vector-potential convention \(\psi=R A_\phi\). Axisymmetric Vlasov equilibrium constructions use these two constants to allow toroidal flow and anisotropic pressure. The rigorous solid-torus stability setting also specifies specular particle reflection and a perfectly conducting material. [Kuiroukidis, Throumoulopoulos and Tasso](https://doi.org/10.1063/1.4928111) · [Nguyen and Strauss](https://doi.org/10.1007/s00205-013-0680-2)

The same material test applies to this larger class of virtual continuations. For a fixed core sample and momentum magnitude \(r>0\), replace the wall mechanical label by \(u_{\rm wall}=u_{\rm core}+\delta\), with \(\delta=q(\psi_c-\psi(R,Z))/r\). For all retained momenta and wall points in \(G\), assume \(|\delta|\le R-R_c\). This is an actual flux-range requirement. For a large flux shift the test can instead use a high-momentum subpopulation whose *own* density and pressure moments are measured. The remaining data in the virtual continuation use the same kinetic energy and the same angular average. In a nonaxisymmetric physical field the comparison only tests the measured outgoing distribution. Merely assigning an auxiliary scalar \(\psi\) gives no orbit conservation law.

With \(\lambda=R_c/R\), write the wall pitch as \(\mu_w=\lambda\mu_c+(1-\lambda)d\), where \(d=\delta/(R-R_c)\) has magnitude at most one. The pitch Jacobian remains \(\lambda\). The signed term cancels on the whole band again because \(g(R,Z)e_\phi\) is divergence free, including for each fixed core \(u,r\). Concavity gives
\[
 1-\mu_w^2 \ge \lambda(1-\mu_c^2).
\]
Thus the right-hand side in (1) loses at most the factor \(\sqrt{0.99}\). The SI coefficient still exceeds \(4.81\times10^{11}\). The same \(0.015\) eV meridional threshold and a \(1.74\ {\rm TW/m^2}\) lower bound for an isotropic core tensor follow. If instead \(|\delta|\le\alpha(R-R_c)\) for a fixed \(0\le\alpha<1\), then \(1-\mu_w^2\ge(1-\alpha)(1-\lambda^2)\). The aspect-ratio heat bound retains the additional factor \(\sqrt{1-\alpha}\). An outgoing spectrum that falls below this shifted template contributes its actual deficit in exactly the same way.

Higher meridional angular harmonics also admit a comparison. Retain the conditional number at each \(r,u\), but let the material's conditional law of \(x=\cos\eta\) vary with wall position. Assume its first moment is zero and its second moment is at least \(\kappa\). Since \(0\le(1+x)/2\le1\), the pointwise lower bound \([a+bx]_+\ge(a+bx)(1+x)/2\) gives a mean of at least \(a/2+\kappa b/2\). The same signed term cancels even when the higher harmonics vary across the wall. At \(\kappa=1/2\) the meridional coefficient retains \(\pi/4\) of the uniform-angle result. This still exceeds \(1.37\ {\rm TW/m^2}\) for the unshifted continuation of an isotropic core pressure tensor. A spatially changing fourth angular harmonic leaves these two conditional moments unchanged. [Observable changes at fixed low angular moments](shaped-wall-curved-angular-transport.md)

## A material measurement that bypasses the symmetry hypothesis

A direct bound applies to any actual material electron spectrum if its measured density stays at least \(10^{20}\ {\rm m^{-3}}\). Assume that the wall returns no more charged kinetic energy to the gas over the measured area and gate than the total charged kinetic energy incident there. Specular reflection satisfies this integrated condition. Write \(z_n=\omega\cdot n\) for the material direction cosine and use \(w=z_n^2\) in the same relativistic supporting line. The quantity \(P_{nn,e}/n_e=\mathbb E[s w]\) is the normal electron kinetic stress per electron. Let \(I\) and \(R_{\rm ret}\) be the mean total one-way incident and returned charged kinetic powers. Then
\[
 2I\ \ge I+R_{\rm ret}
 \ \ge \left\langle n_e \mathbb E[K|v|\,|z_n|]\right\rangle_{W,t}
 \ \ge 10^{20} j c \left\langle\mathbb E[syw]\right\rangle_{W,t},
 \qquad j=1.602176634\times10^{-16}\ {\rm J/keV}.
\]
Here \(|z_n|\ge z_n^2\). Each expectation uses the full *actual* electron law at its sample before taking the normalized area-time mean. Passivity of the total charged return suffices even if different species exchange energy at the material. Count other emitted or externally supplied energy in the return ledger when the material law includes it.

Using \(z=0.00005\) in the supporting line, the \(600\ {\rm W/m^2}\) cap forces the area-time mean \(P_{nn,e}/n_e\) below **0.0051 eV**. Using \(z=0.0855\), a mean normal reading of 15 keV gives gross incidence above **3.08 TW/m²**. These bounds allow unrestricted angular and spatial variation and energy–pitch correlations. They require a measured electron density floor and integrated passivity at the material, and impose no hypothesis about a core-to-wall momentum invariant. In particular a hot scalar trace alone does not give the stated normal reading. [Earlier multi-species normal-stress and material budget](shaped-wall-harmonic-pulse-wall-exclusion.md) · [Weighted support and gross-energy inequalities](../../PlasmaLean/Design/ToroidalMomentumExposure.lean)
