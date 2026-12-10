# A curved toroidal equilibrium with a hot core, a cold wall and an enclosed-current obstruction

| Field | Value |
| --- | --- |
| ID | N-338 |
| Kind | Exact axisymmetric relativistic Vlasov–Maxwell equilibrium and a C1 obstruction |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-337 affine thermal distribution and wall moments, N-328 thermometry, N-323 rigidity bounds, N-305 axisymmetric chamber |
| Dependency requirement | Collisionless nonreacting D/T/e species, a rigid specular wall and the nominal two-temperature data |
| Produces | A Euclidean solid torus with kinetic current and isotropic momentum flux, a 5 T magnetic axis, field below 5.12 T, orbit-excursion estimates and positive enclosed current on every regular meridian |
| Status | The Vlasov construction, geometry and integrals have manuscript proofs. Lean checks the differential Grad–Shafranov equation, torque, excursion, rotation equations, magnetic cap and current arithmetic. |
| Last updated | 11 December 2026 |

A single rotational symmetry suffices to put a continuum of hot populations in a smooth toroidal cavity with a cold outer wall. Force balance and Ampère current come from those same populations. The hot core encloses more than \(2.24\times10^{14}\) A. This auxiliary axisymmetric chamber consequently fails the zero-current version of C1 even though its magnetic surfaces have large rotational transform. The prescribed N-220 markings require a different field. Reacting gain and stability remain open. [Affine kinetic moments](shaped-wall-affine-thermal-current.md) · [Original marked-surface test](shaped-wall-marked-normal-crossings.md)

## A conserved momentum through the major-circle bend

Use cylindrical coordinates \((R,\phi,Z)\) with \(R>0\). Fix \(D=3\times10^7\ {\rm T\,m}\), \(H_0=7/4\), \(p_h=480652.9902\ {\rm Pa}\), \(\mu=\mu_0\), with \(1.256\times10^{-6}\le\mu\le1.257\times10^{-6}\) in SI units. Given \(R_e>0\), put \(H=\psi/(R_eD)\) and prescribe
\[
 B=\nabla\psi\times\nabla\phi+G\nabla\phi,\qquad G=(5\ {\rm T})R_c .
\]
Here \(R_c\) is the major radius. For each species the kinetic energy \(K_s(p)\) and canonical angular momentum \(L_s=Rp_\phi+q_s\psi\) are constants of the relativistic Lorentz flow. In fact \(\dot{(Rp_\phi)}=q_s R(v_ZB_R-v_RB_Z)=-q_s\dot\psi\), with \(v=\nabla_p K_s\). The normal of an axisymmetric wall has zero toroidal component. Specular reflection preserves both \(|p|\) and \(L_s\).

Let \(M_{h,s}\) and \(M_{c,s}\) be the isotropic Jüttner densities of N-337. Set \(e=|q_s|\), \(b_s=\sqrt{(|p|/e)^2+(10^{-6}\ {\rm T\,m})^2}\), \(b_*=0.05\ {\rm T\,m}\), \(\eta=10^{-6}\), \(k=\eta+b_*/D\). The hot reference densities \(n_s^h=n_s^{\rm nom}/(1+k)\) have neutral D/T/e proportions. The temperatures in energy units are \(\Theta_h=15(1+k)\ {\rm keV}\), \(\Theta_c=0.001\ {\rm keV}\). Choose the uniform cold density of each species as \(n_s^h[\eta+(b_*-\langle b_s\rangle_h)/D]\), with expectation in that species' normalized hot law. Take
\[
 f_s=M_{h,s}\left[H+\frac{b_s+Rp_\phi/(q_sR_e)}{D}\right]+M_{c,s}.
\]
Its bracket is \((b_s+L_s/(q_sR_e))/D\), a function of constants of motion. Throughout \(0\le H,\ R\le R_e\), it is strictly positive at all momenta because \(b_s>|p|/e\). Each species solves the stationary Vlasov equation and reflection condition exactly.

Parity gives the common density factor \(n_s=n_s^h(H+k)\), so electric charge density vanishes and \(E=0\) solves Gauss's law. The odd term integrates to zero in all components of \(\int p\otimes v\,f_s\,dp\). The remaining terms are radial in momentum. The laboratory momentum-flux tensor of each species therefore equals \(P_s\,{\rm Id}\), with \(P_s/n_s^h=\Theta_hH+C_s\) and
\[
 C_s=\frac{\langle(p\cdot v)b_s\rangle_h}{3D}
          +\Theta_c\,[\eta+(b_*-\langle b_s\rangle_h)/D]>0.
\]
Use a common energy unit in this identity. The species can have nonzero mean flow. Integration by parts using \(\partial_{p_\phi}M_{h,s}=-v_\phi M_{h,s}/\Theta_h\) gives \(\int p_\phi v_\phi M_{h,s}\,dp=n_s^h\Theta_h\). All dipoles contribute to the electric current with the same sign. In particular
\[
 P=P_{\rm offset}+p_hH,\qquad j=\frac{R p_h}{R_e D}\,e_\phi,\qquad
 p_h=\sum_s n_s^h\Theta_h .
\]
Stationary current has zero divergence and zero normal wall flux. Net kinetic energy and particle fluxes through each magnetic surface vanish by reversal of the normal momentum. [Loadings and moment bounds](shaped-wall-affine-thermal-current.md)

## A polynomial flux with a single enclosing wall

Write \(\delta=0.001\), \(d=(1+\delta)^2-1=0.002001\). Choose
\[
 R_c=\sqrt{\frac{16H_0}{\mu p_h}}\,\frac{(1+\delta)D}{d},\quad
 R_e=(1+\delta)R_c,\quad K=R_e^2-R_c^2=dR_c^2,\quad
 \beta=\frac{\mu p_h}{16R_eD}.
\]
This gives \(\beta K^2=R_eDH_0\). With \(u=R^2-R_c^2,\ v=2RZ\), define
\[
 \psi=R_eDH_0-\beta(u^2+v^2),\qquad
 \Omega=\{R>0,\ u^2+v^2\le K^2\}.
\]
The map \((R,Z)\mapsto(u,v)\) has smooth inverse \(R=\sqrt{R_c^2+u},\ Z=v/(2R)\) on the closed disk since \(K<R_c^2\). Its Jacobian is \(4R^2\). Rotation about the vertical axis gives an embedded compact solid torus. Its only material boundary is \(H=0\). The magnetic axis \(H=H_0\) is an interior circle and each \(0<H<H_0\) is an embedded magnetic torus.

The poloidal components are \(B_R=8\beta RZ,\ B_Z=-4\beta(u+2Z^2)\). Direct differentiation gives
\[
 \Delta^*\psi=\psi_{RR}-\psi_R/R+\psi_{ZZ}=-16\beta R^2,\qquad
 \frac{(\nabla\times B)_\phi}{\mu}=-\frac{\Delta^*\psi}{\mu R}
              =\frac{R p_h}{R_eD}.
\]
The other two curl components vanish because \(G\) is constant. The Clebsch expression gives \(\nabla\cdot B=B\cdot\nabla\psi=0\). Also \(j\times B=(p_h/(R_eD))\nabla\psi=\nabla P\). The stationary bulk Vlasov and Maxwell equations hold with the same distribution and field. Rigid boundary support and the guide are inputs. The linear pressure dependence and constant \(G\) are classical Solov'ev data. [Cerfon and Freidberg, analytic solutions of the Grad–Shafranov equation](https://doi.org/10.1063/1.3328818) · [Earlier polynomial equilibrium](../../PlasmaLean/Design/Solovev.lean)

On \(H\ge1\), \(n_s\ge n_s^{\rm nom}\) and \(P_s/n_s>15\ {\rm keV}\), since \(\Theta_h H-15(H+k)=15k(H-1)\) in keV. The hot-core disk has area fraction \(1-1/H_0=3/7\) in \((u,v)\). Physical volume has weight proportional to \(1/R\) there. The fraction of physical volume inside the hot core exceeds \((3/7)R_{\min}/R_e>0.427\), where \(R_{\min}=\sqrt{R_c^2-K}\). At the outer wall the dipole projection is tangent, with magnitude factor \(R/R_e\le1\). Its term in gross kinetic incidence integrates to zero by reversal of \(p_\phi\). N-337's species pressure temperatures are below **0.035 keV** and the combined gross kinetic incidence is **below 491 W/m²** over the entire wall. [Wall moment estimates](shaped-wall-affine-thermal-current.md)

Conservation of \(L_s\), constant rigidity \(r_p=|p|/e\), and \(R/R_e\le1\) give \(|H(t)-H(0)|\le2r_p/D\). The estimate is independent of reflection count and time interval. Every core launch \(H(0)\ge1\) with \(K_s\le750\) keV has \(r_p<0.22\ {\rm T\,m}\), so its excursion in \(H\) is below \(1.47\times10^{-8}\) and it cannot hit the wall. The estimate applies to collisionless orbits in this field. [Species rigidity at 750 keV](shaped-wall-juttner-pedestal.md)

## Field strength, rotation and current

On axis \(B_\phi=5\ {\rm T}\) and \(B_R=B_Z=0\). The meridional field vector is \(4\beta(v,-u-v^2/(2R^2))\). The disk bound and triangle inequality give
\[
 |B_p|\le 4\beta K\left(1+\frac K{2R_{\min}^2}\right),
 \qquad (4\beta K)^2=\mu p_hH_0,\qquad
 |B_\phi|\le 5/\sqrt{1-d}\ {\rm T}.
\]
Adding the two squared bounds gives **\(|B|<5.12\ {\rm T}\)** throughout. The nominal major radius is about \(1.02\times10^{11}\) m, with outer equatorial minor radius \(R_e-R_c\) about \(1.02\times10^8\) m. At fixed \(p_h,\mu,\delta,H_0\), both radii grow linearly with \(D\), while the hot buffer contribution to the wall moments falls as \(1/D\).

Parameterize a field line by \(x'=B\). At \(\rho=\sqrt{u^2+v^2}>0\), one has \(u'=8\beta Rv,\ v'=-8\beta Ru,\ \phi'=G/R^2\). Thus \(\theta=\arg(u+iv)\) strictly decreases. The physical toroidal angle advances by the same amount in every poloidal circuit at that \(\rho\), giving
\[
 \frac{1}{|\iota(\rho)|}=\frac{G}{16\pi\beta}
 \int_0^{2\pi}\!\frac{d\theta}{(R_c^2+\rho\cos\theta)^{3/2}} .
\]
Integrating this positive density and normalizing by its period supplies a smooth straight poloidal angle with physical \(\phi\) as longitude. It follows that \(|\iota|\ge8\beta R_{\min}^3/G>200\). In the stated SI units the last lower bound equals \(\sqrt{\mu p_hH_0}(1-d)^{3/2}/(2.5d)\).

On the meridional disk bounded by any constructed regular level \(h=H\), the current oriented along \(+e_\phi\) is
\[
 I(h)=\frac{p_h}{4R_eD}\int_{u^2+v^2\le\rho^2}
               \frac{du\,dv}{\sqrt{R_c^2+u}},
 \qquad \rho^2=(H_0-h)\frac{16(R_eD)^2}{\mu p_h}.
\]
Since \(R\le R_e\), \(I(h)\ge 4\pi(H_0-h)D/\mu\). For \(h=1\) this exceeds **\(2.24\times10^{14}\) A**. The sign excludes a zero-current poloidal loop for any embedded cylindrical marking in this chamber. Its constant-\(\phi\) section is a simple closed curve in the chamber's meridional disk. The Jordan domain inside it lies in the disk and has positive area. The continuous toroidal current density is strictly positive throughout, so its signed integral is nonzero in either orientation. The bound at \(h=1\) applies specifically to the macroscopic core section. \(I(h)\to0\) as \(h\uparrow H_0\), which matters if a positive current allowance is chosen. [C1 enclosed current on a torus's own section](../formalization/00-model-contracts.md)

Increasing \(D\) suppresses the hot wall contribution and the orbit excursion, but at fixed hot-core and wall labels the enclosed current grows at least linearly in \(D\). The obstruction uses axisymmetry and a one-signed current. A nonaxisymmetric kinetic equilibrium on the prescribed N-330 liner remains open.

## Lean evidence

`flux_deltaStar` and `toroidal_ampere` identify the actual Grad–Shafranov derivatives with the positive kinetic current. `canonical_momentum_rate`, `orbit_excursion` and `nominal_orbit_confinement` check torque cancellation and the two-time confinement bounds. `meridional_rotation` and `nominal_transform_floor` verify the rotation equations and numerical transform floor. `nominal_field_cap` treats the full normalized disk. `current_floor` and `nominal_core_current` verify the current arithmetic. The distribution integrals, torus embedding, winding quadrature and general meridian argument above remain manuscript results. [Lean module](../../PlasmaLean/Design/AffineThermalTorus.lean)
