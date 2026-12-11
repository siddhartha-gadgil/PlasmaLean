# Normal momentum required by the dense cold belt on the shaped vessel

| Field | Value |
| --- | --- |
| ID | N-398 |
| Kind | Finite-flight comparison and finite-time momentum obstruction on a curved material wall |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 harmonic guide, N-275 physical kinetic sources, N-362 regular specular flights, N-392 dense cold belt, N-393 shaped-wall flight comparison, N-394 flat section stress, N-395 pressure interpolation |
| Requires | A sufficiently weak shaped member with 4.9–5.1 T surface guide strength, sufficiently large finite dilation, zero electric field, the maintained physical material trace specified below, positive characteristic electron transport with the stated survival, local neutrality, the N-392 spin ceiling, bulk scalar pressure at most 1.4 MPa and the physical charged momentum equation. |
| Produces | On the shaped wall the measured belt cannot persist under zero normal force for 0.32 s beyond its first 8 ps. On a 1.5 s gate it requires over \(1.4\times10^{-4}\) Pa s of inward impulse per unit material area in the first 1.7 nm, already 10 fs before the gate ends. |
| Status | The characteristic continuity, physical trace and collar-test reductions are manuscript proofs. The N-394 rational integral certificate and six local Lean declarations verify the scalar bounds for transport, curvature, stored momentum and the two consequences. |
| Last updated | 11 December 2026 |

The N-395 pressure history can be matched at each instant by changing the weights of the N-392 cold populations and rare pressure-carrying shells. Suppose these spectra occur as physical traces on the same shaped vessel throughout the pulse. Their wall-crossing electrons cause more inward momentum to leave a nanometre-scale layer through its gas-side face than enters through the material. On the current-free harmonic guide this exhausts the layer's momentum capacity in **less than 0.32 s after the first 8 ps** for collisionless or locally charged-momentum-conserving kinetics. Hidden interior particles may have arbitrary distributions subject to the stated occupation, neutrality and total pressure. For reacting kinetics the same comparison puts a quantitative lower bound on the signed force that the charged reaction products must supply. [Time-dependent pressure matching](shaped-wall-core-pressure-window.md) · [Flat normal-stress comparison](shaped-wall-canonical-belt.md)

## Transport from the prescribed wall trace

Fix a smooth N-220 member with nonvanishing tangent guide and wall strength in \([4.9,5.1]\) T. Uniform dilation by \(D\) scales its lengths and preserves the magnitude profile in material coordinates. On each fixed physical neighborhood the field derivatives and principal curvatures are \(O(D^{-1})\). Denote the material by \(W\), its area by \(A\), the inward signed distance by \(s\), nearest projection by \(\pi\) and \(\nabla s\) by \(w\). Use the local depth
\[
 h(y)=0.3r_0/(e|B(y)|),\qquad y\in W .
\]
It is approximately 1.60–1.67 nm. This choice gives the same dimensionless section \(d=0.3\) in every locally frozen guide. Dilation makes \(\|\nabla(h\circ\pi)\|\) arbitrarily small. Sufficiently weak members have the indicated surface-strength range by the unit-strength limit. No explicit sufficient dilation is presently certified. [Surface field and local weak-member limit](shaped-wall-dense-belt-evolution.md)

Use N-394's \(r_0,\tilde g,U=4\pi\tilde g r_0^5/m_e>0.143\ {\rm Pa}\), with electron count \(4.4\times 10^{22}\ {\rm m^{-3}}\). In the frozen planar calculation take momenta *at the section* whose backward trajectory meets the material in the strict interior of the N-392 cold fill, whose radius is below \(16r_0\), and with transverse normal momentum at the material and section. All removed boundaries have zero momentum volume: they are level sets of piecewise algebraic momentum functions, or grazing sets. The inverse orbit formula of N-394 shows that the corresponding section stress integral with unit occupation \(\tilde g\), with the relativistic denominator temporarily set to one, is above \(0.15453215U\). By inner regularity select a single compact subset with integral above \(0.154U\). It is specified in the local orthonormal frame of the wall normal and tangent guide and scales to all the displayed frozen strengths. The density at the material after positive mollification and count retuning can exceed \(0.999\tilde g\) on an open neighborhood of its compact set of footpoint momenta. Fix the mollification sufficiently close also for the N-394 total wall normal stress bound \(0.1517U\).

Choose each pressure shell sufficiently energetic that the common lower bound on its species' **cold** mixing weight is \(0.999\) over N-395's whole pressure range. The affine interpolation in N-395 permits that choice since the upper target is finite. Keep its compact angular support and wall normal stress reserve. Arbitrary time dependence of those weights is allowed. More generally, time- and surface-dependent shapes work whenever their material electron density dominates the same rotated cold lower bound on the tested patch and their total material normal stress stays below \(0.1517U\). Merely prescribing pressure and three thermometers does not impose these trace conditions. [Cold density and shell construction](shaped-wall-gyrophase-density.md)

Every selected reference orbit has a first backward material hit in less than 8 ps, even at 4.9 T: a full gyroperiod is at most \(2\pi(1.001)m_e/(e\,4.9\,{\rm T})<8\) ps. The endpoint and hit stay transverse on the compact subset, and the interior of the connecting arc stays away from the material outside a short terminal interval. Starting at any actual point of the form \(y+s w(y)\), with \(|s-h(y)|\le\epsilon\) and using the same endpoint momenta in the frame at \(y\), gives the same strict tests at its actual first hit for a sufficiently small fixed \(\epsilon>0\) and all sufficiently large \(D\). Indeed convergence on the fixed neighborhood follows by the Lorentz ODE, the implicit-function theorem at the transverse first hit and compactness in the endpoint data and field-strength interval. The local normal at the hit and that used to rotate the wall spectrum converge as well. Use \(\epsilon\) small enough that \(h+\epsilon<1.7\) nm. The comparison involves one free flight. It requires the prescribed guide along that flight, potentially beyond the thin layer on which the momentum balance is tested.

At times after 8 ps the physical section electrons have therefore seen the prescribed material law. For collisionless transport they retain its density. For positive gains allow an integrated loss on each of the selected electron paths small enough that the unscattered survival is \(\ge0.999\), for example a BGK optical depth \(\le0.001\). A unit rate over 8 ps meets this bound. The target readout at a retarded time is bounded by the same positive cold lower envelope. The minimum normalized section normal stress is then
\[
 \Pi_{ww}/U\ \ge\ 0.154(0.999)^3/1.001\ >0.153 .
\]
The three factors account for smoothing, cold number fraction and in-flight survival. The denominator bounds \(\gamma\) on this cold subset. In section coordinates the stress integrand uses the actual section momentum and the actual \(w(y)\). No estimate for the normal stress of wall-invisible particles has been subtracted. Regular transverse flight coordinates carry null sets of wall-time and crossing measure to null sets of bulk phase-time measure. Consequently the comparison suffices almost everywhere in the entire thin band of sections, including for physical characteristic mild histories. No initial extension of the cold belt into the gas is assumed. [Shaped-wall characteristic measure](shaped-wall-characteristic-aperture.md) · [Arlotti, Banasiak and Lods on characteristic traces](https://arxiv.org/abs/math/0610808)

## Normal momentum in the whole curved layer

Let \(\chi_0\) be smooth, nonincreasing, equal to one on \((-\infty,0]\) and zero on \([\epsilon,\infty)\). Define \(\chi=\chi_0(s-h\circ\pi)\), \(X=\chi w\), and extend by zero beyond the layer. In particular \(0\le\chi\le1\), its support lies at \(s<1.7\) nm up to a null boundary, and \(X=w\) on \(W\). Write \(g\) for total charged particle momentum density and \(\Pi=\sum_s\int p\otimes v_s f_s\,d^3p\). This positive symmetric tensor has trace \(3P\) because the scalar pressure here uses the raw momentum flux. Let \(F=\rho E+j\times B+F_{\rm src}\) be the total charged body force, including the first momentum moment of local sources. The physical momentum law is \(\partial_t g+\operatorname{div}\Pi=F\), with the actual specular particle flux at the material. The scalar paired momentum \(G=A^{-1}\int X\cdot g\,dx\) satisfies
\[
 G'=\frac1A\int_W\Pi_{ww}^{\rm wall}\,dA+
 \frac1A\int\left\{
 \chi\,\Pi:\nabla^2s+
 \chi'_0\,w\cdot\Pi\big(w-\nabla(h\circ\pi)\big)+\chi F\cdot w
 \right\}dx .                                                     \tag{1}
\]
The outward unit normal of the plasma at the material is \(-w\), which fixes the positive wall sign. The derivative \(\chi'_0\) integrates to \(-1\) along each normal. Using a band of sections permits ordinary volume testing instead of choosing an interior stress trace. For characteristic solutions the boundary term follows by performing the regular weak transport identity with a radial momentum cutoff before integration. With \(E=0\) the magnetic force preserves the momentum radius. The finite number, energy and momentum bounds justify removal of this cutoff in the collisionless case by dominated convergence. For local sources use the physical weak law with integrable first source moments. [Physical kinetic equations and sources](shaped-wall-causal-burn.md)

In tubular coordinates \(dx=J(y,s)\,dA_y ds\), \(J=(1-s\kappa_1)(1-s\kappa_2)\) in the corresponding curvature convention. On the whole layer take \(0.999\le J\le1.001\) by dilation. The good term in (1) then removes at least \(0.999\cdot0.153U\) Pa and the complete material supplies at most \(0.1517U\) Pa. Write \(\kappa=\|\nabla^2s\|_{\rm op,\infty}\) and \(\beta=\|\nabla(h\circ\pi)\|_\infty\) on the tube. For positive \(\Pi\), \(|\Pi:\nabla^2s|\le3P\kappa\) by its orthonormal eigenbasis, and \(|w\cdot\Pi\nabla(h\circ\pi)|\le3P\beta\). These inequalities control the full tensor, including the large tangential pressure. The combined adverse curvature and tilt terms per wall area are therefore at most
\[
 1.001(4.2\times10^6\ {\rm Pa})[(1.7\times10^{-9}\ {\rm m})\kappa+\beta].
\]
Choose the finite dilation so this is below \(0.00004\) Pa at the same time as the orbit and area estimates. Since \((0.999\cdot0.153-0.1517)0.143-0.00004>0.00012\), (1) gives
\[
 G'(t)\le -0.00012\ {\rm Pa}+\frac1A\int \chi F\cdot w\,dx
\]
in the time-integrated weak formulation.

## Finite gate and signed source requirement

Under local charge neutrality, the D/T/e/fully stripped helium composition, the electron spin ceiling and \(P\le1.4\) MPa throughout the layer, N-394's cutoff and Cauchy–Schwarz give \(|g|<11000\ {\rm kg/(m^2s)}\). It follows that any possible decrease in \(G\) is at most \(2\cdot11000\cdot1.001\cdot1.7\times10^{-9}\ {\rm Pa\,s}\). With \(E=0,\ j=0\) and zero projected source the layer can sustain the excess stress for less than \(0.32\) s beyond the initial 8 ps. The same conclusion applies if the integrated projected source is nonpositive. Forces and reactions outside the momentum test can affect the plasma, but all the positive crossing estimates require along their electron paths is the declared survival bound.

Take any prefix endpoint \(T'\) from \(1.5\ {\rm s}-10\ {\rm fs}\) through \(1.5\ {\rm s}\). A history maintaining this physical wall law must obey
\[
 \frac1A\int_{8\,{\rm ps}}^{T'}\!\int \chi F\cdot\nabla s\,dx\,dt
 \ \ge 0.00012\,(T'-8\,{\rm ps})-
       2\cdot11000\cdot1.001\cdot1.7\times10^{-9}
 \ >\mathbf{0.00014}\ {\rm Pa\,s} ,
\]
with times in seconds in the numerical expression. This is an **inward** signed impulse. For a current-free, electric-field-free history with momentum-conserving BGK and only the specified D–T channel, conservation at each reaction gives charged source momentum equal to minus the outgoing neutron momentum. Such a history therefore requires a net **outward** neutron birth impulse with this weight in the same layer. The inequality quantifies the contribution that must be tested in a reacting pulse. It does not infer zero reaction recoil from a vanishing electric current. The strength band, large-dilation assumption, and measured spectrum distinguish the claim from a universal exclusion based on heat and temperature readouts alone. [Lean scalar bounds](../../PlasmaLean/Design/CurvedBeltMomentum.lean)
