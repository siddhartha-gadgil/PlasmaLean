# How long can the compensated cold current carry a static magnetic helix?

| Field | Value |
|---|---|
| ID | N-311 |
| Kind | Finite-time kinetic obstruction and three-dimensional current test |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-275 for the common-rate collision model, N-309 for the cold current equation, N-310 for the compensated pressure-tensor preparation |
| Produces | Upper bounds of 50.4 ps for arbitrary cold angular populations and 25.2 ps for the pressure-isotropic launch in the specified static slab, plus an approximate-current test and a tensor test for a curved mantle |
| Status | The kinetic projections, symmetry reduction and curved-domain differential identities are manuscript arguments. Lean proves the pointwise and integrated inequalities, time limits, drive-error implication, and transverse tensor inverse. |
| Last updated | 11 December 2026 |

Even a preparation that cancels the initial current derivative cannot sustain the 5 T static helix with this dilute 100 eV gas. In the periodic slab a putative static interval must last less than **50.4 picoseconds** for any angular spectrum with the stated energy and current, provided the electric field vanishes. The upper bound becomes **25.2 picoseconds for any preparation with initially isotropic total pressure** under the same hypotheses. The [explicit balanced launch](shaped-wall-cold-quadrupole-carriers.md) already departs at fourth order arbitrarily close to ignition. Its symmetries force the needed electric condition if the magnetic field stays static. The time bound additionally covers preparations that might cancel this and higher derivatives. These are limits on exact field maintenance in the periodic test geometry. [Lean results](../../PlasmaLean/Design/ColdCurrentResidence.lean)

## Current and pressure in different angular moments

Take smooth periodic 1D3V data (one position and three momentum coordinates), or transverse-independent data on a flat periodic box. Write \(n=e_z\), \(b=(\cos kz,\sin kz,0)\), \(a=(-\sin kz,\cos kz,0)\), with \(0<|k|\le2\,10^{-7}\ {\rm m^{-1}}\) and \(kL\in2\pi\mathbb Z\). Let \(H=B_*b,\ B_*=5\,\mathrm T\). The signed wave number may be negative. Use locally neutral massive deuterons and electrons with common relaxation rate \(\nu=1\,{\rm s^{-1}}\), a common-boost target preserving the local total kinetic energy and momentum, and no reactions, injected matter or other sources. Angle brackets denote volume means, with an additional sum and integration over momentum on particle observables. This is the laboratory collision operator used in the project. Full pressure-tensor evolution under gyromotion is established kinetic theory. The energy estimate here uses the microscopic moments directly and retains all higher harmonics. [Collision model](shaped-wall-causal-burn.md) · [Del Sarto, Pegoraro and Califano on the full pressure tensor](https://doi.org/10.1103/PhysRevE.93.053203)

With \(B=H,\ E=0\), Ampère gives \(j_b=\langle b\cdot J\rangle=-kB_*/\mu\). Define \(A_{az}=\sum_s q_s\langle v_a v_z f_s\rangle\) and \(D=\sum_s\langle(p_zv_z-p_av_a)f_s\rangle\), with particle weights written explicitly. These are respectively a charge-weighted second **velocity** moment and a difference of ordinary laboratory pressure components in Pa. The common-boost target has zero charge current by local neutrality. Project the velocity-current equation onto \(b\); its Lorentz term is perpendicular to \(b\) and \(\partial_z b=ka\). Periodic integration gives
\[
 j_b'=k A_{az}-\nu j_b .
\]
Thus any maintained helix requires \(A_{az}=-\nu B_*/\mu\) at every time. The \(k=0\) guide carries no Ampère current and is excluded from this division.

Under the magnetic part of the force, \(\dot p_a=q_s B_*v_z,\ \dot p_z=-q_s B_*v_a\) and \(\gamma m_s\) stays fixed. Its contribution to \(D'\) is exactly \(-4 B_* A_{az}\). The moving basis contributes a streaming term since \(\partial_z a=-kb\). Integrating the kinetic equation gives
\[
 D'=\frac{4\nu B_*^2}{\mu}
       +2k\sum_s\langle p_a v_b v_z f_s\rangle+\nu(D_G-D).
\]
The target has pressure difference \(D_G\). Let \(U\) be total charged kinetic energy per cubic metre. It is conserved under these periodic, electric-free hypotheses. For each particle, \(p\cdot v=K(1+1/\gamma)\le2K\), and \(|2p_av_bv_z|\le c\,p\cdot v\). The same energy bound applies to the matched target. Hence
\[
 |D|,|D_G|\le2U,\qquad
 D'\ge 4\nu B_*^2/\mu-(2|k|c+4\nu)U.
\]
The two nominal species have \(n_s=10^{13}\ {\rm m^{-3}}\), \(\theta=0.1\,\mathrm{keV}\), and radial Jüttner marginals; the loose bound \(\langle K_s\rangle\le3\theta\) gives \(U<0.001\ {\rm J/m^3}\), also after the N-310 angular adjustments. More generally the measured energy cap suffices. With \(0<\mu\le1.257\,10^{-6}\ {\rm H/m}\), the rate exceeds \(7.95\,10^7\ {\rm Pa/s}\). The entire allowed rise in \(D\) is at most 0.004 Pa, or 0.002 Pa if \(D(0)=0\). Division gives the two asserted time limits. The argument tests any maintained interval on which these data hold. Repeated cancellation of more initial derivatives cannot enlarge that interval.

For an unrestricted preparation this time bound assumes \(E=0\) throughout the tested interval. For N-310's specific data the condition follows conditionally from static \(B\). In the transverse-independent equations the initial particle densities and fields are invariant under translation of \(z\) by \(s\) combined with rotation of all vector and momentum components by \(ks\). They are also invariant under \((z,p)\mapsto(-z,\operatorname{diag}(1,-1,-1)p)\), with the same proper rotation on the fields. Smooth uniqueness propagates both symmetries. This uses the reduced equations and requires no continuous rotation symmetry of a transverse lattice. If \(B\) is static, Faraday gives \(\partial_z E_x=\partial_z E_y=0\); the rotating translation makes these constant transverse components zero. It also makes \(E_z\) independent of \(z\), and the half-turn then forces \(E_z=0\). More general driving, collision operators, sources, and nonsymmetric electric responses have distinct budgets.

## A test for approximate maintenance

For an evolving field keep the fixed test directions and reference amplitude. Write
\[
 j_b'=k A_{az}-\nu j_b+F,\qquad D'=-4B_*A_{az}+G .
\]
Here \(F\) includes the actual electric and off-reference magnetic terms; \(G\) also includes streaming, relaxation and departures of the electromagnetic pressure drive from the reference formula. Eliminating \(A_{az}\) gives
\[
 (D+4B_* j_b/k)'=-4\nu B_* j_b/k+G+4B_*F/k .
\]
This permits a finite measurement with errors. Let \(j_*=-kB_*/\mu\), impose \(j_b(0)=j_*\), and test \(|j_b(t)-j_*|\le\eta |j_*|\) throughout the 1.5 s gate. Assume the kinetic energy cap throughout and an adverse integrated drive \(-\int_0^{1.5}(G+4B_*F/k)\,dt\le1.5\ {\rm Pa}\). These inputs allow \(B\) and \(E\) to evolve. With \(S=4B_*^2/\mu\ge7.9\,10^7\ {\rm Pa}\), the storage increase of the combined observable is at most \(0.004+S\eta\) Pa and the required drive is at least \(1.5S(1-\eta)\) Pa before the residual correction. Thus **\(\eta>0.59\)**. The residual is a physical input on the same interval; the result is a conditional limit on the measured conduction-current error. Maxwell's displacement current precludes identifying it directly with a fractional magnetic-field error.

## A test for the curved mantle

Let \(J=\operatorname{curl}B/\mu\) be a prescribed time-independent force-free current on a fixed smooth three-dimensional region, with static \(B\), \(E=0\) and the same locally neutral relaxation. Use volume means, including for the normalization of surface integrals. Write \(S=\operatorname{sym}\nabla J\), \(A=\sum_s q_s\int v\otimes v f_s\,dp\), and \(F_J=V^{-1}\int_{\partial D}J\cdot A n\,dA\). The current equation gives \(\overline{A:S}=\nu\overline{|J|^2}+F_J\). Choose a smooth symmetric tensor \(L(x)\), and define \(C_Bw=w\times B,\ {\cal G}_B L=LC_B-C_BL\). On \(P_L=\sum_s\overline{\int p\cdot L v f_s\,dp}\) the microscopic Lorentz action is exactly \(\overline{A:{\cal G}_B L}\). Put \(R=S-{\cal G}_B L\). If \(F_L\) denotes the outward kinetic flux of that same observable, its evolution is
\[
 P_L'=\nu\overline{|J|^2}+F_J-\overline{A:R}-F_L
     +\sum_s\overline{\int p\cdot(\nabla_v L)v f_s\,dp}
     +\nu(P_L^G-P_L).
\]
Here \(\nabla_v L\) means the **spatial** directional derivative in direction \(v\). Suppose the total magnitude of the first three correction terms \(F_J,\overline{A:R},F_L\) is bounded by \(e\); actual signed bounds can be sharper. Put \(L_0=\sup\|L\|_{\rm op},\ L_1=\sup_{|u|=1}\|\nabla_u L\|_{\rm op}\). If \(U\) bounds kinetic energy per unit volume throughout, the tensor storage is at most \(2UL_0\), streaming at most \(2cUL_1\), and relaxation at most \(4\nu U L_0\). Consequently
\[
 T\big(\nu\overline{|J|^2}-e-2cUL_1-4\nu U L_0\big)\le4U L_0 .
\]
An actual boundary crossed by particles must supply its signed flux or a bound. A specular wall with \(J\) tangent and \(Ln\) parallel to \(n\) gives zero for both surface terms by reflection.

At \(B\ne0\) the linear map \({\cal G}_B\) has an explicit inverse on the symmetric tensors with zero trace and zero field-parallel diagonal. In an orthonormal frame with \(B\) in the third direction, write such a tensor as \(((s,t,u),(t,-s,v),(u,v,0))\). The independent components of \(L\) are \(L_{11}=-L_{22}=t/(2|B|), L_{12}=-s/(2|B|),L_{13}=v/|B|,L_{23}=-u/|B|,L_{33}=0\). The choice perpendicular to the rotation-invariant kernel is intrinsic, so smooth local frames give one smooth tensor wherever \(B\) stays nonzero. The trace of \(S\) vanishes by Ampère; its field-parallel diagonal is the longitudinal derivative of the signed current strength. The unrepresentable part is retained in \(R\). A mantle with constant strength along field lines can therefore remove this part when its force-free factor is also constant along those lines. The slab number above cannot be used for the actual shaped-wall gap without its current, geometry, energy and boundary readings. [Cold mantle hypotheses on the original vessel](shaped-wall-cold-mantle-current.md)
