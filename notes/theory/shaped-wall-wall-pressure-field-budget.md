# Wall incidence and the field needed to support a hot core

| Field | Value |
|---|---|
| ID | N-293 |
| Kind | Static force-balance test from core pressure and whole-wall incident power |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-253, N-265, N-279, N-285, N-288, N-290 |
| Dependency requirement | A nonnegative scalar plasma pressure with the stated core floor, tangent fields, no independent volume force, and a locally neutral specular D/T/e/fully stripped helium wall trace with semiclassical electron occupancy and the same scalar and normal pressure |
| Produces | Area-averaged pressure, magnetic response and integrated perpendicular-current bounds for any admissible transition |
| Status | The wall moment inequalities, graph determinant, bent multiplier, area conversion, Hilbert stress estimate and SI thresholds are verified in Lean. Identification with the physical wall trace and the weak equilibrium identity are manuscript reductions. |
| Last updated | 10 December 2026 |

A 429 kPa core and a **600 W/m² whole-wall mean gross particle incidence** require a static equilibrium on the N-265 wall to increase its wall RMS field strength or change its interior magnetic field by **more than 19.17 mT** relative to the harmonic guide. With an interior field change of at most 1 mT, the required increase in wall RMS strength exceeds **37.28 mT**. An ordinary area-mean cap of **10 MW/m²** gives the corresponding bounds **11.58 mT** and **22.15 mT**. The field scales, wall-trace law and normalization are specified below. The test makes no measurement of cold-annulus pressure and permits arbitrary plasma currents and transition profiles. [Operating pressure floor](shaped-wall-protected-pulse-performance.md) · [Wall moment law](shaped-wall-fermion-wall-pressure.md) · [Lean module](../../PlasmaLean/Design/WallPressureFieldBudget.lean)

## From incident power to wall pressure

Work in the material rest frame, summing D, T, electrons and fully stripped helium. Let \(p\ge0\) equal both the scalar third-trace particle pressure and the wall-normal particle pressure, and let \(I=\sum_s\int_{v_n>0} K_s v_n f_s\,d^3p\) be **gross incident kinetic power per area**. Specular reflection gives the same distribution for opposite normal momenta at fixed tangential momentum. The thermal energy deposited on a reflecting wall can be much smaller than this \(I\). A measured net heat or cooling power on its own does not supply the gross cap. Electron occupation \(0\le f_e\le g=2/h_{\rm P}^3\) refers to a positive semiclassical density relative to canonical phase volume, equivalently \(d^3p\) in kinetic momentum at fixed position. Local charge neutrality limits total rest mass to \(5.011\times10^{-27}n_e\) kg/m³. Additional heavy ions, neutral matter, a nonneutral sheath, or a wall stress with an independent tangential kinetic component would need their own estimates. The positive occupation density is a model assumption at this trace. [N-290 physical hypotheses and derivation](shaped-wall-fermion-wall-pressure.md) · [Fournais, Lewin and Solovej on semiclassical fermionic limits](https://arxiv.org/abs/1510.01124)

Let \(M=\sum_s\int\gamma_s m_s f_s\,d^3p\) be the full relativistic inertial mass per volume. The electron number dual with trial momentum \(b=m_e v\) and the total kinetic energy bound \(U\le3p\) give

\[
 M\le 5.011\times10^{-27}
 \left[\frac{3\gamma_b p}{m_e v^2}+\frac{8\pi}{15}g(m_ev)^3\right]
   +\frac{3p}{c^2}=A_v+B_vp,\qquad
 \gamma_b=\sqrt{1+(v/c)^2}.
\]

This holds at every \(p\ge0\), even when individual species have very different pressure shares. N-290's positive-moment test for any \(u\ge0\) is \(3up-u^3 M\le8I\). Combining the tests yields a single affine inequality under **any probability average** on the wall, provided the same measure is used for both quantities,

\[
             (3u-u^3 B_v)\bar p-u^3 A_v\le8\bar I.                 \tag{1}
\]

Consequently a highly uneven trace is allowed. The following \(A_v,B_v\) round outward using \(9.109\times10^{-31}\le m_e\le9.11\times10^{-31}\) kg, \(\gamma_b<1.000001\), and the exact SI Planck constant. \(A_v\) has units kg/m³ and \(B_v\) has units kg m⁻³ Pa⁻¹. The electron and moment trials are speeds in m/s.

| \(v\) | \(u\) | \(A_v\) | \(B_v\) | Assumed mean \(I\) | Resulting mean \(p\) |
|---:|---:|---:|---:|---:|---:|
| 165000 | 24 | 0.197 | \(6.07\times10^{-7}\) | 600 W/m² | \(<104.503\) Pa |
| 165000 | 540 | 0.197 | \(6.07\times10^{-7}\) | 10 MW/m² | \(<72\,828\) Pa |
| 21550 | 130 | 0.000436925 | \(3.55371\times10^{-5}\) | 600 W/m² | \(<18.47\) Pa |
| 108950 | 657 | 0.05646074 | \(1.39034\times10^{-6}\) | 10 MW/m² | \(<60\,895\) Pa |

In the improved trials the pressure bounds remain **18.5 Pa** and **61,000 Pa** even after multiplying each power cap by 1.001. These are sufficient bounds. Optimizing a class of trial speeds would not establish the exact minimum for all physical mixtures.

## The whole shaped wall as a force measurement

Use cross-section polar coordinates \((r,\theta)\), \(s=R\phi\), \(x=r\cos\theta\), \(y=r\sin\theta\), and \(h=1+x/R\). The wall is \(r=w(\theta,s)\) with \(0.99966\ell\le w\le1.00034\ell\) and \(R=N\ell,\ N\ge2^{45}\). In the interior set \(X=r e_r/(2h)\). It is smooth through \(r=0\) because \(r e_r=x e_\rho+y e_z\). The physical volume density is \(hr\,dr\,d\theta\,ds\) and \(\operatorname{div}X=1/h\). The outward boundary weight and its normalization are exactly

\[
 X\cdot n\,dS=\tfrac12 w^2\,d\theta\,ds,\qquad
 W=\int_\Omega\operatorname{div}X\,dV=\int_{\partial\Omega}X\cdot n\,dS
    =\int\tfrac12 w^2\,d\theta\,ds .
\]

Indeed the wall tangents have transverse-polar and toroidal components \((w_\theta,w,0)\) and \((w_s,0,h)\). The magnitude of their scalar triple product with \(X\) is \(w^2/2\); outward orientation selects the positive sign. Equivalently one contracts the volume density by \(X\) and pulls it back to the graph. The interior pressure measure reduces to \(r\,dr\,d\theta\,ds/W\). At wall and in the weighted volume the pressure measures each have total mass one. Write \(p_w,p_i\) for their respective pressure means. Since \((0.60/1.00034)^2>0.359\), nonnegative pressure in the entire vessel and \(p\ge429000\) Pa on \(r\le0.60\ell\) imply **\(p_i\ge154011\) Pa**. Nothing else about the intervening pressure is required. [Certified N-265 wall and modal support](shaped-wall-electrostatic-sheath.md)

For a conventional whole-wall area measurement use
\[
 dS=J\,d\theta\,ds,\quad
 J=wh\sqrt{1+(w_\theta/w)^2+(w_s/h)^2}.
\]
Its probability measure, relative to the virial wall measure \(\omega=X\cdot n\,dS/W\), has density \(k/\int k\,d\omega\) with \(k=J/w^2\). There is an explicit bound in the certified N-265 amplitude range. Its Fourier amplitudes have total modulus below 0.00034 in minor-radius units, with poloidal frequency at most 4 and cell axial frequency at most 52. Thus \(|w_\theta|/\ell\le0.00136\) and \(|w_s|\le0.01768\). The bend gives \(0.9999999\le h\le1.0000001\). Substitution bounds \(0.99965\le \ell k\le1.001(0.99965)\). For any nonnegative \(I\),
\[
                \int I\,d\omega \le 1.001\,A^{-1}\int I\,dS .
\]
A pointwise cap applies directly with factor one. A monitor covering only part of the wall needs coverage information or bounds on its complement. The density comparison above explains the conservative slack carried into every field threshold.

## What the wall and interior fields must do

Let \(H\) be the vacuum harmonic guide on the same vessel. A candidate static scalar-pressure field \(B\) and \(H\) are each tangent to its wall; use their **inner** traces. Assume exact interior static force balance with no independent mechanical, electrostatic or anisotropic body stress. Piecewise states qualify when their stress jumps balance in the weak formulation. Integrating \(\mathrm{div}[(p+|B|^2/(2\mu_0))I-B\otimes B/\mu_0]=0\) against \(X\) and subtracting the vacuum identity gives

\[
 2\mu_0(p_i-p_w)=\|B\|_w^2-\|H\|_w^2-(q_B-q_H),\qquad
 q_F=\frac1W\int_\Omega F\cdot QF\,dV,\quad
 Q=(\operatorname{div}X)I-2\operatorname{sym}\nabla X .          \tag{2}
\]

Here \(\|F\|_w^2=\int|F|^2\,d\omega\), while \(\|F\|_i^2=W^{-1}\int |F|^2\,dV\). The interior **magnetic** weight is \(dV/W\), with total mass \(V/W=\langle h\rangle_{\operatorname{div}X\,dV/W}\); it need not equal one. The quoted 5.01 T guide ceiling means \(\|H\|_i,\|H\|_w\le5.01\) T in precisely these norms. To convert an ordinary volume RMS multiply by \(\sqrt{V/W}\). This factor is within \(10^{-12}\) of one in the stated geometry.

There is a simple exact expression for \(Q\). Write it in the orthonormal cylindrical frame \((e_\rho,e_z,e_\phi)\). Cross-section differentiation of \(X=(x e_\rho+y e_z)/(2h)\) contributes the derivative of \(h\) in the \(e_\rho\) direction; the azimuthal frame derivative contributes \(x/(2Rh^2)e_\phi\). The result is
\[
 Q=\frac1{h^2}
 \begin{pmatrix}x/R&y/(2R)&0\\y/(2R)&0&0\\0&0&1\end{pmatrix}.
\]
The two transverse eigenvalues before division by \(h^2\) are \((x\pm r)/(2R)\). Hence \(\|Q\|_{\rm op}=1/h^2\le1.000001\), and the transverse block has norm \(\le r/(Rh^2)<10^{-12}\). In a straight tube only the longitudinal field contributes to this multiplier.

Let \(d=\|B-H\|_i\) and \(a=(\|B\|_w-\|H\|_w)_+\). Cauchy–Schwarz gives \(|q_B-q_H|\le1.000001(2\|H\|_i d+d^2)\). Expanding the wall squares in (2) yields the necessary magnetic budget

\[
 2\mu_0(154011-p_w)\le (10.02a+a^2)+1.000001(10.02d+d^2).
\]

Use \(\mu_0\ge1.25\times10^{-6}\) H/m. The resulting alternatives apply to the rms **strength increase** at the wall, a stronger measurement than a change in direction of the wall field.

| Gross kinetic incidence cap, ordinary area mean | Virial wall mean pressure | Required wall strength increase or bulk vector change | Required wall strength increase if \(d\le1\) mT |
|---|---:|---:|---:|
| 600 W/m² | \(<18.5\) Pa | \(>19.17\) mT in at least one | \(>37.28\) mT |
| 10 MW/m² | \(<61.0\) kPa | \(>11.58\) mT in at least one | \(>22.15\) mT |

The 1 mT cap in the last column applies to the field being tested as an equilibrium. If it holds only for a reference pulse \(B_{\rm p}\), use \(d\le\|B-B_{\rm p}\|_i+1\) mT. The N-275 dilute protected edge has gross incidence below 600 W/m² in its collision model. The dense N-279 edge instead has 817–818 GW/m². The second branch cannot be assigned either table cap from its perfect specular *net* wall load. A proposed replacement may use the table if its actual gross incidence is measured or bounded. [Signed transport and gross incidence on both branches](shaped-wall-slow-profile-transport.md) · [Interior-only field comparison requiring a measured cold-annulus pressure](shaped-wall-burn-equilibrium-distance.md)

There is also a pressure-current implication. A continuous pressure trace has some wall point strictly below the tabulated pressure ceiling. On any connecting path from the 429 kPa core to such a point, smooth static balance and \(|B|\le5.2\) T require \(|\Delta p|\le5.2\int |J_\perp|\,dl\). The respective line integrals exceed **82.4 kA/m** and **70.7 kA/m**. These are integrated perpendicular current densities. Currents of opposite signs can cancel in a net toroidal-current measurement. A sheet requires its separate stress jump and current accounting. [Equilibrium path identity](shaped-wall-isobaric-causal-burn.md)

## A separate test when the whole-vessel toroidal flux is measured

The preceding table uses neither a retained flux nor a global upper bound on \(\|B\|_i\). A whole-vessel flux measurement can replace the small-interior-change condition. Put \(F=|2\pi \rho_{\min}\Phi/V|\), with \(\rho_{\min}\) the minimum laboratory cylindrical radius of the vessel and \(\Phi\) its signed meridional-cut flux. For any divergence-free tangent \(B\), N-253 gives \(V^{-1}\int B_\phi^2\,dV\ge F^2\). Assume now \(F\ge4.999\) T and \(\|B\|_i\le10\) T. From the exact \(Q\) and \(h_{\min}\le V/W\le h_{\max}\),

\[
 q_B\ge(h_{\min}/h_{\max}^2)F^2-10^{-12}\|B\|_i^2
      \ge0.999999F^2-10^{-10}\ {\rm T}^2,\qquad
 q_H\le1.000001(5.01\,{\rm T})^2 .
\]

Thus the maximum adverse interior contribution \(q_H-q_B\) is **below 0.11015 T²** even for an equilibrium whose field has changed substantially. Inserting this in (2) forces \(\|B\|_w-\|H\|_w>27.35\) mT at 600 W/m², and **\(>12.19\) mT** at 10 MW/m². With an independently measured guide wall RMS of at least 4.999 T, for example, these give absolute wall-field floors above 5.02635 T and 5.01119 T. These are one-sided interior magnetic traces; an instrument outside a current-carrying wall needs a transfer relation. [Whole-vessel cut identity and its Cauchy–Schwarz certificate](shaped-wall-transverse-virial.md)

The argument tests a static scalar equilibrium consistent with data from one state. A dynamical pulse can balance its stress through changing momentum, and a sheath or material membrane can supply extra stress. These effects require the corresponding terms in the momentum balance. The thresholds apply at every geometric dilation retaining the stated core fraction and wall envelope.
