# Can a time-dependent magnetic pressure layer close its electric drive cycle?

| Field | Value |
| --- | --- |
| ID | N-445 |
| Kind | Finite-time Maxwell and kinetic momentum identities on the actual pressure-bearing vessel |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220 shaped PEC vessel, N-274 magnetic stress probe, N-275 physical kinetic and Maxwell equations, N-297 changing magnetic stresses, N-309 cold current response, N-430 pressure-work test, N-433 protected core, N-437 hot operating curve |
| Requires | One smooth Maxwell–kinetic history with exact scalar C4, a fixed conducting boundary, and the measured terms specified for each conclusion. The main toroidal bound permits arbitrary evolving volume charge and magnetic current. |
| Produces | A shape-dependent budget for an inductive toroidal electric field, a mean-space-charge requirement for a general closed electromagnetic cycle, and an exclusion of nonlinear one-profile and finite-time-polynomial magnetic drives under the stated mechanical closure. |
| Status | Maxwell stress subtraction, physical momentum balance, boundary terms, temporal interpolation and the Hodge and virial arguments are manuscript proofs. Lean checks the component and integral estimates, cycle variance and charge bounds, top polynomial minor, susceptibility and numerical prices. |
| Last updated | 11 December 2026 |

A smooth exterior field can depart from the original harmonic guide while both original magnetic marks remain protected. If that field really balances the charged scalar pressure, the gas and its electric field satisfy an additional momentum equation in which the magnetic force cancels. On the actual weak torus this places a **\(1.5\times10^{-14}\)** upper bound on the fraction of integrated electric energy in the toroidal direction for a closed drive with zero mechanical momentum residual. A pulse with an open endpoint, an anisotropic gas or charged nuclear recoil has a measurable alternative in the same identity. A second test excludes a fully cyclic inductive field in a mechanically compensated gas whose charge averages to zero at each position and whose normal electric field is constant in time at the material. A nonvanishing tangent wall magnetic field supplies that boundary condition. [Lean proofs](../../PlasmaLean/Design/DynamicPressureSupport.lean) · [Pressure-bearing magnetic preloads](shaped-wall-magnetic-pressure-production.md)

## Cancel the actual magnetic force

Use physical Euclidean volume on the fixed shaped solid torus \(\Omega\), outward wall normal \(n\), Maxwell permeability \(\mu_0\) and permittivity \(\epsilon_0\). Use \(B\cdot n=0,\ n\times E=0\), and the actual charged gas's raw stress \(\Pi=\sum_s\int p_{\rm mom}\otimes v_s f_s\,d^3p_{\rm mom}\), scalar \(p=\operatorname{tr}\Pi/3\), total mechanical momentum density \(g\), volume charge \(\rho\) and conduction current \(j\). Let \(S_m\) denote the true vector momentum source of the charged species, including the net charged momentum of the reaction. Conservative common BGK makes no contribution to this sum. External material or circuit forces in the gas must enter its momentum balance. Source currents distinct from \(j\) in the gas must enter Ampère’s law separately; the following equations assume none. The charged momentum equation and the magnetic C4 equation on this same state are
\[
 g_t+\operatorname{div}\Pi=\rho E+j\times B+S_m,\qquad
 \nabla p=(\operatorname{curl}B/\mu_0)\times B .
\]
Define \(M=g_t+\operatorname{div}(\Pi-p I)-S_m\). Setting \(M=0\) is an additional mechanical closure, for example steady total momentum, isotropic kinetic stress and zero charged recoil. It need not require zero *charge current*. Maxwell–Ampère and Faraday now give
\[
 M=\rho E-\epsilon_0 E_t\times B,\qquad
 M+\epsilon_0\partial_t(E\times B)
    =\epsilon_0\operatorname{div}(E\otimes E-|E|^2I/2).                       \tag{1}
\]
The second equality uses Gauss’s law for the actual possibly time-dependent \(\rho\). It applies even when the magnetic field has large currents and strong shear. In the exact nominal open core, N-433 already gives \(E=0\) and a stationary curl-free field. Nothing in (1) extends that core field analytically through the smooth transition. [Collision and force conventions](shaped-wall-causal-burn.md) · [Kinetic core and magnetic continuation](shaped-wall-protected-core-continuation.md)

For any fixed smooth probe \(X\), integrate (1) over the gas and a finite gate \([0,T]\), writing brackets for the endpoint difference. The measured left-hand side is
\[
 {\cal P}_X=\int_0^T\!\!\int_\Omega X\cdot M+
    \epsilon_0\Big[\int_\Omega X\cdot(E\times B)\Big]_0^T .
\]
It can be obtained without differentiating the measured stress in space. Its mechanical terms are \([\int X\cdot g]+\int_{\partial\Omega\times[0,T]}X\cdot(\Pi-pI)n-\int_{\Omega\times[0,T]}(\Pi-pI):\nabla X-\int_{\Omega\times[0,T]}X\cdot S_m\). At a specular material the tangential components of \(\Pi n\) vanish, so the first integrand on the wall is \((X\cdot n)(P_{nn}-p)\). Under PEC the electric boundary traction is \((E\cdot n)^2n/2\) in units of \(\epsilon_0\). Thus (1) gives exactly
\[
 {\cal P}_X=\epsilon_0\!\int_{\Omega\times[0,T]}
  [(\operatorname{div}X)|E|^2/2-E\cdot(\nabla X)E]
 +\frac{\epsilon_0}2\!\int_{\partial\Omega\times[0,T]}(X\cdot n)E_n^2 .       \tag{2}
\]
All contributions count the same time interval and physical boundary. An arbitrary prebias, surface charge, endpoint field impulse, or pressure anisotropy cannot be discarded in a numerical application.

## The actual shaped wall gives a favorable sign

Take \(X=(R-R_c)e_R+Ze_z\), where \(R_c\) is the radius of the geometric central circle. The wall is a positive radial graph in every meridional section. Its defining function has strictly positive derivative on an outward radial ray, so \(X\cdot n>0\) everywhere on the actual wall, also where the normal has a toroidal component. In the cylindrical orthonormal frame the principal entries of \(\nabla X\) are \(1,\kappa,1\), where \(\kappa=(R-R_c)/R\). With \(\delta=\sup|\kappa|\), the interior term in (2) is
\[
 E_\phi^2+\tfrac12\kappa(E_R^2+E_Z^2-E_\phi^2)
 \ \ge\ E_\phi^2-\tfrac12\delta |E|^2 .
\]
For the weak family with \(R_c/\ell\ge2^{45}\) and enclosing minor radius \(1.00034\ell\), \(\delta<3\times10^{-14}\). The same shape coefficient holds at every uniform physical dilation. Divide (2) by \(T|\Omega|\) and let angles denote normalized gas-volume and time means. The necessary inequality is
\[
 \frac{{\cal P}_X}{T|\Omega|}\ \ge\
   \epsilon_0\big(\langle E_\phi^2\rangle-1.5\times10^{-14}\langle|E|^2\rangle\big).
\]
For example a toroidal RMS of \(100\ {\rm MV/m}\) and total RMS at most \(200\ {\rm MV/m}\) require **more than 88,499 Pa** on the left. If the integrated \(X\)-weighted mechanical residual and the endpoint field impulse sum to zero, any nonzero electric field has toroidal energy fraction at most \(1.5\times10^{-14}\). This excludes a predominantly toroidal inductive drive that returns to the same electromagnetic state with \(M=0\), however many field modes it uses. The positive wall term already includes arbitrary conductor charge. Predominantly meridional electric fields require a different probe or further information. [Actual weak-member bounds and radial stress tests](shaped-wall-magnetic-pressure-production.md) · [Electric permittivity and SI constants](https://physics.nist.gov/cuu/Constants/)

## A cyclic drive must pay for its electric variance

First allow \(\rho(t,x)\) to change arbitrarily and suppose \(B(T)=B(0)\). Write bars for time averages. Faraday gives \(\operatorname{curl}\bar E=0\). In the solid torus the PEC condition eliminates all periods of this one-form: its boundary longitude generates first homology. Hence \(\bar E=-\nabla\bar\phi\) with zero Dirichlet potential after a constant shift. Its divergence is \(\bar\rho/\epsilon_0\). Put \(X=x-o\), for any fixed point \(o\). Subtract the static electric virial of \((\bar E,\bar\rho)\) from (2), and divide by \(T\):
\[
 \frac{{\cal P}_X}{T}-\int_\Omega X\cdot\bar\rho\,\bar E
 =\frac{\epsilon_0}2\left(
   \overline{\int_\Omega |E-\bar E|^2}
   +\int_{\partial\Omega}(X\cdot n)\overline{(E_n-\bar E_n)^2}\right).        \tag{3}
\]
Here the second term can have either sign on a torus. If \(M=0\) up to the wall and the wall magnetic field is everywhere nonzero and tangent, (1) at the material equates the normal vector \(\rho E\) with the tangential vector \(\epsilon_0 E_t\times B\). Since \(E_t\) is normal, both vanish and \(E_t=0\) there. The surface variance is then zero even with an arbitrary pre-existing wall charge. A measured time-independent gas-side \(E_n\) is sufficient as well.

With this zero boundary variance, if both fields return to their initial values and \(M=0\), (3) fixes the total electric variance by the **mean** charge profile. In particular \(\bar\rho(x)=0\) throughout the gas gives zero variance. The Dirichlet harmonic potential is constant, so \(E=0\) and \(B\) is stationary for the whole gate. A vanishing integrated charge on the entire vessel alone would be insufficient. More generally put \(L=\sup_\Omega|x-o|\). The Dirichlet estimate \(\|\bar E\|_2\le C_P\|\bar\rho\|_2/\epsilon_0\) follows by testing Poisson against \(\bar\phi\). With \(C_P\le2(1.00034)\ell/\pi\) by the vertical one-dimensional Dirichlet inequality and zero extension, any such cycle needs
\[
 \epsilon_0^2\,\overline{\int_\Omega |E-\bar E|^2}
 \ \le\ 2L C_P\,\|\bar\rho\|_2^2 .
\]
These are physical, unnormalized \(L^2(\Omega)\) norms. An initial electric field zero at the material gives a separate stronger test. If \(M=0\) and the wall magnetic field stays nonzero, the wall electric field then stays zero; with \(E(0)=E(T)=0\), (2) for \(X=x-o\) forces \(E\equiv0\) without any magnetic endpoint or mean charge condition. [Relative vector potentials on bounded domains](https://www.numdam.org/item/CRMATH_2011__349_9-10_529_0/) · [Magnetic virial boundary formula](https://adsabs.harvard.edu/pdf/1984ApJ...283..349A#page=2)

There is a complementary version for *time-independent* volume charge, allowing the material force \(M=\rho E\). Then \(E_t\times B=0\), again fixing \(E\) at the nonzero tangent wall field. Put \(e=E-\bar E\), which is divergence-free and zero on that boundary. In a cycle of both physical fields, integration by parts in time gives \(\int_0^T E_t\times B\,dt=\int_0^T e\times\operatorname{curl}e\,dt\); the term with \(\operatorname{curl}\bar E\) has coefficient \(\int_0^T e=0\). A solenoidal \(e\) of zero boundary trace satisfies \(\int(x-o)\cdot(e\times\operatorname{curl}e)=-\int|e|^2/2\) by the divergence theorem. Thus \(e=0\) and both fields are stationary, allowing an electrostatic bias. If \(E\) starts and ends at the same *curl-free* standby field \(E_s\), take \(e=E-E_s\) instead. Both time endpoints vanish and \(\operatorname{curl}E_s=0\), so the same argument requires no reset of \(B\). These tests distinguish a pressure-supported charged sheath from a mechanical residual that supplies or removes its force.

## Open magnetic ramps and their kinetic current

Assume next that volume charge is stationary and \(M=\rho E\) throughout an interval, so \(E_t\times B=0\). A nonvanishing tangent magnetic field on the wall ensures \(E_t=0\) there. For a smooth drive \(B=B_0+a(t)K\) with \(K\ne0\), neutrality of field *differences* and the conducting boundary imply \(E=E_s-a'(t)A\), with \(\operatorname{div}A=0,\ \operatorname{curl}A=K,\ n\times A=0\) and a time-independent electrostatic \(E_s\). To see this, subtract the Dirichlet field of the fixed charge. Two solutions of the prescribed curl, zero divergence and zero tangential trace coincide, by the period and harmonic-potential argument above. A nonconstant \(a\) supplies \(A\) directly from a time with \(a'\ne0\). At two distinct amplitudes with \(a''\ne0\), subtract the parallelism equations \(A\times(B_0+aK)=0\) to get \(A\times\operatorname{curl}A=0\); moreover \(A=0\) at the material. The last virial identity gives \(A=0\). A nonzero continuous acceleration always supplies such two amplitudes on a smaller interval. Thus a genuine one-profile drive must be affine in time even if \(B_0\) already carries current and \(E\) is nonzero at the start.

More generally let \(B(t,x)=\sum_{j=0}^n t^jB_j(x)\) be an exact finite temporal polynomial with arbitrary smooth spatial coefficients. For \(n\ge2\), interpolate \(E\) at \(n\) distinct interval times. The degree-\((n-1)\) interpolant has the correct curl by Faraday, the same fixed divergence by interpolation of a constant, and zero tangential trace. The preceding uniqueness identifies it with the physical \(E\). For its leading coefficient \(A\), \(\operatorname{div}A=0\) and \(\operatorname{curl}A=-n B_n\). The coefficient of \(t^{2n-2}\) in \(E_t\times B=0\) gives \((n-1) A\times B_n=0\). Since \(E_t\) is zero at the wall, \(A\) has zero full boundary trace. Again the virial forces \(A=0\) and then \(B_n=0\). This excludes every degree above one. Smooth spatial current shells supported away from the exact hot core are included; spatial analyticity and a periodic gate play no part. If the full gas momentum residual differs from \(\rho E\), (1) specifies the transverse displacement force that the proposed mode has to supply.

A further **actual kinetic** test is available at any single reversal-even launch time. Take exact local neutrality there, and the ordinary common matched BGK and parity-invariant reaction with no additional current injection. Magnetic deflection and the source terms make zero contribution to \(j_t\) at that time by parity. In physical units
\[
 j_t=\chi E-\operatorname{div}C,\quad C=\sum_s q_s\int v_s\otimes v_s f_s,\quad
 \chi=\sum_s q_s^2\int \frac{I-v_s\otimes v_s/c^2}{m_s\gamma_s}f_s .
\]
Suppose \(C=c_0(x)I\), as holds for individually radial laws at that instant. If \(E_n=0\) on the wall or \(c_0\) is constant there, then \(\int E\cdot\nabla c_0=0\) by neutrality. Maxwell differentiated once, paired with the actual \(E\), now gives
\[
 \epsilon_0\int E\cdot E_{tt}
 =-\mu_0^{-1}\int|\operatorname{curl}E|^2-\int E\cdot\chi E .
\]
A nonzero inductive ramp therefore has strictly negative electric curvature at launch, irrespective of its preloaded \(B_0\). An affine magnetic ramp with time-stationary charge would have constant \(E\), so it fails as well. Thus no nonconstant polynomial drive of the preceding class starts from these reversible data. A genuinely changing conduction current need not have a reversal-even launch; its anisotropic streaming, magnetic, collision and nuclear current derivatives must be retained. [Existing force-free current-relaxation test](shaped-wall-cold-mantle-current.md)

If \(E\) is supported where \(n_e\ge10^{22}\ {\rm m^{-3}}\) and the electron pressure temperature is at most 100 eV, then \(\mathbb E K\le\mathbb E(p_{\rm mom}\cdot v)\le300\) eV. The smallest eigenvalue in the electron velocity derivative is \(1/(m_e\gamma^3)\), and \((1+x)^{-3}\ge1-3x\) for \(x=K/(m_ec^2)\ge0\). Hence \(\int E\cdot E_{tt}<-3.17\times10^{25}\,{\rm s^{-2}}\int |E|^2\) at a nonzero such launch. This is an instantaneous signed curvature, not a propagation time without a remainder estimate.

For comparison a planar slab periodic in the two tangent directions admits \(B=(b_0(x)+tk(x))e_y,\ E=(\int^x k)e_z,\ j=(b_0'+tk')e_z/\mu_0\). Choose the primitive smooth and compactly supported outside the intended core, and \(b_0\) constant inside the core. The fields satisfy both Maxwell curl equations and the PEC condition. The scalar \(p=h(t)+[B_c^2-(b_0+tk)^2]/(2\mu_0)\), with \(B_c\) the core value, satisfies C4. Small amplitudes maintain positive pressure for a fixed finite gate. These fields and \(g=0,\Pi=pI,S_m=0\) satisfy the mechanical moment equation. They do not prescribe a distribution whose physical current has the required time derivative, precisely what the kinetic test checks. On the actual shaped candidate an open nonpolynomial drive, an anisotropic or accelerating gas, a nonneutral mean sheath, or a net field impulse remains a possible repair subject to (1)–(3) and the other operating criteria.
