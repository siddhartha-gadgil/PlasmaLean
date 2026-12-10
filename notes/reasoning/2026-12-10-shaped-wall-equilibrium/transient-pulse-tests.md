# Finite-pulse tests for the current-neutral two-sheet state

The present sharp interfaces cannot be classical, material-free Vlasov–Maxwell or Vlasov–Landau–Maxwell interfaces carrying their own pressure and currents for any positive interval. Their zero net toroidal current does not remove either local sheet jump. Under the broader N-221 model-specific pulse contract the operating inputs matter. There is a distribution-independent rejection of sufficiently thin branches at specified dimensional field strength, density and temperature floors. Finite-width or transient alternatives can also be tested by four measured quantities: field error, charge-carrier inventory, momentum in the exterior layer, and energy returning across the interface. The tests below use full-particle moments and conservation laws, without a Maxwellian equilibrium or a wavelength expansion. [Sharp transmission law](kinetic-interface.md), [N-221 finite-pulse criteria](../2026-12-10-finite-thermal-transport/finite-pulse.md).

## A dimensional core-pressure falsifier

For any ordinary species distribution of density \(n_s\) and mean \(u_s\), define its scalar kinetic temperature in energy units by \(3n_s\Theta_s=m_s\int|v-u_s|^2 f_s\,dv\). The thermal pressure is one third of the trace of its covariance stress. If the same core has total isotropic MHD pressure \(p_c\), then

\[
       p_c\ \ge\ \sum_s n_{s,\min}\Theta_{s,\min}
\]

wherever these floors apply simultaneously and the kinetic pressure represents the MHD pressure. If pressure is taken about the common fluid velocity, relative species drifts add nonnegative terms. The same bound holds for a volume's mean pressure if each species temperature is the density-weighted temperature of that volume. Separate unweighted spatial averages of density and temperature cannot simply be multiplied.

With length in wall-radius units, \(b=0.999,\ a=b-\delta,\ A=1,\ K^2=\Lambda\delta\), and physical axial guide strength \(B_*\), the equilibrium **prescribes**

\[
 p_c=\frac{B_*^2}{2\mu_0}\beta_c,\qquad
 \beta_c=\Lambda\delta\big[(b-\delta)^{-2}-b^{-2}\big]
   =2\Lambda\delta^2/b^3+O(\delta^3).
\]

The pressure is a specified plateau parameter on the bent branch. At \(\Lambda=10,\ B_*=5\ {\rm T}\), \(\delta\le0.01\) gives \(p_c\le20.26\ {\rm kPa}\); at \(\delta=0.001\) it is about \(200\ {\rm Pa}\). Pure quasineutral D–T at electron density \(10^{20}\ {\rm m^{-3}}\), ion density \(n_D+n_T=n_e\), and electron and both ion temperature floors of \(10\ {\rm keV}\) needs at least \(320.44\ {\rm kPa}\). This example therefore fails even at the initial time, whatever velocity law, heating rate or confinement. At the two stated thicknesses one would need at least \(19.89\ {\rm T}\) and \(200.22\ {\rm T}\), respectively, up to rounding. The middle shell's much larger pressure cannot pay a *core* moment floor. The numerical values use nominal \(\mu_0=4\pi\,10^{-7}\) in SI. A geometry-only theorem with unspecified dimensional field and lower density floors does not give this rejection. [Plateau pressures](eccentric-response.md), [finite-pressure winding family](neutral-winding.md).

## A space–time test of the required electric currents

Let \(B_0\) be the exact piecewise vacuum MHD field and \(X\) a smooth time-independent vector test supported away from the material wall. For each interface \(\Sigma_i\), take \(K_i=n_i\times[B_0]/\mu_0\), with jump from inner to outer region. Then \(S_X=\sum_i\int_{\Sigma_i}X\cdot K_i\,dS=\mu_0^{-1}\int B_0\cdot\operatorname{curl}X\,dx\). Choose orientation so \(S_X>0\). A test supported near just one interface avoids cancellation. In the straight reference the inner and outer jumps in axial guide field are opposite and have magnitude \(B_*\). A test equal to \(+e_\theta\) on the inner interface or \(-e_\theta\) on the outer detects \(B_*/\mu_0\) per unit area, including as \(K\to0\). Smoothly cut it off before the other interface. The test can be carried to the bent geometry at fixed positive thickness.

For any time-dependent Maxwell field and ordinary carrier distributions with current \(j=\sum q_s\int v f_s\,dv\) in this support, integration of Ampère–Maxwell gives, for every pulse prefix \(T\),

\[
 \begin{split}
 T S_X \ \le{}&
 \mu_0^{-1}\int_0^T
   \left|\int(B_0-B)\cdot\operatorname{curl}X\,dx\right|dt\\
 &+\sqrt{2{\cal E}\,{\cal C}_X}
  +\epsilon_0\left|\int X\cdot(E(T)-E(0))\,dx\right|,\\
 {\cal E}={}&\int_0^T\int_{\mathrm{supp}\,X}\sum_s
   \frac{m_s}{2}\int|v|^2f_s\,dv\,dx\,dt,\qquad
 {\cal C}_X=\int_0^T\int\sum_s\frac{q_s^2}{m_s}n_s|X|^2\,dx\,dt .
 \end{split}
\]

This is Cauchy–Schwarz in species, velocity, space and time. It allows counterstreaming, anisotropy, collisions and displacement current. The first term is bounded using the time-integrated local \(L^2\) field error times \(\|\operatorname{curl}X\|_2/\mu_0\). If electric energies \(U_E(0),U_E(T)\) on the test support are known, the final term is bounded by \(\sqrt{2\epsilon_0}\|X\|_2(\sqrt{U_E(0)}+\sqrt{U_E(T)})\). If per-time bounds on the first two terms leave a positive deficit \(D\) relative to \(S_X\), the allowed duration is at most this electric endpoint allowance divided by \(D\). Every admissible probe gives a necessary inequality, even on the curved wall. Impressed currents on the probe support must be included explicitly. A prescribed singular sheet independent of the tracked populations is such an additional source. A temperature ceiling alone does not bound the uncentered carrier energy.

## A material-free interface measures net transport and return separately

For any stationary control surface in the *actual* kinetic history, use the mass-weighted velocity trace \(d\nu=\sum m_s f_s\,dv\), \(v_n=v\cdot n\), \(\rho=\int d\nu\), and \(\Pi_{nn}=\int v_n^2\,d\nu\). Write \(E_+\) and \(E_-\) for the integrated outward and returning kinetic energies, each positive, weighted by \(|v_n|\) on its respective half. Hölder, applied jointly in velocity, time and area, gives

\[
 E_{\rm net}=E_+-E_-\ \ge\
 \frac{(\int_0^T\int_\Sigma\Pi_{nn}\,dSdt)^{3/2}}
      {2(\int_0^T\int_\Sigma \rho\,dSdt)^{1/2}}-2E_- .
\]

If the actual normal pressure stays above \(p_*\) while mass density stays below \(\rho_*\), the first term is at least \(T|\Sigma|p_*^{3/2}/(2\sqrt{\rho_*})\). A documented ceiling on returning energy and the N-221 prefix allowance for **net** losses can therefore exclude a pulse. A throughput measured in both directions cannot be charged as net transport. An even velocity trace has zero net kinetic energy flux while carrying positive normal pressure and large one-way fluxes. This calculation uses a full particle stress and energy account. A thermal-only ledger must also track bulk flow and energetic species or bound their shares. A pressure floor deep in the core does not imply the same normal pressure at a chosen control surface.

A second test limits how much momentum a cold exterior can absorb or turn around. On the exterior side of \(\Sigma\) take a fixed smooth collar \(C\). Let \(Y=n\) on \(\Sigma\), \(|Y|\le1\), and make \(Y=0\) before its far boundary. Set \(L_-=\sup\max(0,-\lambda_{\min}(\operatorname{sym}\nabla Y))\). A linear cutoff across a planar collar of width \(w\) gives \(L_-=1/w\); smooth approximations or the actual curved normal extension give the corresponding geometric constant. Testing the particle momentum law \(\partial_t M+\operatorname{div}\Pi=\rho_q E+j\times B+F_{\rm src}\) yields the exact signed identity

\[
 \int_0^T\int_\Sigma\Pi_{nn}
   =\left[\int_C M\cdot Y\right]_0^T
   -\int_0^T\int_C\{\Pi:\nabla Y+
                     (\rho_qE+j\times B+F_{\rm src})\cdot Y\}.
\]

Multispecies momentum-conserving collisions cancel in the sum. To turn this into a falsifier, suppose in each time slice the collar has particle mass at most \(M_C\), kinetic energy at most \(W_C\), absolute-charge inventory \(\int\sum|q_s|n_s\le Q_C\) and \(\int\sum(q_s^2/m_s)n_s\le C_C\). Let \(E_{\max},B_{\max}\) bound the fields and \(F_C\) bound the spatially integrated magnitude of any external particle momentum source. Then

\[
 \int_0^T\int_\Sigma\Pi_{nn}
 \le 2\sqrt{2M_C W_C}+
 T\big[2L_- W_C+E_{\max}Q_C+
       B_{\max}\sqrt{2W_C C_C}+F_C\big].
\]

Initially empty collar data remove the initial endpoint contribution. If the maintained interfacial pressure times area exceeds the square bracket, this bounds the duration even when the same particles cross the surface repeatedly. Collisionless magnetic turning is already charged through \(j\times B\). For a strict sharp interface into true vacuum, either the positive stress trace or the regular momentum law fails. A smoothed layer can balance the pressure with distributed current, field and stress. Narrowing the chosen collar increases the cutoff cost, and it is essential to use an independently justified *actual* exterior stress trace.

## A gain test for non-Maxwellian fuel

In a co-located binary-collision fuel model let \(C_0\) be a verified upper bound on \(\sigma_{DT}(u)u\) over all relative velocities present, or include a separate rigorously bounded tail contribution. Then \({\cal R}\le C_0n_Dn_T\) pointwise for any distributions with these densities. In pure quasineutral D–T let \(a_D=\Theta_{D,\min}+\Theta_{e,\min},\ a_T=\Theta_{T,\min}+\Theta_{e,\min}\). The common-pressure budget implies

\[
     {\cal R}\ \le\ \frac{C_0p^2}{4a_Da_T}.
\]

Integrate over each fueled volume and pulse time, then multiply by energy per fusion. If that ceiling falls below the specified yield, or below the target gain times a lower bound on billed energy, the pulse is impossible. At bounded \(B_*\), fixed positive temperature floors and \(K^2=\Lambda\delta\), core fusion-power density is at most \(O(\delta^4)\). The hot middle shell has its own density, volume and fuel content and must be accounted for if fueled. A temperature-only Maxwellian reactivity table does not give \(C_0\). Use the reaction cross-section with its range and uncertainty. [Bosch and Hale (1992)](https://doi.org/10.1088/0029-5515/32/4/i07).

Conversely there is no general lower yield from second moments alone in the classical unbounded-velocity model with bounded reaction kernel vanishing at zero speed. Put almost all fuel in smooth narrow isotropic low-speed bumps and an arbitrarily small fraction in fast isotropic tails chosen to fix the second moment. Reactions involving either tail have arbitrarily small pair weight; the reaction kernel for the remaining pairs tends to zero. A velocity-support ceiling or a measured relative-speed distribution can change this conclusion.

## A positive finite-time test below burn performance

There is also a collisionless transient on the actual prescribed core field which makes no Maxwellian assumption. On a fixed compact core collar let \(|B-B_*e_\phi|\le\eta B_*\), \(E=0\), and \(R\ge R_{\min}>0\) in global toroidal cylindrical coordinates. The small-amplitude branch approaches this pure guide for fixed positive thickness. For a species with \(|v|\le V\), signed \(\omega=q B_*/m\) and \(\rho_L=V/|\omega|\), set

\[
 Y_W=W+\omega^{-1}(v\times e_\phi)\cdot\nabla W,\qquad W=R\ \text{or}\ Z .
\]

Direct differentiation of the full Lorentz equation cancels \(v\cdot\nabla W\), since \(\nabla W\perp e_\phi\). Along the orbit \(|\dot e_\phi|\le V/R_{\min}\) and \(\|\nabla^2W\|\le1/R_{\min}\). Therefore \(|\dot Y_W|\le V(\eta+2\rho_L/R_{\min})\), and the transverse Euclidean displacement through time \(T\), forward or backward until first exit, is at most

\[
   D_s(T)=\sqrt2\,[\,2\rho_L+TV(\eta+2\rho_L/R_{\min})\,].
\]

Choose nested axially extended birth regions inside the true core with transverse buffers exceeding these bounds for all participating species and phases. Smooth compact isotropic speed distributions can be spatially constant on the outer plateau and cut off farther inside the core boundary. Backward characteristics from the inner plateau then see exactly their initial speed law through \(T\), so local species densities, kinetic temperatures and zero net thermal flux there are preserved. Particles born with the corresponding buffer cannot strike the sheet during this interval. Fix dimensional speed, field, buffer and duration before reducing the wall amplitude; the limiting gyrodiameter must fit. This witnesses finite-time two-species retention in a prescribed, collisionless core. It establishes neither the trapped-particle bounce-band clause nor the current carriers, fusion sinks, collisional/turbulent transport and heating history of a self-consistent burn.

Thus exact classical coupling to the sharp state and the stated 5 T, hot dense core example are excluded. A general C2/C5 decision for the current-neutral geometry still depends on the chosen species and orbit denominator, dimensional field and layer, allowed field/distribution error, return and fueling rates, turbulence law, and the prefix power and output budgets. The moment and current tests apply on each prefix and give direct rejection criteria once those inputs are fixed.
