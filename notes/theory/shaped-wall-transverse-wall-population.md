# Cold specular particles in an actual curved wall collar

| Field | Value |
| --- | --- |
| ID | N-357 |
| Kind | Constructive stationary Vlasov solution in the prescribed field and an Ampère derivative test |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-220 actual harmonic guide, N-285 material measurements, N-290 electron occupation, N-350 cold ball and fast beams, N-351, N-354, N-355 and N-356 wall angular tests |
| Requires | A smooth compact material torus, its smooth nonvanishing tangent harmonic guide, specular reflection, collisionless local transport and material-frame trace thermometry |
| Produces | An exactly neutral, smooth D/T/e solution in a positive gas-side collar with exact material pressure, sub-0.1-keV readings and less than 600 W/m². A measured nonzero current derivative excludes a harmonic-field Maxwell realization of this preparation. |
| Status | Manuscript characteristic construction and identification on the physical wall. Lean verifies pressure retuning, charge pairing and neutrality, the regularized momentum divergence theorem, and the numeric Ampère obstruction. |
| Last updated | 11 December 2026 |

There is a stationary specular plasma in the **prescribed** N-220 guide, right up to its actual curved material wall, realizing \(480652.9902\) Pa of scalar pressure, cold readings for D, T and electrons, and less than \(600\ {\rm W/m^2}\) of gross charged incidence. Its charge density vanishes pointwise throughout a gas-side collar. Its distribution vanishes in a neighborhood of grazing, so every grazing boundary compatibility derivative holds. Nevertheless its tangential current starts growing immediately inside the gas. For this preparation the magnitude of a component of the wall-normal current derivative exceeds \(4.2\times10^{14}|H|\ {\rm A/m^3}\), with the guide \(H\) in tesla. Ampère's law therefore rules out the prescribed harmonic field on every open collar of the wall. [Original harmonic guide](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Earlier slab construction](shaped-wall-gyrotropic-isobaric-slab.md)

## One material momentum law for both charge signs

Let \(n\) be the outward unit normal, \(b=H/|H|\) the tangent guide direction, and \(\tau=b\times n\). Write \((u,w,z)=(p\cdot n,p\cdot\tau,p\cdot b)\), \(D_s(p)=\gamma_s m_s=\sqrt{m_s^2+|p|^2/c^2}\), \(v_s=p/D_s\), and \(K_s=(\gamma_s-1)m_sc^2\). For a number law \(F_s\), the wall pressure is \(\int p\cdot v_s F_s\,dp/3\); its temperature in keV is this pressure divided by \(n_s e_k\), \(e_k=1.602176634\times10^{-16}\ {\rm J/keV}\). Its gross incidence is the one-way integral of \(K_s|v_s\cdot n|F_s\). Use \(n_*=1.505\times10^{22}\ {\rm m^{-3}}\) and \(n_e=n_*, n_D=n_T=n_*/2\).

Construct a common mixture \(F\) of total number \(n_*\) and set \(F_e=F,\,F_D=F_T=F/2\) at each material point.

1. Choose a smooth radial, compactly supported cold electron ball \(L\) of number \(n_*\), with a strict uniform reserve below \(g=2/h^3\). Start slightly under saturation and convolve with a narrow radial mollifier. For radius \(R=(3n_*/4\pi g)^{1/3}\), the unsmoothed saturated value obeys \(Q_e\le3n_*^2h^3/(128\pi m_e^2)<593\ {\rm W/m^2}\). Giving each ion half of this *same momentum law* costs less than \(0.001\ {\rm W/m^2}\) in total, by the nonrelativistic upper bound on \(K_s|v_{s,n}|\) proportional to \(m_s^{-2}\). The combined smoothing cost can be kept below \(2\ {\rm W/m^2}\). For each species at full reference number the smoothed ball pressure \(P_{s,L}\) lies between zero and \(0.23\) Pa. Its electron support has \(\gamma_e<1.001\). [Ball flux, trace and Pauli estimates](shaped-wall-gyrotropic-isobaric-slab.md)
2. Choose a second smooth law \(U_M\) of the same number, supported in the two beams \(M<|z|<2M,\ u^2+w^2<C^2/M\). A common smooth scaled profile of fixed momentum volume and \(C\) sufficiently large gives a strict reserve below \(g\). Impose separate normal reflection and total reversal symmetry. As \(M/(m_Tc)\to\infty\), the full-number beam pressures \(P_{s,U}\) tend to infinity with \(P_{s,U}/P_{e,U}\to1\) for all three species: the pointwise trace per particle is \(|p|^2/D_s\sim c|p|\), uniformly on the support. Their one-way power goes to zero by \(K_s|v_{s,n}|\le c^2|u|\).
3. Write \(P_L=P_{e,L}+(P_{D,L}+P_{T,L})/2\) and likewise for \(P_U\). Interpolate by \(F=(1-\lambda)L+\lambda U_M\) with \(\lambda=(p_0-P_L)/(P_U-P_L)\), \(p_0=480652.9902\) Pa. The scalar pressure is exactly \(p_0\). As \(M\to\infty\), \(\lambda\to0\), and each full-number species pressure tends to \(P_{s,L}+(p_0-P_L)/2\). This differs from \(p_0/2\) by at most \(0.23\) Pa. Choose a finite \(M\) leaving strict margins, in particular each full-number pressure within \(1\) Pa of \(p_0/2\), a combined incidence below \(597\ {\rm W/m^2}\), and a ball fraction greater than \(0.999\). The fuel half-weights multiply pressure and number equally. The three pressure temperatures lie strictly between \(0.099\) and \(0.1\) keV. The highly energetic particles are sparse; these temperature readouts measure pressure per particle.
4. Multiply *both* momentum profiles by a common smooth even aperture, zero for \(|u|\le\kappa\) and one for \(|u|\ge2\kappa\). Renormalize each profile separately to number \(n_*\), and recompute the same one mixture fraction for exact \(p_0\). At the already fixed finite \(M\), dominated convergence gives convergence of both number factors to one and of all pressure and incidence integrals to their earlier values as \(\kappa\downarrow0\). Hence one strictly positive \(\kappa\) retains the strict Pauli reserve, pressures within \(1\) Pa of \(p_0/2\), the cold fraction and all heat and temperature margins. All moments are the same at every wall point by rotation of the frame. A nonzero trace so constructed is nongyrotropic about \(b\): its gyro-orbit through a populated momentum passes through \(u=0\), where the trace is zero.

## A smooth stationary solution in a gas-side collar

The stationary Hamiltonian transport operator at \(E=0\), multiplied by \(D_s\), is
\[
              {\cal L}_q=p\cdot\nabla_x+q(p\times H(x))\cdot\nabla_p .
\]
Its curves conserve \(|p|\). Extend the material trace to the gas by transporting its value unchanged along the transverse characteristics, in forward physical time from inward momenta and in backward time from outward momenta. The two values at the wall satisfy the specular law by construction. In particular this prescription determines the outgoing history of a particle after its reflection from the paired incoming history. It uses the actual Euclidean normal and actual guide at every point of the marked vessel.

Here a *uniform* collar works. Enlarge the compact support slightly in the wall phase space, keeping \(|v_s\cdot n|\ge v_*>0\) for all three masses. For signed gas distance \(d\) on a tubular neighborhood of width \(d_*\), take \(\|\nabla^2d\|\le K\) and \(|H|\le B_*\). In physical time a ray has \(|\ddot d|\le A=Kc^2+\max_s(|q_s|B_*c/m_s)\), since the magnetic force preserves energy and \(\dot v_s=q_s v_s\times H/D_s\). Up to time \(\tau_*=\min\{v_*/(2A),d_*/(2c)\}\) the directed branch entering the gas has \(\dot d\ge v_*/2\). Any smaller collar than \(v_*\tau_*/2\) is crossed monotonically. The smooth implicit function theorem for the wall-hit time and uniqueness for the characteristic ODE give smooth boundary coordinates on these branches. Separate the initially inward and outward velocity neighborhoods so their signs relative to the local distance remain distinct. Uniqueness and strict monotonicity exclude two wall origins for the same phase point in these coordinates.

Pull back the smooth trace on those neighborhoods, and extend by zero in the remaining momenta. Its support is contained in the image of a compact subset strictly inside the larger transverse coordinate patches, on every closed smaller collar. Thus extension by zero is smooth, stationary and source-free, including across the edge of its phase support. On an entire open neighborhood of wall grazing it is identically zero. The construction puts no physical boundary at the artificial inner edge of this open collar and imposes no assertion on rays once they leave it. Grazing and long sequences of returns are separate issues for global specular transport. [Guo, Kim, Tonon and Trescases on boundary regularity and grazing](https://arxiv.org/abs/1212.1694)

Let \(f_+\) denote the extension for positive charge \(e\) with full-number boundary trace \(F\). Use \(f_D=f_T=f_+/2\) and \(f_e(x,p)=f_+(x,-p)\). The two positive masses follow the same stationary curves after a time reparametrization. Under \(p\mapsto-p,\ q\mapsto-q\) the stationary operator changes sign on the pullback. Evenness of the wall data gives the same material traces as above. Momentum reversal preserves the density integral, so \(n_D(x)+n_T(x)=n_e(x)\) at every point of the collar. Occupation bounds persist along the characteristics. This is an exact stationary, electrostatically neutral solution with \(E=0\); its material incidence is the same for any finite averaging time. Its interior current is the physical, generally non-cancelling moment
\[
 j(x)=e\int p\,f_+(x,p)\left(\frac{1}{2D_D}+\frac{1}{2D_T}+\frac{1}{D_e}\right)dp .
\]
At the material \(j=0\) by total reversal symmetry. Its first normal derivative decides the magnetic question.

## The current has a signed normal derivative

Use the outward one-sided Cartesian normal derivative from the gas; keep \(n,\tau,b\) at the observation point fixed when taking vector components. At a material point the stationary equation gives
\[
 u\,\partial_n f_s=-p_T\cdot\nabla_W F_s-q_s(p\times H)\cdot\nabla_p F_s .
\]
Here \(\nabla_W F_s\) differentiates \(x\mapsto F_s(x,p)\) **at fixed Cartesian momentum**. It includes the changes of the material frame in the prescribed angular distribution. The wall restriction is even under total momentum reversal everywhere, so those spatial derivatives are even. The spatial contribution to \(\partial_n j_\tau\) integrates to zero under \(p\mapsto-p\): its factor \(w\,p_T/u\) is odd. The momentum operator at the point is \(|H|(w\partial_u-u\partial_w)\), preserves \(D_s\) and is divergence-free in momentum.

Write \(G_s=F_s/D_s\). For a transverse trace integrate by parts in momentum. The derivative of \(w/u\) along the unit magnetic generator is \(-1-w^2/u^2\). This gives the identity
\[
 \boxed{\displaystyle
  \partial_n j\cdot\tau
   =-|H|\sum_s q_s^2\int G_s(p)\left(1+\frac{w^2}{u^2}\right)\,dp .}
 \tag{1}
\]
Every nonempty massive charged population contributes strictly to the same sign. This is independent of the curvature of the wall, spatial derivatives of the field, the particular beam shape and cancellation between the charge densities.

In fact (1) holds for smooth nonnegative specular compact momentum traces vanishing on the entire grazing set, even without a positive gap. At fixed \(w,z\), specularity makes \(F_s\) even in \(u\), so \(G_s=u^2h_s\) with \(h_s\) smooth by Taylor's formula. The derivative at fixed Cartesian \(p\) of the restriction on the moving wall is \(O(u)\), including the derivative of \(n(x)\). This gives an ordinary integrable spatial term after division by \(u\). The boundary term from \(|u|=\epsilon\) in momentum is \(O(\epsilon)\). Alternatively, at each \(z\) the following regular polynomial identity proves the integration by parts all the way across \(u=0\):
\[
 \frac{w}{u}(w\partial_u-u\partial_w)(u^2h)-(u^2+w^2)h
        =\partial_u(uw^2h)-\partial_w(u^2wh).
\]
The quotient on the left has a smooth extension. Integrate on a momentum box enclosing the support. The right side has zero flux across its boundary. Compact support can be replaced by explicit tail and derivative bounds that justify each integral and remove boundary terms at infinity.

For an arbitrary smooth compact specular trace, retaining the value at grazing gives a useful further identity. At a wall point where the candidate has full reversal symmetry along the wall,
\[
 -\frac{\partial_n j\cdot\tau}{|H|}=
 \sum_s q_s^2\int \left[G_s(u,w,z)+
      w^2\frac{G_s(u,w,z)-G_s(0,w,z)}{u^2}\right]\,du\,dw\,dz .   \tag{2}
\]
Indeed, first integrate over \(|u|>\epsilon\), where the spatial contribution still vanishes by total reversal. The bounded actual current derivative allows passage to the full momentum space. The remaining integrand before integration by parts is \(w^2(\partial_uG_s)/u-w\partial_wG_s\). Subtracting \(G_s(0,w,z)\) in the first term's primitive removes the grazing boundary. Evenness gives an \(O(u^2)\) numerator at zero, and its subtracted constant has integrable \(u^{-2}\) tails. Thus zero current derivative requires an enhancement at grazing sufficient to cancel the full \(\sum q_s^2\int G_s\). For example if \(G_s(u,w,z)\ge G_s(0,w,z)\) on \(|u|\le u_0\), a necessary condition is \(2\sum q_s^2\int w^2G_s(0,w,z)\,dw\,dz/u_0\ge\sum q_s^2\int G_s\,dp\). A law gyrotropic about the material guide can satisfy this single jet since the rotation generator annihilates it. On the shaped wall its separate angular compatibility equations remain necessary. [Intrinsic grazing test](shaped-wall-grazing-gyrotropy.md) · [Paired-area obstruction](shaped-wall-paired-grazing.md)

Equations (1) and (2) also give an instantaneous test for a smooth evolving solution with specular traces on a time interval, full reversal symmetry on the material at the tested instant, and the same integrability at that instant. Work first with \(|u|>\epsilon\). The time term is \(-\sum q_s\int(w/u)\partial_t F_s\,dp\), which vanishes by normal reflection. The additional electric term is \(-\sum q_s^2\int(w/u)E\cdot\nabla_pF_s\,dp\); it vanishes by total momentum reversal. The smooth actual \(\partial_n f_s\) on bounded momentum supports permits the cutoff limit. For a time-varying Maxwell field a displacement current also enters the curl equation.

## The self-field required by the actual particles

More than \(0.999n_*\) of the electrons are in the cold ball with \(\gamma_e<1.001\), regardless of how energetic the pressure-bearing tails are. With \(e>1.602\times10^{-19}\) C and \(m_e<9.110\times10^{-31}\) kg, (1) gives
\[
       -\partial_n j\cdot\tau
          \ >\ 4.2\times10^{14}|H|\ {\rm A/m^3}.
\]
The actual curl-free \(H\) with \(E=0\) requires zero current on a whole open collar under stationary Ampère, contradicting this signed derivative at every wall point. This excludes the specified nongyrotropic loading on the original harmonic branch, even though its local kinetic equations, specular boundary conditions, exact charge neutrality and all material readouts hold for all time.

There is a necessary second derivative for a smooth stationary self-field \(B\) retaining the same wall trace \(B|_W=H|_W\) and this same even particle preparation. The current is zero at the wall; there \(\nabla\times(B-H)=0=\nabla\cdot(B-H)\). Since tangential derivatives of the zero difference vanish, curl fixes its tangential normal derivatives and divergence fixes its normal normal derivative, so \(\nabla(B-H)=0\) everywhere on \(W\). Differentiating this last identity tangentially kills every mixed and tangential second derivative in a fixed Cartesian basis. Hence \(\partial_n\operatorname{curl}(B-H)=n\times\partial_n^2(B-H)\) there, and static Ampère and (1) imply
\[
       \partial_n^2(B-H)\cdot b
        =-\mu_0\,\partial_n j\cdot\tau
        >5.25\times10^8 |H|\ {\rm T/m^2}.
\]
This specifies a magnetic jet required to continue the local trace with self-consistent current. Estimating the field change across a specified finite thickness would also require control of the higher derivatives. Extending the solution through a reacting interior, solving Maxwell's equations there and keeping scalar pressure constant throughout the collar are further conditions. A distribution with nonzero grazing trace, or a material trace with asymmetric tangent drift, has different boundary terms. [Lean pressure, neutrality and current-gradient proofs](../../PlasmaLean/Design/TransverseWallPopulation.lean)
