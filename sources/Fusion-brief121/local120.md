# A supported core whose stress can change with the gas

## 1. Two local evolutions of a finite gas

Keep the 21 December brief and [joint120](joint120.md). The gas includes the current providing support. The two preparations are distinct. Use the time-dependent **comparison** of stability101, short in time. All rates are computed on the same history as the corresponding currents.

* At launch the divergence of laboratory kinetic stress balances magnetic force **pointwise** throughout the gas, with the full self-field. Net plasma current on each complete meridian is between $-17410$ and $-17400$ A. The electron and ion temperatures differ and the full reference collision operator acts.
* In the central solid the initial current derivative is zero. The initial derivative of the entire particle stress is spatially constant even though field, current and stress need not be constant. The momentum after subtracting spatially uniform forcing is stationary through second order in the weak sense of §7.
* On D–T the local fitted release density starts above $6000$ W/m$^3$ with derivative above $400$ W/m$^3$/s. On H a smooth pressure test starts above $14300$ Pa with derivative above $1000$ Pa/s. These signs include the changes of distribution needed for magnetic support. The H launch has an explicitly positive small gross loss in the comparison.
* There is a common positive time for sufficiently small smooth compact perturbations in the design below, with statements for the evolving gas in §§7–9. The time has no calibrated lower in seconds.

Earlier balances in cycles 91–103 solved the pressure geometry or current response. Here the **same** launch can have its full local stress rate, current rate and a performance rate prescribed together. We keep the local force check which the affine solutions of cycle 119 fail.

## 2. A local family with arbitrary magnetic shape

Use [geometry93](geometry93.md) §§1–4, [stress93](stress93.md) and gas93, with their dependencies in geometry91, axis91, volume92, stress92 and geometry92. On a central solid of radius .0687 m around the $5.42$ m circle the total field $C$ is curl free, plasma current zero and pressure $P_0 I$ with $P_0=32000$ Pa. Use the smooth join outside to the surrounding gas, reaching the finite taper inside $4.536<R<5.541$, $|Z|<.144$ m. This uses 5400 active **nominal principal turns** with transform between .000031 and .000036 under their hypotheses. Leads, return connections, fabrication and real pose matter. The reference tube fits strictly inside radius .06840 m by the .000022 m axis estimate and actual sample formula.

In any compact subset of the open solid take any smooth solenoidal $b$ and symmetric divergence-free $L$, supported there. Put
$$
 \begin{aligned}
 \mathcal T(Y)&=(|Y|^2 I/2-Y\otimes Y)/\mu_0,\\
 B&=C+b,\qquad J=\operatorname{curl}b/\mu_0,\\
 \Pi&=P_0 I+\mathcal T(C)-\mathcal T(C+b)+L .
 \end{aligned}                                                     \tag{1}
$$
There are nonzero choices in every open subset, for instance a curl and $L=(\Delta I-\nabla^2)h$ for a scalar bump $h$. Use sufficiently small $C^3$ norms. The Maxwell identity gives $\operatorname{div}\Pi=J\times B$ exactly. Outside retain the original field and stress. No current sheet occurs. The complete cut contribution of $J$ is zero by Stokes. Local peaks increase by at most $\|\operatorname{curl}b\|_\infty/\mu_0$ and unsigned cut integrals by at most this times the area of the support section. The enclosed change on any cut is the marked circulation of $b/\mu_0$ on its boundary.

This freedom requires realization by particles. Prescribing a field in (1) supplies no actuator. The inverse below does not require nested magnetic surfaces.

## 3. The three rates in the same inverse

Take heating120 with its constant corrected electron dipole. At this base, spatially uniform throughout the solid, $\dot J=0$. The total particle stress derivative, including all product contributions and gravity, is a constant matrix. Indeed the magnetic torque on any radial population vanishes, and on an odd population its integral against even stress vanishes by parity. In particular the spatial variation of $C$ causes no variation of this matrix. All unmodified ion fluxes are zero and the corrected electron flux is zero by construction.

Our ten real rate rows consist of the three charge currents, six components of the laboratory stress summed over particles including neutrons, and one scalar. For H take the smooth test of heating120 §3 in pressure units. For D–T take the actual fitted power density for product inputs with the kernel $k$ including relative flux. Its linearization has weights, up to the positive release constant,
$$
        U_D(u)=\int k(u,w)F_T(w)\,dw,\qquad
        U_T(w)=\int k(u,w)F_D(u)\,du.                              \tag{2}
$$
These weights test the two kinetic equations. Preserve the complete fitted rates of production of all products in calculating the stress. Nuclear events at this launch involve no electrons. Varying the electrons changes the ion collision rows, even though it does not change the initial value of either scalar.

Apply the velocity-plane construction of inverse120, with the following refinement. Perturb **only D** on the nuclear branch, only H on the other. Besides number and stress keep each ion's zero mean velocity, momentum, energy and all the magnetic rotation coefficients of $J$ and $\Pi$. For H preserve also the energy flux of the smoothly cut population. These are finitely many linear moments. Use a perturbation and its reflection with equal weights to keep the law even. The smooth restorations for even moments may be symmetrized. In choosing the planes avoid coincidences also with their reflected centres. Equivalently select tests on any open hemisphere. The rate weight has an isolated singularity of the indicated type at each selected centre regardless of the second perturbation elsewhere.

These changes leave the base stress rate spatially constant. The scalar has no magnetic variation. On H this is radial invariance. On D–T the T distribution stays radial and $U_D$ is radial, so neither rotation changes the product integral. The small change of the ion partners in the gravity correction is allowed. The current-rate contribution of an electron dipole is still linear by parity of all the even partners. Its small matrix change preserves the inverse of heating120 §6. Restore zero current rate by a constant dipole, preserving all of its stated moment cancellations. Choose the ion changes small enough that the strict numerical bounds in §1 still hold by continuity.

## 4. Independence for a nonlinear reaction observable

All the velocity planes on D–T can be chosen within a ball about zero small enough that no two momenta there with their respective normalized units have invariant excess as large as .5 keV. Thus the kernel $k$ vanishes on the product of that ball with itself. Put all the nonsmooth ion perturbations there. Smooth moment restorations may extend farther.

The weight $U_D$ is real analytic even though the fitted cross section has two formulas and endpoints. In the deuteron frame write the other normalized momentum as $w'$, $b'=\sqrt{1+|w'|^2}$. The invariant measure gives $dw/b=dw'/b'$. The angularly averaged partner weight is proportional before integration to
$$
   a^{-1}\exp[-(a b'+u\cdot w'-1)/t_T] .
$$
All remaining factors including $\sqrt{(b')^2-1}$ and the cross section are fixed in the compact $w'$ region of the fit. Local analyticity follows under that integral. The positive weight tends to zero as $|u|$ tends to infinity and is therefore nonconstant on every open ball. The same change of variables shows $U_T$ is smooth near each selected centre, since the nonsmooth D part gives zero there. Even away from these centres its derivatives through the needed low orders are bounded by polynomial weights, uniformly during smoothing, by differentiating the transformed partner. The part separated from $u=w$ contributes a smooth electron rate weight locally. Hence the jump tests still apply to (2).

In (3) of inverse120 the current row gives the gradient of a constant vector dotted into $z=u/a$, times a nonzero charge-to-mass difference. It is even. The scalar gradient on the selected ion is odd and nonzero somewhere in the ball, on H by choosing the ball below 118 keV. The stress gradient difference vanishes. Thus the first test separates the vector and the scalar. For (5) the common function is proportional to $u^t A u/a$ for symmetric $A$. On a ball this equals a linear combination of $1,u,a$ only for $A=0$, by parity, spherical symmetry and $|u|^2/a=a-1/a$. This proves full rank with finitely many distinct centres in the ball. The selected first differences are independent of the D perturbation because $U_D$ uses only the unchanged T.

The small electron dipole is smooth and changes no singular coefficient. Restore it also after smoothing the kinks. The convergence argument of inverse120 §5 includes the first two derivatives of (2). There are now ten smooth compact electron directions giving a nonsingular matrix on smooth positive ion data.

## 5. Give the electrons all the required moments

Keep the ions uniform throughout this solid. First realize the change of electron current $J$ and the change of stress $\Pi-P_0 I$ by smooth compact momentum corrections preserving number. The linear rows $1,v_e,p\otimes v_e$ with the independent symmetric entries have no dependence on an open ball. Indeed parity gives the vector part and the remaining independence follows by varying radius and direction. Use a Gram matrix in any positive bump. The resulting preliminary gas differs smoothly and by a small amount in the required derivatives.

Choose the ten rate directions in §4 to preserve these same linear rows, electron energy and momentum, and the following additional electron moments.

* For each current and stress row keep the three flux components, and the tests of the momentum gradient against the gravity force and against rotation by each Cartesian field component.
* There is no electron transport weight for (2) or for the H scalar. The ion distributions and their fluxes are fixed during this electron solve.

These are constraints on the **second correction**. The first correction has already supplied all streaming and magnetic contributions and they are included with their signs. In particular do not discard the derivatives of the prescribed current or stress. The ten remaining rates have no spatial derivatives of the ten unknown amplitudes. Their Jacobian in these amplitudes at zero field change is the common invertible matrix of §4, independently of position. Use the local inverse at every position, requiring all ten rates to equal their spatially constant base values. The rate map in the amplitudes is a polynomial of degree at most two. The small perturbation of its coefficients and the prescribed residual are controlled in $C^1$ by the $C^3$ sizes in (1). This gives a common solution on the small branch, vanishing off the support, with the stated finite derivative bounds. Positivity follows by compact momentum support of all changes.

The initial current flows entirely in the electrons. On the joining collar use the **unchanged uniform modified laws** from §3 wherever the inner law occurs in the blend of gas93 §3. They have precisely the charge, current and stress of the original constant gas. The ions carry zero current on both sides and the electron mean velocity times density is exactly $-j_p/e$. Its divergence vanishes. Thus every species number flux at launch is solenoidal or zero. A blend of two gases with only matching net currents would have needed an extra check.

## 6. The field outside the core matters to the second test

Use $E=0$ everywhere on D–T. On H let $h(R,Z)$ be a smooth cutoff equal to one near the support of $-J_{\rm d} e_\phi$ from volume92 §1 and zero outside a slightly enlarged neighborhood. This current is supported in $|R-4.68|,|Z|\le .144$ m. The support of $h$ is disjoint from the tube $r<.12$ m of geometry93. It is separated from the winding, processing and conducting matter. Use at preparation only
$$
           E=V_*\, h(R,Z)e_\phi/R,\qquad V_*=.0005\ {\rm V}.
$$
This field is solenoidal, supported away from the axis and has finite energy. It is initial Maxwell data. Its curl changes $B$ at once on the transition, with the full Faraday law retained. There is no applied transformer voltage and no prescribed persistence of this electric field. Its physical creation and compatibility with the vessel remain to be established. A comparison with this datum is not a demonstrated hardware operation.

In the support region the remaining magnetic change is toroidal and produces poloidal current. The additional changes of geometry93 and (1) are away from the support. The mechanical electric force density is zero everywhere initially by neutrality. Ampère gives $\partial_t E=0$ initially with the specified conductor data and no induced current. Using $I=\int J_{\rm d}\,dR\,dZ$,
$$
                 \int j_p\cdot E=-2\pi V_* I .
$$
This is a single electrical work term. It is between $-54.70$ and $-54.66$ W. Gravity integrated against the complete particle velocity flux contributes zero by the compact solenoidal fluxes and uniform acceleration. There are no nuclear events in the pure H reference, no initial marks or other launch inputs and no initial outgoing material flux. Hence the initial positive loss equals $2\pi V_* I$. Thermal exchange is internal to the charged account. The gas can initially heat its protons and lose energy globally at the same time. All actual radiation and other omitted debits still need to be measured or bounded.

## 7. What the dynamics enforce

Use [stability101](stability101.md) §§1–2, [wall92](wall92.md) §13 and boundary90 §6 for the short all-space evolution, with fixed currents, static conductors initially at rest and bounded processing at positive clearance. Use their prescribed reactions and material laws, the full ordered reference collisions with products, initially empty material populations and stationary commands. Take the shorter time before new commands or material encounter. All particle speeds are at most $c$ and collision and event terms are local in space. Choose the initial electric cutoff with the same separation. Outside the gas the stationary field already solves the initial curl equation with the fixed winding. No incoming radiation is added.

The local existence argument there also permits §6. Smooth the solenoidal electric field by the common compact spatial convolution. This preserves Gauss. In the time-independent trial comparison the additional initial Faraday residual is a bounded smooth curl. Its prescribed field forcing and the kinetic force bounds cost finite constants in the same scalar inequality. No spatial derivative of the actual field is used in that comparison. The new electron and ion laws add uniformly bounded first spatial and first two momentum derivatives in the same weight. The small ion smoothing has been **fixed**, before the compact spatial perturbations vary. The old edge is unchanged. Thus the weighted sup differences of gas and fields from launch are $O(t)$ on a common short interval in the weak time representatives, including the $a^{20}$ momentum weight for particles.

Write $O_w(t^k)$ for the corresponding order against any fixed smooth compact spatial test inside the solid. The kinetic moment equations then give
$$
 \begin{aligned}
 j_p(t)&=j_p(0)+O_w(t^2),\\
 \Pi_{\rm all}(t)&=\Pi_{\rm all}(0)+t A_0+O_w(t^2),\\
 E(t)&=O_w(t^3),\qquad B(t)=B(0)+O_w(t^4).
 \end{aligned}                                                     \tag{3}
$$
Here $A_0$ is the constant particle stress derivative of §5. To verify the remainders integrate derivatives onto the fixed tests. The paired terms of (1) in inverse120 are integrable against the weighted particles, and the product difference costs $O(t)$ in the time integrand. The same holds for first energy growth of the test on an event by bounded flux kernels and energy conservation. Streaming and field work have the same bound. For Maxwell first obtain $B(t)-B(0)=O_w(t^2)$ by Faraday. Subtract the initial Ampère identity and then use Faraday again.

For the full momentum density $g_{\rm tot}$ including neutrons and field, take any compact vector test $X$ there with $\int X=0$. Then
$$
             \int X\cdot(g_{\rm tot}(t)-g_{\rm tot}(0))=O_X(t^3).
$$
Indeed the initial stress divergence vanishes. The first derivative of the particle stress is constant. The Maxwell stress differs by $O_w(t^2)$ using the linear terms of (3) and quadratic $O(t)$ sup differences. For gravity the initial rest mass density is constant and its initial derivative constant by zero number divergence and the uniform ion event rates. Its remainder is $O_w(t^2)$ by the same moment argument. Apply total momentum conservation. This identity follows locally for the bounded weak fields too, by spacetime mollification of Maxwell and passage in the locally square-integrable products. No bound on $DX$ uniform over shrinking cuts is implied.

## 8. The signs survive on a moving gas

For each smooth nonnegative spatial test compactly supported inside the solid, normalize its integral to one. In those averages the fitted power density $p_f$ or the smooth trial pressure $p_h$ has
$$
             p(t)=p(0)+s\,t+O_w(t^2)
$$
with $s$ the positive rate in §1. For (2) expand the product about launch. Both linear terms are smooth fixed momentum tests against the evolving gas after the final smoothing. The cross remainder costs $O(t^2)$ by the two weighted sup bounds. Angle or energy jumps in the **fit** do not have to be differentiated. In the H case the local energy flux of the smoothly cut protons is $O(t)$ from zero. Removing the local boost decreases the trace only by $O(t^2)$ since their energy is uniformly positive and stresses bounded. For example diagonalize the mixed time-space tensor near zero spatial energy flux. The timelike eigenvalue is simple and separated from the nonpositive spatial ones, with vanishing linear change from the off-diagonal entries alone.

The expansion gives the same derivative in the sharp fixed sample with remainder $o(t)$. Approximate its indicator in spatial absolute integral by smooth tests inside the solid. The pointwise difference quotient is uniformly bounded by the weighted sup estimates. Pass first to small time, then to arbitrarily close approximation. Thus the half cubic metre D–T integral starts above 3000 W with derivative above 200 W/s. The half cubic metre H average starts above 14300 Pa with derivative above 1000 Pa/s. Both exceed launch for all sufficiently small positive times, on the respective solutions. The bound concerns this sample. Outside changes can alter the total power derivative.

For the trial H split credit the protons through 120 keV. Its rest-frame trace dominates the smooth undercut. In any inertial frame the added particles have nonnegative spatial trace, and the zero-energy-flux frame minimizes that trace by Lorentz invariance of the four-trace and minimization of energy density. The experimental identification of thermal protons under the standard is independent of this comparison.

## 9. Inventory, response and limits

On H, before (1) is applied, the charged kinetic stock $W$ exceeds 24000 J already on the sample at launch by $p\cdot v<2K$ for nonzero momentum, the trace $3P_0$ and the sample volume. Equation (1) can change that trace. The strict margin persists by continuity of the sample energy in the weighted distribution norm for sufficiently small perturbations, after both corrections. Keep the whole stock including all of the taper. Thus for a sufficiently short common interval $W>23900$ J and at the provisional threshold
$$
 \frac{b_c^{\rm trial}W}{3.06\,10^{21}}>695\ {\rm W},\qquad
                    54<P_{\rm loss}^{\rm model}<56\ {\rm W}.
$$
The first inequality uses $14300/j$ in keV per cubic metre. For the second, global electrical and gravity work stay close by $O(t)$ on common compact supports. No energy touches material in this initial time. Take the positive and negative parts of the two integrated work channels separately. These work functions are continuous. Indeed the momentum tests of velocity give weak spatial continuity of the charged current and each velocity moment by the weak equation and uniform tails. On compact time intervals the currents are bounded in spatial square. The Maxwell fields are strongly continuous in spatial square by the linear energy evolution with these sources, so the work pairing is continuous. Integrate the kinetic energy equation with growing momentum cutoff. The paired collision term cancels in the limit by the weighted bounds and the null direction. This gives the continuous derivative of $W$ with the prescribed signed transfers. Keep the full provenance of electrical energy. After a sign change the positive electrical work enters the source.

For D–T this gives a lower on fitted release during an initial interval. The exact external input would require attribution of every path of energy transfer, including initial stores and the actual winding supply. The local D–T increase and the local H pressure increase are driven by electron cooling. The total plasma does not gain that thermal transfer as a new source. The reserve is finite. No physical Q or R margin has been computed.

Even in this comparison, the constants in the short-time argument and the determinant radius in the magnetic solve have no certified useful sizes. The entire fresh installation problem, physical discrepancy, stability and controls in joint120 remain open. Saturation of a finite set of kinetic rates has no implication of a flat full distribution, nor does it provide the cost of holding those moments over the required clock.
