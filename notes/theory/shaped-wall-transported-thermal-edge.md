# A collisionless layer realizing the complete low-incidence wall history

| Field | Value |
|---|---|
| ID | N-421 |
| Kind | Positive finite-time kinetic construction with a specified inner inflow |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-220 shaped guide, N-275 magnetic streaming, N-285 material readout, N-404 nominal pressure, N-417 and N-419 time-dependent wall spectra |
| Requires | A smooth static shaped guide and specular fixed material, zero electric field and collision rate in the D/e layer, the N-419 uniform momentum cutoffs, and the constructed initial and incoming inner-cut data. |
| Produces | A strictly positive collisionless solution on a layer of finite positive thickness for the full 1.5 s gate, with the prescribed physical material trace, both thermometers below 100 eV and gross incidence below 475 W/m². Quantitative particle and energy supply estimates are given on the actual inner cut. |
| Status | The signed-distance flight construction and weak transport integral are analytic. Lean checks the transverse first crossing, compatible trajectory assignment and occupation, trace moments, flight error and net stock transfer. |
| Last updated | 11 December 2026 |

The N-419 low-incidence spectra extend off the material as an **actual collisionless Vlasov solution** on a nonzero gas layer of the prescribed shaped vessel. Its wall pressure follows the nominal core for the entire 1.5 s gate, and its gross charged incidence stays **below 475 W/m²**. The construction specifies the initial distribution and the incoming distribution on the inner cut. It gives a boundary condition that the rest of the vessel would have to supply. [Wall spectra and their two cutoffs](shaped-wall-grazing-thermal-trace.md) · [Time-dependent core pressure](shaped-wall-full-buffer-tracking.md)

## A nonthermal material contact must cross the inner cut

For \(s=e,D\) write the N-419 physical wall law as \(F_s(t,y,p)\) and its fixed isotropic matched Maxwell–Jüttner law as \(M_s^*(|p|)\). The whole trace is specular, strictly positive and smooth in wall position and momentum. Its time dependence is Lipschitz on the compact gate. There are finite \(R>0,\epsilon>0\) independent of time, position and species such that
\[
 F_s=M_s^*\quad\text{on}\quad
 \{|p\cdot n(y)|\le\epsilon\}\ \cup\ \{|p|\ge R\}.                 \tag{1}
\]
Fix this pair before selecting the layer thickness. Retain the actual guide \(B=H(x)\), set the electric field and local collision rate to zero, and include only D and electrons in the layer. There are no D–T events there. A magnetic flight obeys \(\dot x=v_s(p)=p/(\gamma m_s)\) and \(\dot p=q_s v_s\times B(x)\). Its momentum radius and kinetic energy are invariant. Elastic specular reflection preserves both. [Original positive thermal strip](shaped-wall-grazing-thermal-trace.md) · [Reflected trajectories on the shaped vessel](shaped-wall-characteristic-aperture.md)

Let \(z\) be signed distance positive on the gas side, and choose a smooth normal neighborhood \(|z|<\rho\) with nearest-point projection \(\pi\). Use a slightly smaller neighborhood for bounded derivatives and a smooth extension of the magnetic guide if needed to continue a free flight for the geometric comparison. Choose \(\rho\) small enough that parallel areas and the normal volume Jacobian differ by factors between \(1/4\) and \(9/4\) relative to the material. Set
\[
 a=\min_s \frac{\epsilon}{m_s\sqrt{1+(R/(m_sc))^2}}>0,
 \qquad K>0,\qquad
 K\ge c^2\|\nabla^2z\|_\infty+
       \max_s\frac{|q_s|\,c\|B\|_\infty}{m_s}.
\]
Indeed \(z''=v^T\nabla^2z\,v+\nabla z\cdot\dot v\) and \(\dot v=q_s v\times B/(\gamma m_s)\). At an active contact, meaning \(F_s\ne M_s^*\), the inward normal speed is at least \(a\), both just after specular reflection going forward and just before the hit traced backward. The backward comparison uses reverse time along the actual magnetic solution. Choose any positive \(d\) satisfying
\[
 d<\min\{\rho/4,\ a\rho/(8c),\ a^2/(4K)\},\qquad H=2d/a.        \tag{2}
\]
The parallel surface \(\Sigma_d=\{z=d\}\) is the inner cut. Along either free leg from the wall, changing time orientation to point into the gas, \(z'(u)\ge a-Ku>a/2\) for \(0\le u\le H\). The short arclength keeps the comparison inside the chosen smooth neighborhood. From \(z(0)=0\) and \(z(H)\ge d\), continuity and strict growth give a transverse first crossing of \(\Sigma_d\) at \(0<\tau\le H\). The same proof, with distance decreasing, takes any point \(0\le z\le d\) of normal speed at least \(a\) toward the material in time at most \(H\), before it can leave through the inner cut. [First-crossing proof in Lean](../../PlasmaLean/Design/TransportedThermalEdge.lean)

Thus a trajectory segment stopped at its two inner exits and containing an active specular material contact contains **no other material contact of any kind**. The two one-sided momenta at that contact form one event and have the same prescribed value. The absence of an intervening thermal contact is important: preserving a nonthermal value all the way to a second prescribed thermal hit would also violate the boundary data. Neither the curvature nor the size of a typical device is approximated by a plane in (2). The permitted \(d\) may be extremely small for the N-419 choice of \(\epsilon,R\); (2) establishes a positive continuum thickness and supplies no engineering-scale lower bound.

## Construct the time-dependent solution and its inflow

Extend \(F_s\) to all times by holding it constant before ignition and after shutdown. This preserves all population bounds and is Lipschitz, sufficient for weak transport. Use complete spacetime trajectories in \(0<z<d\), continued through the specular material and stopped whenever they reach \(\Sigma_d\). If the segment visits an active contact \((t_w,y,p_w)\), set
\[
                          f_s(t,x,p)=F_s(t_w,y,p_w)
\]
along **both** legs. On every other phase point use \(M_s^*(|p|)\). The first-crossing result makes the assignment single valued. In particular, rays trapped near grazing can be assigned their isotropic background without tracing their infinite return histories. For the initial condition take the restriction of this function to \(t=0\). For particles entering the layer at \(\Sigma_d\), take its incoming trace there. Equivalently follow the prescribed-field flight from an entering point to any wall contact in time \(H\); use its prescribed value if active, and the radial background otherwise. One can prepare these two data from the given gate history ahead of the pulse. The outgoing distribution at the inner cut is then the result of forward transport through the layer. Some trajectories starting at \(t=0\) or entering shortly before shutdown use the extended wall data. [Trajectory-factorization and positive extension](../../PlasmaLean/Design/TransportedThermalEdge.lean)

Here is a verification of the weak equation that avoids regularity assumptions on indefinitely grazing rays. The compact perturbation \(F_s-M_s^*\) is supported away from grazing and the infinite momentum tail. Flow from its supporting wall parameter triples, using the incoming leg in reverse time and the reflected leg in forward time until their transverse inner exits. On this set the flight time and phase coordinates are smooth locally. One may enlarge the support to \(|p\cdot n|>\epsilon/2,\ |p|<2R\) and reduce \(a,d\) accordingly to have open flow charts with a margin. Distinct contributing contacts have disjoint interiors of their legs in spacetime by uniqueness and (2). On every such chart the perturbation is constant in flight time. Liouville measure in boundary-flight coordinates has factor \(|v\cdot n|\,dt_w\,dA\,d^3p_w\,du\), since the phase vector field \((v,q_s v\times B)\) is divergence-free. The momentum divergence vanishes by symmetry of \(\partial_p v\) and antisymmetry of the cross product. Integrate a weak test derivative with respect to \(u\) separately on both legs. The two material terms cancel for specular test functions by reflection, which preserves the crossing measure and \(F_s\); the remaining ends are exactly the specified initial, terminal and inner-cut traces. Outside these charts the global radial \(M_s^*\) solves the equation exactly. This gives a nonnegative weak solution with the physical specular trace, even if other rays of the vessel graze the wall. Smoothness on the transverse charts and agreement with the background near grazing identify the strong incoming trace for the material readouts. [Magnetic transport and physical flux measure](shaped-wall-characteristic-aperture.md)

Both possible assignments are strictly positive. The electron bound \(f_e\le2/h_{\rm P}^3\) holds throughout by the same bound on \(F_e,M_e^*\). At each material point and each gate time the trace is precisely \(F_s\), including the thermal part of (1). Thus \(n_e=n_D=3.00\times10^{22}\ {\rm m^{-3}}\), the current vanishes there and each species has the specified fixed kinetic-energy density \(n e_0 u_s,\ 149.8<u_s<150\) eV. The two raw pressure temperatures agree, stay below 100 eV and give total pressure \(h(t)\). The full physical one-way incident heat, summed over D and electrons, is below 475 W/m². The wall is specular and stationary, so its signed energy and species fluxes are zero. The incidence bound uses the incoming flux before reflection.

## Startup and transfer through the inner cut

Let \(A\) be material area and \(V_d\) the physical volume of this collar. There is a constant independent of \(d\) and of the prefix end time such that throughout the closed gas layer
\[
 |f_s(t,x,p)-F_s(t,\pi x,p)|\ \le\ C_s d\,{\bf1}_{|p|\le R}.       \tag{3}
\]
To see this, if the transported value is active then its defining wall hit is within \(H\). Use the one-sided contact momentum on the same free leg as \(p\), with no intervening reflection. The times differ by at most \(H\), positions \(y\) and \(\pi x\) by at most \(d+cH\), and momenta by at most \(|q_s|c\|B\|_\infty H\). Smoothness on the compact momentum support gives Lipschitz bounds for these three differences with their respective physical units; smooth dependence on the embedded compact wall gives a Euclidean local bound. If the transported value is thermal but \(F_s(t,\pi x,p)\) is active, then \(|p\cdot n(\pi x)|\ge\epsilon\) and \(v\) at \(x\) has absolute signed-distance speed at least \(a\). Follow the leg toward the wall, in the appropriate time orientation. It reaches a contact by \(H\); that contact must have thermal data since the assigned value is thermal. The same triple comparison establishes (3). When both values are thermal, or \(|p|\ge R\), the difference is zero by radius conservation. If the wall time, position and momentum Lipschitz constants are \(L_t,L_y,L_p\), the bound on the active legs is \(d[L_y+2(L_t+cL_y+|q_s|c\|B\|_\infty L_p)/a]\). The constants can grow as the transversality margin shrinks. [Moment and flight bounds](../../PlasmaLean/Design/TransportedThermalEdge.lean)

Integrating (3) against any of the finite-radius weights \(1,K_s,v_s,p_i v_j\) bounds the deviation of its gas moment from the nearest wall moment by \(O(d)\) uniformly on the whole pulse. In particular both the local charge and current differ from zero by \(O(d)\), and the raw scalar pressure from \(h(t)\) by \(O(d)\). These are convergence estimates as the collar shrinks. For the charged startup stock, this proves
\[
 S_{\rm kin}(0)= V_d\,n e_0(u_e+u_D)+O(d^2A),\qquad
 1.44\times10^6 < n e_0(u_e+u_D)<1.4420\times10^6\ {\rm J/m^3},
\]
where \(u_s\) are numerical eV and \(e_0=1.602176634\times10^{-19}\ {\rm J/eV}\). The whole stock, including the isotropic tails, is counted and \(V_d\le(9/4)dA\). For every finite \(d\) it must be charged to the actual startup account when paid by the plasma preparation. [Whole-device absorbed energy account](shaped-wall-exterior-burn-budget.md)

For each species, and for its kinetic energy separately, the volume stock at every \(t\) equals the same time-independent reference density times \(V_d\) up to \(O(d^2A)\). Magnetic streaming does no work and specular reflection has zero net transfer. Hence the **absolute value of the signed cumulative transfer** through \(\Sigma_d\) over any prefix is at most \(O(d^2A)\), from the difference of these two stocks. There is also a bound without cancellation between different times or points on the inner cut. The normal to a parallel surface is, up to orientation, \(n(\pi x)\), and \(F_s(t,\pi x,p)\) has zero signed number and energy flux across this normal by specularity. Integrating (3) against \(|v_n|\) or \(K_s|v_n|\) gives an \(O(d)\) bound on the absolute local net flux. Its integral over inner area and over any prefix of length \(t\) is \(O(tdA)\). Incoming and outgoing one-way flows individually can stay large. The small net budget does not establish that the rest of the vessel can deliver the precise incoming phase distribution.

This construction uses a collisionless edge and a prescribed guide. It realizes the target **at the material** with exact kinetic transport on a finite open region. The interior \(O(d)\) errors in charge, current and pressure still have to be eliminated for exact self-consistent Maxwell fields and scalar equilibrium there. A complete device must also match both directions at the inner cut to its reacting and thermalizing bulk. A returning-flight test requires the indicated deeper gas on the physical return arcs. [Returning thermal population](shaped-wall-returning-thermal-floor.md) · [Variable-target thermal refill](shaped-wall-variable-target-refill.md) · [Original finite-pulse conditions](shaped-wall-protected-pulse-performance.md)

## Exact pressure inside this layer

For the stated interpolation between two fixed wall distributions, the characteristic solution fails exact scalar force balance in every collar of positive thickness during every open operating interval. Its material pressure and heat readouts continue to hold. A separate initial loading realizes those material readings without an inner cut. [Flight-time proof](shaped-wall-pressure-clock-rigidity.md) · [Closed initial loading](shaped-wall-kinetic-annular-extension.md)
