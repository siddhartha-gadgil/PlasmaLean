# Independent audit 121. The axis and a diffuse sheet

## 1. What follows from the manuscript inputs

Page numbers are printed pages in Gadgil and Pingali, *A stellarator model with finite coils and an ideal energy minimum*. This deduction uses their analytic existence and uniform estimates as inputs. I have not independently reconstructed all prior theorems or verified a formal certificate. Theorem 1.1 on p. 5 and the discussion on p. 6 distinguish the total field from the coils. The signed currents on pp. 9, 44–46 give neither pointwise current control nor an immediate coil-only transform. A stronger axis statement follows on the small-parameter family for their own coil class.

Use Theorem 2.1 p. 8 and §2.3 pp. 12–14, fixing the pressure levels \(p>q>0\), permeability \(\mu>0\) and the inner torus. Retain a sequence \(t\downarrow0\) of Lemma 2.3 p. 12 and choose
\[
t=\mu p/\ell^2,\quad\lambda^3=\mu(p-q)/\ell^2,\quad
s=\mu q/\ell^2,\quad\ell=\sqrt{\mu(p-q)}\lambda^{-3/2}.
\]
For \(Y=B_0^*/\ell\), the first jump divided by \(\ell\) is \(O(\lambda^2)\) in sup norm by the uniform estimate on \(Z\) just below (2.4) p. 12. This uses more than the small meridional period. For the outer jump, the middle coefficient \(b_*\) is \(O(\lambda^2)\) by (2.4). The second torus has bounded area and inverse metric by the common strip estimate at the top of p. 13. The increments selected in Lemma 2.5 p. 14 can be as small as needed at each fixed \(\lambda\).

After subtracting the middle potential, the relative meridional coefficient at the cancelling root is \(-b_*\). By the first paragraph of p. 14 the relative derivative \(P\) differs from this coefficient by \(O(\vartheta^2)=O(s)\) uniformly. Its other derivative is \(-H_x(z,P)\) by the Hamilton–Jacobi equation of p. 10 with the new relative Hamiltonian on p. 13. Since \(H_x(z,0)=O(s)\) and its momentum derivative is uniformly bounded near zero, this too is \(O(\lambda^2)\). Both traces are tangent. Using the inverse metric, both physical field jumps therefore satisfy
\[
 \|[B]\|_\infty=O(\ell\lambda^2)=O(\sqrt\lambda).
\]
For each retained \(\lambda\) first choose the surfaces and wall. Then use the arbitrary approximation accuracy and solution continuity of §3, especially Proposition 3.8 pp. 20–21, to make the corrected surface charts arbitrarily close in \(C^1\), the pulled back traces within \(\sqrt\lambda\) and the core fields within \(\sqrt\lambda\) on a fixed compact tube around the unit circle. No correction radius uniform in \(\lambda\) is required. By nesting and small deformation this tube and a slightly larger one have positive distance from both sheets uniformly.

## 2. Coil-only axis in the fixed cylindrical frame

Write \(H\) for the Biot–Savart field of the coils. In the equilibrium there is no additional wall sheet. The exterior solution is \(H+\nabla v\) including through the coils, see pp. 5–6, 20–21. Thus the whole-space distributional curl of \(B-H\) consists of the two surface terms \(n\times[B]\) with normal pointing from minus to plus. Their sum is solenoidal. The whole-space Biot–Savart integral of this sum agrees with \(B-H\), since the difference is a harmonic distribution decaying at infinity. This also follows by the finite energy uniqueness argument. The bounded surface areas and separation give \(O(\sqrt\lambda)\) for that integral and its first derivatives in the smaller tube.

Interior harmonic estimates applied to the core difference on nested tubes now give \(H/\ell=Y+O(\lambda^2)\) in \(C^1\).

On p. 9 the azimuthal component of \(Y\) on \(R=1,Z=0\) is \(h=2-\cos\phi>0\). For transverse displacement in \((R-1,Z)\), multiply by \(\sqrt h\) and rotate the coordinate axes through \(3\phi\). The resulting matrix
\[
 A=\begin{pmatrix}0&11/2\\-1/2&0\end{pmatrix}
\]
is conjugated by \(\operatorname{diag}(\sqrt{11},1)\) to clockwise rotation generator of frequency \(\sqrt{11}/2\). The return has trace \(2\cos(\pi\sqrt{11})\in(-2,2)\), determinant one and no eigenvalue one. Its **lift** in the fixed frame counting counterclockwise turns in \((R-1,Z)\) is \(3-\sqrt{11}/2\) turns per increasing azimuthal turn. The positive periodic scalar has no argument, the fixed positive diagonal conjugation alters cumulative angles by a bounded error and the moving axes contribute three turns.

For \(H/\ell\) the one-turn map is \(C^1\) close in a smaller section by continuous dependence, with azimuth strictly increasing. Its fixed point persists by the implicit function theorem. Its derivative preserves the magnetic area at the fixed point, so det is one and the strict trace bound persists. The elliptic matrix has a continuous local choice of oriented conjugating basis and angle. The one-turn path of derivative matrices is uniformly close as well. Hence the integer choosing the lift locally remains constant, by continuity of the angle along the path and comparison with the conjugated rotation. The change of basis contributes bounded angular error under iteration. The coil-only axis transform thus tends to \(3-\sqrt{11}/2\), in particular it is nonzero. This does not prove physical installation, finite-volume retention or a uniform twist gap.

The cost is explicit. With the manuscript length and fixed pressure normalization the on-axis field rises as \(\ell h\). It eventually violates any fixed finite plasma field bound in those units. Rescaling the field by \(1/\ell\) requires rescaling pressures by \(1/\ell^2\). A fivefold rotationally periodic field cannot approach this \(Y\) uniformly on the unit circle, since \(2-\cos\phi\) differs at \(0,2\pi/5\). This last test applies only to exactly periodic windings without symmetry-breaking leads or errors. The circular-coil class and adjustable wall are separate from fixed47 and fixed48. None of these conclusions is an exclusion at moderate values or for other reference fields.

## 3. Smoothing and the stress residual

A normal-only moving-frame convolution does not commute with Cartesian divergence in a curved collar. A radial Cartesian mollifier \(K_h\) of support radius \(h\) preserves solenoidality and, for the field \(B_h=K_h*B\), gives exact recovery beyond the layers by the harmonic mean property in the coil-free region. Glue there before reaching windings. For \(T(B)=(|B|^2I/2-B\otimes B)/\mu\), \(S=P I+T(B)\), write averages with bars. Then
\[
 \bar S-T(\bar B)=\bar P I+(\operatorname{tr}C\,I/2-C)/\mu,\qquad
 C=\overline{B\otimes B}-\bar B\otimes\bar B .
\]
Retaining only the scalar terms gives the spurious total divergence \(\operatorname{div}C/\mu\), unpriced by a small layer volume. Even on a flat outer face with constant tangential traces, inside fraction \(\theta\) and jump \(b\), the correct stress eigenvalue along the jump is \(\theta[q-(1-\theta)|b|^2/(2\mu)]\). A large turning angle can make it negative. The small-jump family avoids this for fixed positive \(q\) and sufficiently small \(\lambda\), at the field cost above.

The raw tensor also carries spurious exterior stress even where \(B_h=B\). For symmetric \(L\), the double curl with components \(\epsilon_{ik\ell}\epsilon_{jmn}\partial_k\partial_m\) on entries \(\ell n\) satisfies
\[
 \operatorname{inc}(\operatorname{tr}L I-L)
 =\Delta L-2\operatorname{sym}\nabla\operatorname{div}L+
 I\operatorname{divdiv}L=\mathcal L L.
\]
Hence subtract \(\operatorname{inc}[\chi(\operatorname{tr}L I-L)]\) from \(\bar S\), with \(L=H_h*T(b_+)\), \(\Delta H_h=K_h-\delta_0\) compact radial and \(b_+\) a smooth enough extension of the exterior field. Local harmonic scalar potentials with homogeneous Neumann data and the stated face regularity give the needed boundary derivatives. Keep \(\chi=1\) through the vacuum until gluing and taper on the plasma side. Any vacuum taper before gluing risks reintroducing the exterior error. With \(\chi=1\) on a vacuum ball the result is exactly \(S\).

Near the outside edge mere \(O(h^2)\) accuracy is insufficient. For radii \(r\ge h/2\), two radial integrations from \(h\) give \(|H_h(r)|\le Ch^2 K_h(r)\) for a nonincreasing radial profile. If the signed distance is at least \(h/2\), all inside contributions have these radii. Both \(\Delta b_+\) and \((\Delta-\mathcal L)T(b_+)\) vanish on the outside. Their \(H_h\) convolutions therefore cost \(O(h^2\theta)\), also true on the rest of the layer by \(\theta\gtrsim1\) there. Subtracting the smooth exterior continuations in the remaining averages and expanding the inside contributions about the nearest face gives the sharp uniform residual
\[
 \Pi_h=\theta q I+\theta(1-\theta)T(b)+O(h\theta).
\]
The alternative global reference in buildaudit §2 has the same property.

## 4. Two checks on what is gained and lost

I independently checked buildaudit §§1–6. Tangential reinforcement by \((I\Delta-D^2)\psi\) is divergence free and has a potentially negative tail where its primitive is terminated. The factor \(1/R\) there is essential. With the given polynomial kernel the inside fraction near the outer edge is comparable to \((1-d/h)^{k+2}\). This gives the required bound on current divided by pressure. A compact infinitely flat kernel could have a faster divergent logarithmic derivative. The shared velocity law with \(\Gamma^{-1}\) weight gives the prescribed pressure tensor by parity, the odd electron and ion factors cancel total momentum and rest-mass flow, and the weighted second moment \(L\), rather than the unweighted one, is necessary to set the electric current. The layer count grows at least as \(1/h\) for this lift at fixed nonzero jump.

For manuscript (5.1) p. 30 and (5.10) p. 31 the choice \(\gamma=4/3\) gives the tangent lower from relativistic energy at isotropic data by angular Jensen and AM–GM. In the fixed-collar lift the dominant derivative \(n\otimes w\), \(w\perp n\), has square zero, so both transformed momentum and magnetic field are affine along its line. Strict kinetic convexity on a warm inner subcollar yields a squared tangential gradient term, and the Hessian is bounded above after momentum integration by a constant times the lab trace pressure. This justifies the mixed-term absorption in §6 with no frequency truncation. The gain is restricted to the stipulated cotangent lifts over fixed collars.

By contrast the straightened trace calculation in obstruction121 §§1–6 tests arbitrary localized lifts. The plane Fourier minimization gives \(2a/\sqrt{a+|\xi|^2}\), \(a=1+\xi_1^2\). The divergence-free packet satisfies all the asserted graph bounds. Volume preserving transport at unchanged momentum can preserve the integrated collision and reaction costs at launch, while preserving Gauss via its stated field correction. It need not preserve plasma currents on every cut or the initial force residual. I requested clarification of the distinction from unchanged winding currents.

## 5. Independent audit of the current cost

For the sphere estimate let \(M=m_i/m_e\ge1800\), \(x=w^2/c^2=(K_i+K_e)/(m_ec^2)\), \(h=r^2-1\) in the notation of spheres59. From \(s\le E^2\),
\(r-1\le (1+1/M)x+x^2/(2M)\).
Consequently \(h\le2.01x(1+x)(1+x/1800)^2\), and \(h/r^2\le2.01x\) using \(1-1/r^2\le2(r-1)\) for \(x\le1/2\), then the bound one. At fixed sum, \(ab\ge m_e^2c^2(M+x)\), so
\[
 \frac{E^2}{ab}\le\frac{(M+1+x)^2}{M+x}
 \le\frac{(M+1)^2}{M}(1+x/1800).
\]
On each whole sphere the ordinary measure times the signed velocity difference has angular factor \(c E k^2 L^{-1}\omega/\sqrt s\), with sign determined by the species order. Integrate the linear harmonic by parts using \(\Delta_\omega\omega=-2\omega\), \(\|L^{-1}\|\le1\). Cauchy with the production weight of spheres59 gives the price per ordinary pair
\[
 \frac{c^3E^2k^3 h}{4\Gamma r^2\sqrt s\,ab}
 \le\frac{1.5 m_e^2 w^5}{\Gamma}
 (1+x)^{3/2}(1+x/1800)^4 .
\]
Here the squared charge number cancels between the weighted observation and production coefficient. Use \(k\le m_e c\sqrt h\, M/(M+1)\), \(\sqrt s\ge m_e c(M+1)\), \(2.01^{5/2}/4<1.433\). Truncation at \(w\le2.5 S/J\) preserves the spheres.

Use \(N=\max(n_e,\sum Z n_i)\), \(S=(\operatorname{tr}\Pi_e+\sum Z\operatorname{tr}\Pi_i)/m_e\), \(NJ=|\sum Z n_i n_e(\bar v_i-\bar v_e)|\). Then \(\sum Z\int f_i f_e w^2\le NS\), using \(K\le p\cdot v\). Also \(|v_i-v_e|\le\sqrt{2(1+1/M)}w\), and Cauchy with the lab pressure gives \(J^2\le1.001 NS\). The discarded cost in the observation is below \(.57 NJ\) for \(J>0\). The retained Cauchy price uses \(\sum\int f_i f_e w^2\le NS\). Hence the coefficient of \(\Gamma J^7/(m_e^2 S^5 G((2.5S/(Jc))^2))\), \(G(x)=(1+x)^{3/2}(1+x/1800)^4\), is at least \(.43^2/(1.5\cdot2.5^3\cdot1.001)>1/150\). The square-root function for Jensen is convex since the logarithmic second derivative of \(y^{-5/2}G((2.5y/c)^2)^{-1/2}\) multiplied by \(y^2\) is at least \(2.5-5.5/8\), using \(z(1-z)/(1+z)^2\le1/8\). At zero current take the trivial bound. The observed current omits common charge advection on nonneutral data. Keep this contribution in any application to Maxwell. This checks a cost of the reference operator, without certifying the entropy budget or physical collision discrepancy.

## 6. Follow-up checks

The corrected kinetic packet keeps external circulation data without asserting that a complete plasma through current stays exactly fixed. In stress121 §§1–2 the flow-chart adjoint is bounded via the local polar Jacobian given by the turning projection. The annular kernel bound gives an operator of order minus one, hence the claimed half derivative. In §3 the separate mode Cauchy argument uses \(I_k\) and does not require the nondegenerate turning of §1. In §§4–5 the sign in \(\partial_z\langle hd\rangle=\langle j\rangle\) follows from \(d_z=\operatorname{div}_y(db)\) and the determinant formula. The nonlinear multiplier argument uses horizontal derivatives of both \(G^{-1}w_z\) and the derivative of \(1/\det G\) in the matrix variable. The \(C^2\) bound and lower bound on \(\det G\) are essential in that estimate.

The modified electric term (E) in buildaudit §7 follows by change of variables using \(E_0(\Phi(x))\) for the unchanged background, and testing only the difference by the flux pushforward. The derivative in §7 is consistent. The H preparation in §8 has a nonzero Faraday residual and exact current work \(-P_*\) at launch. The temporary smoothing of circular winding current and restoration of its static field is justified only before particle contact on an enlarged empty support with the specified electric response. These assertions do not price preparation or prove the fixed half-cubic-metre sample, hardware or physical gross loss. Both operating goals remain open.

## 7. Matching and budget checks

I checked the new launch upper of buildaudit §9 separately. After scaling species momentum by \(m_s\lambda\), the velocity maps and their necessary inverse derivatives are uniformly regular on the supports, since the speeds are at most \(c/2\) and the normalized stress matrices are uniformly positive. A square bump with odd multiplier at least \(1/2\) gives integrated physical square-root derivative cost \(C\eta/\lambda^2\). At these speeds the Beliaev–Budker matrix is bounded by \(C/|v-v'|\), since the boost factors and ellipsoid distortion stay bounded and \(\sqrt{r^2-1}\gtrsim |v-v'|/c\). Integrating this singularity in the scaled partner ball costs \(C\eta/\lambda\). Summing the two legs gives \(C\eta^2/\lambda^3\). Thus the extremal outer integral is bounded by
\[
 C\int_0^h(\delta/h)^{2k+4}\delta^{-7}\,d\delta=C h^{-6}/(2k-2).
\]
Other layers and joins cost \(O(h^{-6})\) after volume integration. This matches the lower on the specified layers at the initial instant. The sharp input, patch and nonzero jump are fixed while \(h\) shrinks. Exchanging the limits in the jump and the layer width could change the conclusion.

For collision121 (2), \(J f(S/J)\) is the perspective of the convex nonnegative function checked in §5. It extends by zero at \(J=0,S\ge0\), and squaring is convex. Jensen with total measure \(V\) gives precisely one inverse factor of \(V\). The count estimate uses the perspective \(J^2/S\). \(N\) counts the larger sign in elementary charge units and need not equal a particle count for multiply charged species. All weights charging the same budget must be nonnegative and have total overlap at most one, or pay for their overlap. The limiting mobile production is admitted by obstruction119 §§2–4. With the complete comparison constraints of obstruction120 §2 the budgets are \(2.02692\,10^{24}\) and \(1.8885\,10^{24}\) respectively.

I ran the rational checks of scratch/c121/cost.py and independently evaluated the formula with decimal arithmetic via \(y=\mu e\,d P_{\rm eff}/(m b_{\rm eff})\) and \(j=A b_{\rm eff}/(\mu e)\). The pressure variable here is the weighted laboratory trace normalized by the *maximum* volume. For \(b_{\rm eff}>0\) the lower rate and count per exposure second used are
\[
 D_*/T\ \ge\ \frac{\Gamma j^2}{150m^2 A d y^5 G((2.5y/c)^2)},\qquad
 N_*/T\ \ge\ \frac{j}{1.001 y}.
\]
Take the lower electron mass bracket in \(y\), the upper in the prefactor, the upper permeability in both places, and the lower \(\Gamma\) using the upper brackets of \(\pi,\epsilon_0\). The square-root rounding in cost.py increases the denominator. At \(d=10^{-5}\) m, \(A=100\) square metres, \(0.10\) tesla and \(100\) kPa, these give over \(1.88326\,10^{27}\) and \(2.24474\,10^{19}\) respectively. The two allowable exposure times are below 1.076278 and 1.002778 ms. Testing the first rounded thresholds in the full-clock table separately gave production-to-budget ratios over 1.00000472 and 1.00000068 for the two traces, and over 1.0002629 and 1.0003243 for the two jumps. All bisection results used in the table were also tested directly by the rational assertions. Persistence of an actual field jump is a different observation, requiring the signed Ampère terms with the actual trace, endpoints, other currents and absolute charge budget. These exposure bounds transfer neither to the manuscript's coils nor to a generic discharge.

## 8. Kinetic slip and stress121 §§6–9

For smooth fields the flux defect equation follows by differentiating \(J\Omega_t(\eta)\) along the species flow. The source contribution to \(\|\dot R-DU R\|_2\) costs a single factor \(\sqrt{J_*}\) after changing variables. For canonical vorticity the sign in front of \((DU)^tP\) in \(C\) is positive. In components \((U\times\operatorname{curl}P)_i=U_j\partial_iP_j-U_j\partial_jP_i\), so the gradient drops out and Faraday cancels the electric contribution. This requires genuine derivatives of the species moments, positivity of density, and Lipschitz control on the traversed patch for estimates by displacement.

The near-perpendicular Fourier packet in §8 gives the limiting multiplier \(|B|^2|\theta'|^2 r^2\) after choosing \(k\cdot B(z_0)\to0\). At \(\Phi(0)=1\) the weighted derivative cost is at least \(2/\pi\) on each Fourier half-line by Cauchy. Plancherel then gives \(2/\pi^2\), approached by smoothing the cusp and truncating the decaying arctangent profile as stated. The NECESSARY constant \(\pi\sqrt{\mu_0/C}\) in (4) follows with the same horizontal area normalization in both terms. For §9 the parallel curl is \(-|B|\theta'\), which verifies the test sign. Compact cutoffs inside the nonzero-weight region avoid sign discontinuities. The resulting full-clock charge cost requires the same shear estimate through the exposure, a nonvanishing signed remainder after the endpoint and other debits, and the bounded weighted stress assumption. No physical mechanism forces these conditions.

## 9. Revised untruncated current estimate and audit of the 1.504 denominator

This supersedes the cutoff and the numerical application of §§5,7. Those earlier bounds describe intermediate steps of the same investigation. Use \(m=m_e\), \(M=m_i/m\ge1800\) and temporarily measure \(a,b,E\) in units \(mc\) and \(s\) in units \(m^2 c^2\), with \(a\) the electron term. Write \(x=w^2/c^2\), \(t=1+x\). Dividing the exact price in §5 by \(m^2w^5/\Gamma\) gives
\[
 C_{\rm pair}=
 \frac{E^2 M^3 (r^2-1)^{5/2}}{4ab\,s^2 r^2 x^{5/2}}
 =\frac{Mr}{4ab}\left(\frac{MEr}{s}\right)^2
       \left(\frac{1-r^{-2}}x\right)^{5/2}.
\]
Here \(Mr/(ab)=1-\beta_e\cdot\beta_i\le u=\min(2,1+\sqrt{2x/M})\).
Since \(s=1+M^2+2Mr\le E^2\), \(E=M+t\),
\[
 \frac{MEr}s\le\frac{E^2-1-M^2}{2E}\le t .
\]
Also \(r\le t+\delta\), \(\delta=x(1+x/2)/M\). Convexity of \(r^{-2}\) yields
\[
 \frac{1-r^{-2}}x\le \frac{2+x}{t^2}+
 \frac{2\delta}{xt^3}
 =\frac{2+x}{t^2}\left(1+\frac1{Mt}\right).
\]
For \(x\ge2\) the simpler bound \(C_{\rm pair}\le t^2/(2x^{5/2})<0.8\) follows by monotonicity. For \(0<x\le2\) use \(u\le1.05\) and \((2+x)/(Mt)\le1/900\).
Then \(C_{\rm pair}\le1.05(2+x+1/900)^{5/2}/(4t^3)<1.5\), also by monotonicity. Threshold pairs carry zero Lebesgue measure.

Return to SI. A tapered test \((1-w/L)_+\), \(L=2.5 S/J\), loses at most \(1.42 NS/L\) in the signed observation and multiplies the former uniform \(L^3\) price by \((3/5)^3(2/5)^2\). This permits a denominator of 4.5. A sharper argument exploits the *same* sphere for the current, velocity variance and angular dissipation before summing. On a shell in \(dP\,dE\) write
\[
 A=\int F\,d\nu,\quad H_2=\int F|d|^2\,d\nu,\quad
 g=\left|\int Fd\,d\nu\right|,\qquad d\nu=A_0\,d\omega,\quad d=v_i-v_e,
\]
where \(A_0=abk/\sqrt s\) is the SI Jacobian. Denote its electron–ion production including both orders and the half by \(D_i\). The harmonic integration by parts of §5 and ordinary Cauchy give
\[
 Z_i^2 g^2 \le (1.5m^2/\Gamma) D_i A w^5,\qquad
 g^2\le A H_2.
\]
Multiply the first by \(Z_i^3\) times the second to power \(3/2\). Since \(Z_i\ge1\),
\[
 (Z_i g)^5 \le (1.5m^2/\Gamma) D_i (Z_i A w^2)^{5/2}
                                  (Z_i H_2)^{3/2}.
\]
Hölder with exponents \(5,2,10/3\) over the disjoint union of all shells gives
\[
 (N J)^5 \le (1.5m^2/\Gamma) D (NS)^{5/2}(1.001 NS)^{3/2}.
\]

Use \(N\ge J^2/(1.001 S)\) and \(1.5(1.001)^{5/2}<1.504\). Thus
\[
 D\ge\Gamma J^7/(1.504m^2 S^5),\qquad
 \int J^{7/6}\le(1.504m^2/\Gamma)^{1/6}(\int D)^{1/6}
                              (\int S)^{5/6}.
\]
The latter is strong integrability. It does not assert convergence in that norm of an approximating sequence. Bounded species charges and finite integrated total kinetic energy suffice for the stress integral by \(p\cdot v\le2K\). For nonneutral data this estimate applies to the defined relative current. To replace it by total current one must also price common charge convection.

I reran scratch/c121/cost.py with denominator 1.504 after the change. The rational bracket inequalities passed. Formula §7 now uses \(1.504\) instead of \(150G\). At \(10\) micrometres the production per second exceeds \(1.87921\cdot10^{29}\). The allowed exposures are below 10.786 and 10.050 **microseconds**, respectively. With the effective trace in Pa and jump in microtesla, the two independent lower trace and upper jump tests give

| Width | D–T trace above | H–D trace above | D–T jump below | H–D jump below |
|---|---:|---:|---:|---:|
| 10 micrometres | 1793222 | 2602605 | 12722 | 9750 |
| 100 micrometres | 113144 | 164213 | 91557 | 70168 |
| 1 millimetre | 7138 | 10361 | 658921 | 504987 |

The reference histories, area, exposure and budget restrictions in §7 remain unchanged. These follow by evaluating rounded values directly, independently of bisection precision.

## 10. Additional sharpening by keeping the kinetic trace on each shell

The 1.504 audit above is independent of this strengthening. In §9 one can avoid splitting the range of \(x\) entirely and improve the uniform constant by comparing to the same laboratory pressure trace used in \(S\). Set \(a_*=1+1/t\), \(M_0=1800\), \(\alpha=1+1/M_0\). The estimates in the first half of §9 give, for **all** \(x>0\),
\[
 \frac{C_{\rm pair}}{a_*^{5/2}}
 \le \frac{u}{4\sqrt t}\left(1+\frac1{Mt}\right)^{5/2}
 \le \frac{\sqrt{1+2/M_0}}4\,\alpha^{5/2}=:C_0.
\]
The last step is Cauchy on \((1,\sqrt x)\) and \((1,\sqrt{2/M})\). Since both Lorentz factors are at most \(t=1+x\) and \(p_s\cdot v_s=K_s(1+1/\gamma_s)\), one has
\[
 L=(p_e\cdot v_e+p_i\cdot v_i)/m \ \ge\ a_* w^2,\qquad
 |d|^2\le (1+1/M)L \le\alpha L .
\]
The first comparison factor \(a_* w^2\) is constant throughout the shell even though \(L\) varies. The second comparison is Cauchy using \(m_s|v_s|^2\le p_s\cdot v_s\). Summing the ordinary pair integrals of \(Z_i F L\) gives exactly
\[
 m^{-1}\left(n_+\operatorname{tr}\Pi_e+n_e\sum_i Z_i\operatorname{tr}\Pi_i\right)\le NS.
\]
Thus in the shell argument one can replace \(1.5\) by \(C_0\), \(A w^2\) by \(A a_*w^2\) and both appearances of \(1.001\) by \(\alpha\).

The proof gives
\[
 D\ge\frac{\Gamma J^7}{C_0\alpha^{5/2} m^2 S^5},\qquad
 C_0\alpha^{5/2}=\frac14\sqrt{1+2/M_0}\,(1+1/M_0)^5<0.251.
\]
The last strict comparison is rational after squaring, \((1+2/1800)(1+1/1800)^{10}<16(251/1000)^2\). The same denominator replacement holds in all three inequalities of collision121 (3), including the integrated one. The numerical comparison reported in §9 deliberately retains 1.504. There is no change to the full history hypotheses.
