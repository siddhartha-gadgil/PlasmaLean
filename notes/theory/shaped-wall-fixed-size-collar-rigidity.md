# A fixed-size obstruction for the grazing pressure collar

| Field | Value |
| --- | --- |
| ID | N-368 |
| Kind | All-order curved-wall rigidity, finite-order constructions, and a distribution-dependent order bound |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-220 actual material, N-357 transverse transport, N-360 nonlinear magnetic collar, N-363 grazing pressure collar; N-366 supplies a grazing plateau under its additional return hypotheses |
| Requires | The specular collisionless collar, zero electric field, smooth normal derivatives, a common angular profile about the material normal with a constant neighborhood at grazing, positive compact radial envelopes, and scalar pressure equal to one third of the raw kinetic trace |
| Produces | Every nonconstant angular profile in this family fails some finite scalar-force derivative at a strictly elliptic point of the actual wall, at every size. Positive preparations can nevertheless cancel any prescribed finite number of derivatives. |
| Status | Manuscript Euclidean transport recurrence, finite-part calculation and finite-order construction. Lean verifies the signed highest coefficient, triangular recovery, uniform polynomial density, and separation of the two compact moment measures. |
| Last updated | 11 December 2026 |

The twice-adjusted N-363 collar fails scalar C4 **at its actual finite size**. This holds for every fixed nonconstant smooth angular law in its factorized family, including choices that cancel many more derivatives. The cold material measurements, the self-consistent Maxwell field, and the scalar wall force at the boundary can all be correct. If scalar force balance persisted on a gas-side neighborhood, it would prescribe an impossible sequence of angular moments. The argument needs only a strictly elliptic point of the material and works with the actual unknown self-field. [Twice-adjusted wall preparation](shaped-wall-grazing-pressure-collar.md) · [Full nonlinear collar](shaped-wall-ampere-collar-continuation.md)

## Material data and the angular moments to be recovered

Use the outward normal \(n\), momentum radius \(r=|p|>0\), unit direction \(\omega=p/r\) and signed normal cosine \(u=\omega\cdot n\). The trace of each species has the form \(L_s(r)+h_s(r)A(u)\), with the same smooth even \(A\) at every wall point. The radial envelopes \(h_s\ge0\) have compact support bounded away from zero, with a positive radial pressure integral for at least one species. Species numbers, masses, charge signs and radial envelopes may differ. The smooth isotropic backgrounds \(L_s(r)\) are independent of position. Absorb \(h_s(r)A(0)\) into those backgrounds; the remaining signed angular function
\[
   D(u)=A(u)-A(0),\qquad D(u)=0\quad\text{for }|u|<\epsilon,\qquad
   m_j=\int_0^1 D(u)u^{-2j}\,du
\]
has ordinary finite moments at every order. This splitting preserves the nonnegative physical distributions. N-363 gives a smooth exact stationary Vlasov–Maxwell solution on a positive collar using such a signed transverse correction. If the spatially uniform normal-axisymmetric trace instead comes with N-366's collisionless glancing return law, its grazing plateau follows from that law. One occupied radius with \(h_s(r)>0\) suffices to identify the plateau for a common \(A\). [Material transport](shaped-wall-transverse-wall-population.md) · [Finite-pulse glancing theorem](shaped-wall-glancing-pitch-rigidity.md)

Fix the measured scalar \(p=\sum_s\int (p_{\rm kin}\cdot v_s/3)f_s\,d^3p_{\rm kin}\) and current \(j=\sum_s q_s\int v_s f_s\,d^3p_{\rm kin}\). In stationary Maxwell theory, scalar C4 on a gas neighborhood implies \(\nabla p=j\times B\). At the wall all derivatives below are smooth one-sided limits from that neighborhood. For each \(N\ge1\) it is necessary that
\[
    \partial_n^N p-\partial_n^{N-1}\big[(j\times B)\cdot n\big]=0 .           \tag{1}
\]
Use the signed-distance extension of \(n\), which is constant along each normal ray. The radial backgrounds are stationary for *any* magnetic field at \(E=0\); they add spatially constant pressures and zero currents.

## An exact recurrence on the curved shell

Use signed distance \(s\) increasing outwards and surface coordinates \(y^a\) carried along the normals. Extend two local orthonormal tangent vectors \(e_i,\ i=1,2\), by parallel translation along these normal rays. Their spatial tangent derivatives on a level of \(s\) are \(E_i=C_i^a(s,y)\partial_a\) on scalars. Write \(w_i=\omega\cdot e_i\); the independent angular coordinates are the framed point \((u,w_1,w_2)\in S^2\), including both signs of \(u\).

For a function of \(s,y,\omega\), taking a spatial derivative in direction \(e_i\) at fixed **Cartesian** momentum gives \(E_i+R_i\), where \(R_i\) is the infinitesimal rotation from differentiating the orthonormal frame. Thus \(R_i\) has coefficients linear in \(\omega\), is divergence-free on the angular sphere and \(R_i u=\omega\cdot D_{e_i}n\). Write \(R_B=(\omega\times B)\cdot\nabla_\omega\). At fixed \(r\) the stationary magnetic Vlasov equation after dividing by speed is exactly
\[
     \partial_s f=-\sum_i \frac{w_i}{u}(E_i+R_i)f-
                        \frac{q}{r u}R_Bf .                                  \tag{2}
\]
For the constructed N-363 collar each signed stream stays transverse after shrinking the collar. More generally, (2) determines every normal derivative at the wall for each \(u\ne0\) by differentiating the wall law and transport equation. Every such derivative of the signed remainder vanishes for \(0<|u|<\epsilon\). Smoothness extends this to \(u=0\). The wall recurrence therefore applies even if the interior continuation contains characteristics that never reach the material. The pressure and current derivatives below assume differentiation under the radial integral, as is immediate for the compact momentum supports here. There is no differentiation in \(r\).

Let \(M_P=\int_{S^2}P(s,y,\omega) f(s,y,\omega)\,d\omega/(4\pi)\), with \(r\) fixed. The product rule, tangential differentiation and spherical integration by parts in (2) give
\[
\begin{split}
 \partial_s M_P={}&-\sum_{i,a}\partial_a M_{C_i^a w_iP/u}\\
 &+M_{\,\partial_sP+\sum_{i,a}\partial_a(C_i^a w_iP/u)
                  +\sum_i R_i(w_iP/u)+(q/r)R_B(P/u)} .                       \tag{3}
\end{split}
\]
The coefficients in these formulas are the actual moving frame and the actual nonlinear magnetic field. The coordinate derivatives \(\partial_a\) commute with \(\partial_s\). Repeated use of (3) therefore gives a finite sum of tangential derivatives of angular moments, to be evaluated at the material. When the boundary law is spatially uniform in the frame, tangential derivatives at that last step act only on the probe coefficients.

Three facts about (3) identify the full hierarchy.

1. **Orders of the angular denominators.** Starting at \(P=1\) for pressure, every probe after \(N\) steps is a sum of polynomial numerators in \((u,w_1,w_2)\) divided by \(u^m\), with \(m\le2N\), and each numerator degree is at most \(m\). Indeed \(w_i/u\) has homogeneous degree zero, \(1/u\) degree minus one, and an infinitesimal rotation preserves homogeneous degree. A derivative of a denominator can cost a second power of \(u\). Normal and surface differentiation of the coefficients creates no angular denominator. For an initial current test \(P=\omega_j\), the numerator degree is at most \(m+1\). At the wall the measure and \(D\) are even under full reversal and invariant under tangent-plane rotations. Odd powers of either tangential component average to zero; a surviving tangential monomial of degree \(2k\) averages to a multiple of \((1-u^2)^k\). Reversal retains only even powers of \(u\). Both the pressure and current averages are consequently Laurent polynomials in \(u^{-2}\), with **no positive power of \(u\)**. Pressure at order \(N\) uses \(m_0,\ldots,m_N\); current at order \(N-1\) uses at most \(m_0,\ldots,m_{N-1}\). Cartesian current components can be used by multiplying the three framed tests by their smooth frame entries.
2. **The highest coefficient.** At the tangent unit vector \(v\), set
\[
    a(v)=\langle D_v n,v\rangle+(q/r)(v\times B)\cdot n .
\]
If the leading pole of a probe is \(u^{-m}C(v)\), the only contributions of order \(u^{-m-2}\) in (3) differentiate \(u^{-m-1}\) with a rotation. Their sum is \(-(m+1)a(v)C(v)\). Differentiating a numerator, differentiating a spatial coefficient, or taking the branch with an exterior tangential derivative gains at most one power of the pole. Thus the highest coefficient of the \(N\)-th pressure derivative at fixed radius is
\[
             (-1)^N(2N-1)!!\,\langle a(v)^N\rangle_{v\in S^1}.                \tag{4}
\]
Every branch with a tangential derivative on the remaining moment has strictly lower pole order. At a strictly elliptic point \(k(v)=\langle D_vn,v\rangle>0\). Pair \(v\) with \(-v\); the magnetic term \(b\) changes sign, while \(k\) is unchanged. The sum \((k+b)^N+(k-b)^N\) is strictly positive for every \(N\ge1\), by its binomial expansion retaining the even powers of \(b\). All radial and species weights in the leading **pressure** coefficient are nonnegative, and some are positive. The other term in (1) has only lower moments, irrespective of derivatives of \(B\). Hence the coefficient of \(m_N\) is nonzero at that point. For \(N=1,2\), the leading coefficients give the negative mean curvature contribution and the positive magnetic-plus-squared-curvature contribution found directly in N-360 and N-363.
3. **Calibration fixes the lower coefficients without finding them.** Temporarily interpret unoccupied angular tests against the constant \(1\) by taking the constant term in the expansion of their integrals over \(|u|>\eta\) as \(\eta\downarrow0\). This symmetric finite part exists for the rational angular probes above; polar coordinates have smooth even tangent radius \(\sqrt{1-u^2}\) at zero. It is linear and commutes with differentiation of the smooth spatial coefficients. It obeys spherical rotation integration by parts: the truncated integral of \(R\psi\) is a difference of boundary fluxes at \(+\eta\) and \(-\eta\). Both are evaluations of the same Laurent expansion in signed \(u\) of the azimuthal integral of \(\psi Ru\), with opposite boundary orientations. The difference has zero constant coefficient. This also proves the product version by applying it to \(R(\psi f)\). There are no angular boundaries at the poles of the sphere. For a constant radial distribution, (2) is zero pointwise and all positive pressure derivatives and all current jets are zero, for **any prescribed smooth magnetic field**. Consequently the same recurrence (3), now using the finite-part integral, yields zero in (1). No self-consistent isotropic comparison field is required: calibration is solely an identity for these kinetic moment expressions with the given \(B\).

The normalized calibration value for \(u^{-2j}\) is the constant term of \(\int_\eta^1u^{-2j}du\), namely \(c_j=1/(1-2j)\), including \(c_0=1\). After angular averaging, species summation and radial integration, write the \(N\)-th equality (1) as \(\sum_{j=0}^{N} b_{Nj}m_j=0\). The very same coefficients obey \(\sum_{j=0}^{N}b_{Nj}c_j=0\). They can depend on the entire lower field jet of the candidate, on the material point and on the radial laws. The highest coefficient \(b_{NN}\ne0\), and the calibration holds for those actual coefficients. Starting with \(m_0=m_0 c_0\) and subtracting the calibrated equality at each order gives
\[
                       m_j=\frac{m_0}{1-2j}\qquad(j=0,1,\ldots).               \tag{5}
\]
For example (5) gives \(m_1=-m_0\) and \(3m_2=m_1\), exactly the first two tuned constraints. Nothing in the induction compares the vessel with a planar limit.

As an independent check, take a spherical wall of curvature $K$ and zero magnetic field. Conservation of impact parameter gives the angular Jacobian from a wall cosine $t>0$ to the cosine at signed normal distance $s$. With $z=Ks$ its ratio is $(1+z)^{-1}[1+(2z+z^2)t^{-2}]^{-1/2}$ on the transverse support. The third derivative of the pressure, divided by $K^3$ and the radial pressure factor, is therefore $-6m_0-3m_1-15m_3$. At fourth order the corresponding expression is $24m_0+12m_1+9m_2-30m_3+105m_4$. Both annihilate (5). Exact rational expansion through order sixteen recovers the same calibration and highest coefficient at each order.

## The two angular moment measures live on different intervals

Put \(x=u^{-2}\), \(R=\epsilon^{-2}\). Push \(D(u)du\) forward under this map on \([\epsilon,1]\) and multiply by \(x\); denote the resulting finite signed measure by \(\lambda\). Its support lies in \([1,R]\). Equation (5) says
\[
       \int x^k\,d\lambda=m_{k+1}=-\frac{m_0}{2k+1}
              =-m_0\int_0^1(s^2)^k\,ds\qquad(k\ge0).
\]
The measure on the right is \(-m_0\) times the pushforward of uniform measure on \([0,1]\) by the square map. Both measures act continuously on uniform limits of polynomial tests on \([0,R]\). Weierstrass approximation therefore equates them on every continuous test. Taking \(\phi(x)=\max(1-x,0)\), the physical integral vanishes and the square-law integral is \(-2m_0/3\). Thus \(m_0=0\) and \(\lambda=0\). Since \(x\ge1\) and the map \(u\mapsto u^{-2}\) is one-to-one on \([\epsilon,1]\), \(D=0\) almost everywhere and hence everywhere by continuity.

Every compact smooth toroidal material bounding a volume has a strictly elliptic patch, by comparison with an enclosing sphere about any interior point. Uniformity transfers its conclusion to the common angular law everywhere. An anisotropic N-363 preparation therefore fails at some finite order at such a point. In particular its scalar C4 cannot hold on an open gas collar at any finite dilation. The stationary kinetic tensor equation and the full Maxwell equations remain satisfied by the N-363 nonlinear construction. Isotropic wall data instead run into the separate pressure-to-incidence bound at this loading. [Elliptic patch on the actual torus](shaped-wall-kinetic-surface-stress.md) · [Pressure and incident heat of the isotropic wall mixture](shaped-wall-kinetic-wall-impulse.md)

For a spatially varying normal-axisymmetric \(A(y,u)\) with a common open grazing plateau and fixed radial envelopes, there is a local version. Stationary transport at \(u=0\) gives \(v\cdot\nabla_W A(y,0)=0\) for every tangent unit \(v\), as the angular derivative on the plateau is zero. Its amplitude is constant on a connected patch. The even trace gives \(j=0\) on the wall; scalar C4 then makes the wall scalar pressure constant, so \(m_0(y)\) is constant there also. Induct on the open strictly elliptic patch. In (3) every term ending with tangential differentiation involves only lower inverse moments after angular averaging. They are already the **constant functions** \(m_0c_j\) throughout the patch. Their tangential derivatives therefore act on the probe coefficients exactly as in the calibration. Equation (5) follows pointwise there. The uniform N-363 law needs no such extra spatial argument.

For the fixed time-independent material preparation, the local exclusion holds over any positive smooth collisionless pulse on which \(E=0\), the wall law persists and C4 is imposed. Faraday keeps \(B\) stationary. The additional term in (2) is \(-\partial_\tau f/(|v_s|u)\). It costs only one pole in (3) and every time derivative branch vanishes on the time-independent boundary law and field. At each time in the interior of that pulse the same derivative contradiction applies, even if interior stationarity of the particle distributions was not imposed independently. A nonzero collision or source at the wall, a time-dependent preparation, radially varying angular profiles and a self-consistent electric field introduce further terms.

## A finite order bound for a specified aperture

When \(m_0\ne0\), its measured value and the plateau width bound how many derivatives can pass. Let \(L=\int_0^1|D|\,du\). If the first \(k+1\) conditions hold, test their moments using the polynomial \(P_k(x)=(1-x/R)^k\). The absolute physical integral is at most \(RL e^{-k/R}\). For \(k\ge R\), on \(0\le s\le\sqrt{R/(2k)}\) Bernoulli's inequality gives \((1-s^2/R)^k\ge1/2\). Thus
\[
   \frac{|m_0|}{2\sqrt{2k/R}}\le RL e^{-k/R},\qquad
   k\le 2R\log\!\left(\frac{2RL}{|m_0|}\right).
\]
The second inequality uses \(\sqrt{2z}\le1+z/2\le e^{z/2}\) for \(z\ge1\). Taking any integer \(k\ge R\) above this explicit threshold certifies failure by derivative \(k+1\) of the pressure equation. The twice-adjusted narrow N-363 profile has \(A(0)=1\), angular mean strictly below one if its final near-grazing adjustment is chosen sufficiently small, and hence \(m_0<0\). The order bound can be very large. At \(m_0=0\) the compact moment proof still excludes a nonzero \(D\).

## Positive populations can pass any specified finite order

Fix \(N\) and a small aperture \(\delta\). Begin with a smooth even taper \(A_*(u)\) equal to one near grazing and zero for \(|u|\ge\delta\). The \(N\) desired constraints are precisely
\[
     \int_0^1 (A-1)\left(u^{-2j}+\frac1{2j-1}\right)du=0,
              \qquad 1\le j\le N .                                         \tag{6}
\]
Choose smooth nonnegative bumps \(\eta_i(s)\) with small disjoint supports about \(N\) distinct positive \(s_i\), each of unit integral. For sufficiently narrow bumps the matrix \(V_{ji}=\int\eta_i(s)s^{-2j}ds\) is invertible by continuity of the determinant: its point-mass limit has distinct nonzero nodes \(s_i^{-2}\) and a Vandermonde determinant times their product. Add \(\sum_i d_i\eta_i(u/h)\) to the taper on \(u\ge0\) and extend evenly. For sufficiently small \(h>0\) the bumps lie solely where the original taper equals one. After multiplying row \(j\) of (6) by \(h^{2j-1}\), the matrix is \(V_{ji}+h^{2j}/(2j-1)\) and the negative of the old residual in that row is \(O(h^{2j-1})\). Invertibility persists, so exact coefficients exist with every \(d_i=O(h)\). For small enough \(h\) the new law is nonnegative, still constant near grazing, and retains a strict occupation and heat margin. Its angular mean changes by \(O(h^2)\).

Use the number normalization and scalar pressure mixture of N-363 after this perturbation. For any fixed \(N\), all strict wall readouts persist on a self-consistent stationary Vlasov–Maxwell collar. Equation (3) and its calibration show that (6) cancels every tested positive-order pressure derivative through \(N\) and all current derivatives through \(N\) everywhere on the actual material: starting with the current test still gives only \(m_0,\ldots,m_N\) at order \(N\), and the radial calibration has zero current. Tangential differentiation supplies the mixed derivatives as well. Since \(B-H=0\) on the material, every spatial derivative of \(B-H\) through order \(N+1\) also vanishes there. Indeed \(\nabla\times(B-H)=\mu j\) determines the two tangential components of each successive normal derivative and \(\nabla\cdot(B-H)=0\) determines its normal component. Tangential derivatives and frame terms involve only the already vanishing lower jets. The constructed self-consistent field therefore matches the original vacuum guide to that order. Each individual nonconstant law has a finite failing order, but a prescribed finite set of exact boundary derivatives cannot exclude every law in the family. This conclusion concerns finite derivatives of scalar equilibrium; it establishes no open volume of exact C4. [Lean moment recovery and disjoint-support certificate](../../PlasmaLean/Design/FixedSizeCollarRigidity.lean)
