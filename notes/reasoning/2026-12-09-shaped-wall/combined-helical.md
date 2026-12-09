# A single shaped Euclidean vacuum field with high-order mirror control and transform

**Informal existence theorem.** Fix an integer field-jet degree \(d\ge2\). For every sufficiently small \(\epsilon>0\), a bounded solid torus in Euclidean space can be shaped so that its period-normalized tangent harmonic field has all of the following properties.

- Two nested embedded magnetic tori lie on preselected disjoint positive-radius annuli in the cell section. Their physical rotational transforms have a common positive lower bound.
- At a specified central probe the physical Taylor coefficients of the field through degree \(d\) equal those of an explicit Ioffe-type magnetic well. The probe and its well repeat in every cell.
- For a fixed species in the static collisionless Littlejohn model, an elementary set of births of whole-device Maxwellian probability at least \(c_d\epsilon^{\,1+4/(d-1)}\) stays in these wells for all time, inside the inner torus.
- The domain and field have Euclidean stellarator symmetry. One can take \(N=\lceil K_d\epsilon^{-2}\rceil\) toroidal cells. In units of the longitudinal cell length divided by \(2\pi\), the major radius is \(N\) and the annular minor radii are order one.

The constants are fixed for each \(d\) and the selected annuli. No numerical aspect ratio, normalized probability coefficient, plasma pressure or engineering operating point has been evaluated. The underlying fixed-annulus and Hodge arguments are recorded in [the helical construction](../2026-12-09-conceptual-stellarator-design/fixed-radii.md), [the uniform Neumann estimates](../2026-12-09-conceptual-stellarator-design/aspect-ratio.md) and [the shape-response theorem](../2026-12-09-chern-hodge-complex/hodge.md).

## A Fourier packet that cancels locally and twists globally

Start on a flat periodic cell \(s\bmod 2\pi\), with \(r^2=x^2+y^2\) and \(\theta=\arg(x+iy)\). Use normalized field and length units with guide field one. Set
\[
 a_n=(-1)^{n+1}{d\choose n},\qquad
 f_d=\sum_{n=1}^{d}\frac{4a_n}{n^2} I_2(nr)\sin(2\theta-ns).
\]
Each term is harmonic and regular at the axis. The binomial identity
\[
 \sum_{n=1}^d a_n=1,\qquad \sum_{n=1}^d a_n n^j=0
          \quad(1\le j<d)
\]
follows by differentiating \(1-(1-e^t)^d\) at zero. The Taylor terms of total degree \(2+2k+j\) in a single Bessel/angular mode arise from \(r^{2+2k}\) and \(s^j\). Apart from factors independent of \(n\), each contains \(a_n n^{2k+j}\). Thus the scalar Taylor polynomial through degree \(d+1\) at the origin is exactly \(xy\), including the normalization \(I_2(nr)=n^2r^2/8+O(r^4)\). The sine phase orients the quadrupole so that the physical reflection used below survives bending.

For the axial mirror use another finite harmonic packet
\[
 g_d=\sum_{n=1}^{J} b_n I_0(nr)\sin(ns),
 \qquad J=\lfloor(d+2)/2\rfloor .
\]
Choose its moments at odd powers \(j\le d+1\) to be \(\sum b_n n^3=-1\) and \(\sum b_n n^j=0\) for the other such powers. There are \(J\) equations and the matrix is a Vandermonde in \(n^2\) times nonzero column factors \(n\). Parity eliminates all even degrees. The cubic part of \(I_0(nr)\sin(ns)\) is \(-n^3(s^3-\tfrac32sr^2)/6\). Therefore the potential
\[
 \Phi_\epsilon=s+\epsilon f_d+\epsilon^2 g_d
\]
has through scalar degree \(d+1\) exactly the same jet as
\[
 F_\epsilon=s+\epsilon xy+\tfrac{\epsilon^2}{6}
                   (s^3-\tfrac32s(x^2+y^2)).
\]
The straight field is \(\nabla\Phi_\epsilon\); its closed one-form has period \(2\pi\) and a positive longitudinal component on a fixed small disk for small \(\epsilon\). At \(d=2\) the two rotating quadrupole amplitudes are \(2,-1\). This recovers the derivative cancellation of the earlier two-mode construction up to a choice of phase, origin and amplitude.

The one-cell field-line return depends on **squares** of the helical amplitudes at its first nonzero order. With \(X=(x,y)\), \(I=r^2/2\), and \(J_0X=(-y,x)\), it is
\[
 P_\epsilon(X)=X+2\pi\epsilon^2\Omega_d(r)J_0X+O_d(\epsilon^3),\qquad
 \Omega_d(r)=\sum_{n=1}^{d}\frac{a_n^2}{n}
        +\frac{r^2}{2}\sum_{n=1}^{d}n a_n^2+O_d(r^4).
\]
For completeness the individual mean angular coefficient for a helical scalar \(u(r)\sin(2\theta-ns)\) is
\[
 \frac{n u^2}{r^2}
 +\frac{1}{n}\left[\frac{(u')^2}{r^2}-\frac{2uu'}{r^3}
                                   +\frac{4u^2}{r^4}\right].
\]
The first term is the correction due to the longitudinal field in \(d\theta/ds\). The other terms insert the first-order radial and angular oscillatory displacements in the angular velocity. All unequal-frequency products integrate to zero over a cell. The order-\(\epsilon^2\) axial packet has vanishing integrated radial component and zero angular component. Substituting \(u=a_n r^2/2+a_n n^2 r^4/24+O_d(r^6)\) gives the displayed coefficients. The averaged radial velocity vanishes mode by mode. The expansion holds in every fixed finite norm and in supremum norm on a fixed smaller complex disk, by finite-time analytic ODE dependence. [Derivation of the single-mode return coefficient](../2026-12-09-conceptual-stellarator-design/helical-review.md)

In particular both \(\Omega_d(0)\) and \(\partial_I\Omega_d(0)\) are strictly positive. Binomial coefficients can grow rapidly with \(d\). The permitted amplitude and radii need not be uniform in \(d\).

## Choose the outer magnetic wall

Choose three strictly separated small annuli of positive radii on which the averaged twist is strictly positive. Fix a slow time \(\lambda_d>0\) such that \(0<\lambda_d\Omega_d<\pi\) on the three collars. This choice fixes the real lift unambiguously even for large \(d\). With \(h=2\pi\epsilon^2\) and \(m_\epsilon=\lfloor\lambda_d/h\rfloor\), the iterates \(P_\epsilon^{m_\epsilon}\) approach the integrable rotation \((I,\theta)\mapsto(I,\theta+\lambda_d\Omega_d(\sqrt{2I}))\). Discrete Grönwall over \(m_\epsilon h\le\lambda_d\) on slightly narrower collars gives \(O_d(\epsilon)\) error. Select within the three open twist intervals three fixed Diophantine rotation numbers \(\alpha_i\) in *turns*. The intermediate flow during one cell tends smoothly to the identity. Analytic KAM, after straightening the positive section flux density, gives an outer invariant circle of the iterate close on a fixed strip to the chosen circular section of the third annulus. Consequently its geometry converges in any one fixed finite number of derivatives to the round circle. Its flow-out is a side wall for a straight solid cell. [Invariant-circle construction and flux coordinates](../2026-12-09-conceptual-stellarator-design/fixed-radii.md)

The outer curve is invariant for the one-cell map itself. Its one-cell image encloses the same flux area, overlaps its interior and is also minimal for the iterate. Equal area rules out disjoint nested boundaries, so minimality identifies the curves. There is also a symmetry. The orthogonal involution
\[
       S:(x,y,s)\longmapsto(x,-y,-s)
\]
sends the potential to \(-\Phi_\epsilon\) on the cover and reverses the field. At \(s=0\) the induced reflection conjugates the return to its inverse and preserves unsigned flux area. It therefore sends the selected outer curve to itself by the same intersection and minimality argument. Its suspension is an \(S\)-invariant radial graph with a fixed positive clearance outside the two inner annuli. The original straight field is the unique period-\(2\pi\) Neumann field on this filled domain.

## Bend and correct the physical Taylor data

Denote this outer graph by \(D_\epsilon\) on one periodic cell. Bend \(N\) repeated cells onto a circle with curvature \(\kappa=1/N\) and pull the Euclidean metric back to
\[
       g_\kappa=dx^2+dy^2+(1+\kappa x)^2 ds^2 .
\]
The involution \(S\) becomes the Euclidean half-turn \((X_1,X_2,X_3)\mapsto(X_1,-X_2,-X_3)\). It therefore continues to act isometrically. Keep the circulation \(2\pi\) per cell. Take the centered physical Cartesian axes at the \(s=0\) probe to point in the major radial, vertical and longitudinal directions, respectively. The physical jets are covariant scalar-potential derivatives of orders \(1,\ldots,d+1\) in that frame. At positive curvature this convention includes the connection terms of the bending coordinates.

Use finite normal shape controls on the round cylinder with its unit guide. The linear response onto the finite space of harmonic jets is surjective by the adjoint argument: a cokernel covector produces a Neumann Green potential \(w\) with finitely supported interior sources; on the wall the control adjoint is \(-\partial_s w\). Zero Neumann and Dirichlet data for the harmonic function \(\partial_s w\) force it to vanish away from the probes. Local translations then remove every apparent singularity off its center. The remaining point-distribution Laplacians annihilate harmonic jets. This gives a finite invertible response matrix. At our symmetry-fixed probe, restrict the target to the tensors whose potential germ is odd under \(S\) up to a constant. Averaging a preimage wall displacement over \(S\) proves surjectivity onto this restricted space with \(S\)-invariant displacements. Choose an invertible square submatrix there once. The target \(F_\epsilon\) is in this class. [Adjoint, compatible finite jets and shape inverse](../2026-12-09-chern-hodge-complex/hodge.md)

Transport these displacements by an \(S\)-equivariant radial graph chart onto \(D_\epsilon\). Let \(t\) be their finite coefficient vector. Flatten all the small graphs to one reference round cylinder with a radial diffeomorphism equal to the identity near the probe. The Neumann problem with fixed period depends smoothly on \(t,\kappa\) and on the base graph in sufficiently high fixed Hölder norms. Uniformity follows by perturbing the mean-zero Neumann inverse on the reference cylinder, including its conormal boundary operator. This gives bounds for the first and second derivatives of the finite jet map with respect to its controls and uniform bounds for the field in any fixed prescribed number of derivatives. Since \(D_\epsilon\) tends to the round domain in every requested finite norm, the restricted response matrix has a uniformly bounded inverse for all sufficiently small \(\epsilon\). Derivatives of the graph with respect to \(\epsilon\) are unnecessary; the integer iterate used in defining the graph can change.

At \(\kappa=t=0\) on \(D_\epsilon\), the jet is already exactly that of \(F_\epsilon\). At \(\kappa>0,t=0\) its discrepancy in the physical frame is at most \(C_d\kappa\). The finite-dimensional inverse theorem with the uniform derivative bounds now gives symmetric controls \(t\), with \(|t|\le C_d'\kappa\), restoring the target *exactly*. The harmonic field on the final Euclidean domain differs from the straight seed on the fixed inner collars by \(O_{d,k}(\kappa)\) in any preselected finite \(C^k\) norm, in common cell coordinates. The geometric frame and metric change have the same order. This correction step is what permits a bending perturbation larger than the tiny central strength gap: the error in the required low Taylor coefficients is removed inside the actual Euclidean field.

On the inner section collars the corrected one-cell return, in its own nearby flux-area chart, is \(P_\epsilon+O_{d,k}(\kappa)\). Taking \(\kappa\le\epsilon^2/K_d\), each step differs from the identity by \(O_{d,k}(\epsilon^2)\), so the \(m_\epsilon\)-step discrepancy from the limiting integrable map is bounded by
\[
       C_{d,k}(\epsilon+m_\epsilon\kappa).
\]
Take \(K_d\) sufficiently large to meet the two fixed finite-differentiability KAM thresholds on these collars, then take \(\epsilon\) sufficiently small. The maps are exact symplectic there after area straightening, since the section maps extend over an interior disk and preserve its flux area. The averaged normal-to-tangential shear is bounded away from zero, the collars and all arithmetic constants were fixed in advance, and the near-identity iterative estimate holds in the finite order the theorem requires. Both prescribed-frequency curves therefore persist in the **same corrected Euclidean fill**. The one-cell intersection argument works again since these nearly circular sets and their one-cell images enclose a common central disk. In KAM coordinates the one-cell map commutes with the minimal iterate rotation and hence acts by a rotation. The \(m_\epsilon\)-step lift was chosen in \((0,\pi)\) with margin. This selects the one-cell lift \(\alpha_i/m_\epsilon\) without an integer ambiguity. The full physical transform is \(N\alpha_i/m_\epsilon\) in the untwisted bending frame, of positive order one for \(N=\lceil K_d\epsilon^{-2}\rceil\). Their meridians bound disks in a smoothly vacuum-filled section and have zero current. The deformed outer Neumann wall is exactly magnetic, although its own rotation has not been prescribed. [Finite-smooth KAM theorem of González-Enríquez and de la Llave](https://doi.org/10.1016/j.jde.2008.05.009) · [Physical winding and perturbation details](../2026-12-09-conceptual-stellarator-design/aspect-ratio.md)

## Physical wells and the population exponent

Near the probe, use the centered physical Cartesian coordinates \(\xi=(x,y,s)\) specified above, and let \(R=|\xi|\). The actual field matches \(\nabla F_\epsilon\) through degree \(d\). Relative to the constant guide it has \(C^{d+1}\) size \(O_d(\epsilon+\kappa)=O_d(\epsilon)\) in that Cartesian ball. Indeed the straight analytic seed is a fixed finite packet times \(\epsilon\), and the shape and metric changes on the physical ball are \(O_{d}(\kappa)\), including the change of the longitudinal unit vector over that ball. Taylor's theorem gives
\[
 |B(\xi)-\nabla F_\epsilon(\xi)|\le C_d\epsilon R^{d+1}.
\]
The normalized strength of the polynomial field has positive Hessian \(\operatorname{diag}(\epsilon^2/2,\epsilon^2/2,\epsilon^2)\) at the origin, with higher terms \(O(\epsilon^3R^3+\epsilon^4R^4)\) on a fixed ball. In particular it exceeds \(1+c\epsilon^2R^2\) on each sufficiently small sphere. Set \(R_\epsilon=c_d\epsilon^{1/(d-1)}\) with \(c_d>0\) small against the remainder. The actual field has a positive barrier of order \(\epsilon^2 R_\epsilon^2\) on that sphere. On a sufficiently small fixed fraction of the ball its upper strength excess is strictly smaller than the barrier. Choosing a compact positive magnetic-moment interval and a parallel birth-speed interval of order \(\epsilon R_\epsilon\) below the gap yields an elementary positive-volume launch set. Under static Littlejohn dynamics, positive \(\mu\) and \(H=m v_\parallel^2/2+\mu|B|\) are conserved. Each such orbit remains in its ball for all time. The nonvanishing field and the vacuum identity \(B^*_\parallel=|B|\) make the vector field regular there.

For a fixed-temperature Maxwellian and uniform spatial births across the whole device, per-cell spatial fraction is at least \(c_d'R_\epsilon^3\), and the speed/moment window contributes at least \(c_d''\epsilon R_\epsilon\). All \(N\) cells contain congruent probes. The full-device lower bound is \(c_d'''\epsilon^{1+4/(d-1)}\). The parameters are normalized to a fixed species, field scale and cell length; selecting physical values remains part of specifying an operating point. A definite one-sided radial excursion, a lower bound on inter-torus distance and magnetic-surface transport of the entire intervening region are distinct observables from confinement in a central well.

The true strength has comparable positive Hessian on a smaller ball: the twice differentiated Taylor error is \(O_d(\epsilon R^{d-1})\), absorbed by choosing \(c_d\) smaller. Also \(|\nabla|B||=O_d(\epsilon^2 R_\epsilon)\) there. The same finite-volume Kac argument as for the two-mode mirror therefore gives \(k\) actual reversals and returns of velocity sign for at least \(1-\eta\) of an admitted one-sided launch set by dimensionless time \(C_d k/(\eta\epsilon)\). The sampled speed scale is \(\epsilon R_\epsilon\), the acceleration scale is \(\epsilon^2R_\epsilon\), the local potential varies by \(O(R_\epsilon)\), and the invariant cap and birth volumes are comparable. This estimate can be read with the physical time unit \(\ell/\sqrt{T_s/m_s}\). [Residence, invariant measure and reversal counting](../2026-12-09-conceptual-stellarator-design/bounce-count.md)

This construction establishes compatibility of two formerly separate mechanisms at fixed finite order. Sending \(d\) to infinity is not justified: matching a global polynomial field to all orders in a connected Euclidean vacuum would force its period to vanish, and the shape and Fourier coefficients here are not uniformly conditioned in \(d\).

## An off-axis well between the two tori

There is a stronger version in which the whole ball of trapped particles occupies the *annulus between* the two persistent magnetic surfaces. Fix a radial probe \(p=(r_0,0,0)\), \(r_0>0\), before choosing \(\epsilon\). It is fixed by the same involution \(S\). In this version the first-order quadrupole at \(p\) must be \((x-r_0)y\), including its compensating dipole \(-r_0y\). The following finite interpolation uses frequencies of a single helicity and introduces no constant longitudinal frequency.

For an angular integer \(l=1,2\), and initially positive integer \(n\), set
\[
 U_{l,n}=2^l l!\, n^{-l} I_l(nr)\sin(l\theta-ns).
\]
Its value at longitudinal frequency zero by continuity is \(r^l\sin(l\theta)\). Choose two disjoint infinite arithmetic progressions of positive integers, one per \(l\). For each \(l\), the order-\((d+1)\) scalar jet of \(U_{l,0}\) at \(p\) lies in the real linear span of the jets with \(n\) in its progression. To prove this, apply any real linear functional annihilating those jets and regard its value \(f(n)\) as a function of complex \(n\). Its removable extension is entire by the Bessel series. The integral for integer-order \(I_l\) as a Fourier coefficient of \(e^{nr\cos u}\) gives
\[
  |f(n)|\le C(1+|n|)^k e^{r_0\operatorname{Re}n}\quad
                   (\operatorname{Re}n\ge0)
\]
for a fixed finite \(k\). The polar-to-Cartesian jet conversion is harmless at \(r_0>0\), and at \(s=0\) longitudinal derivatives only give powers of \(n\). Thus \(f(n)e^{-r_0n}(1+n)^{-k-1}\) is bounded analytic in the right half-plane. Under the disk map \(n\mapsto(n-1)/(n+1)\) the progression violates the necessary Blaschke zero condition for a nonzero bounded analytic function: the sum of \(1-|(n-1)/(n+1)|\) over its large members diverges. This condition also follows directly from Jensen's formula applied at radii tending to one, after removing a possible zero at the disk center. Hence \(f\) vanishes identically, including at zero. Finite-dimensional duality proves the span assertion and yields a *finite* set of modes. No coefficient or condition-number bound across degrees is implied. [Modified Bessel integral](https://dlmf.nist.gov/10.32) · [Classical disk zero condition](https://ilt.kharkiv.ua/bvi/structure/depart_e/d25/golinskii/dwnload/On%20zeros%20of%20analytic%20functions%20satisfying.pdf)

Use half the interpolated \(l=2\) combination and \(-r_0\) times the \(l=1\) combination. Their sum gives a finite harmonic scalar \(f\) with precisely the required jet of \((x-r_0)y\). Each frequency occurs in one angular mode only. For any term \(u(r)\sin(l\theta-ns)\), the corresponding second-order angular return coefficient is
\[
 \Omega_{l,n}=\frac{l}{2n}
   \left[n^2(u/r)^2+\big((u/r)'\big)^2+(l^2-1)(u/r^2)^2\right].
\]
This follows by differentiating the polar field-line equations as for the quadrupole. If \(u\) is a nonzero real multiple of \(I_l(nr)\), its series has one sign. On \(r>0\), \(n^2(u/r)^2\) has strictly positive derivative for \(l\ge1\), and \(((u/r)')^2\) is nondecreasing. The last term vanishes for \(l=1\) and is nondecreasing for \(l\ge2\). Consequently the sum of the coefficients has strictly positive angular frequency and twist at every positive radius. There is no restriction that \(r_0\) be smaller than an unknown twist radius of the interpolant. Select the first two target annuli on opposite sides of \(r_0\), leaving fixed radial clearance from both. Select a third outer collar beyond them and choose the slow time small enough that the lifted limiting rotations lie in \((0,\pi)\). The intermediate one-cell maps remain close to the identity even though the straight axis need no longer be a field line. The equal-area intersection proof only requires a shared interior point, supplied by the nearly circular disks.

Start on the invariant outer KAM wall of the straight \(s+\epsilon f\) field. The field jet matches the guide plus translated quadrupole at \(p\). Add the requested order-\(\epsilon^2\) *translated* axial cubic by the finite shape controls, and correct the bending error with the same controls. The needed wall displacement is \(O_d(\epsilon^2+\kappa)\). The potential cubic \(s^3-\tfrac32s((x-r_0)^2+y^2)\) is odd under \(S\), and the probe stays strictly inside the fixed reference domain. Patchwise jet surjectivity on the round cylinder and its symmetry restriction apply unchanged.

An order-\(\epsilon^2\) wall perturbation has a special cancellation in the return that must be checked here. For the round straight tube and guide field one, an arbitrary periodic normal velocity \(v\) produces the harmonic potential correction \(u_v\) with \(\partial_n u_v=\partial_s v\). Its \(s\)-average solves the two-dimensional disk Neumann problem with zero forcing, so is constant. Differentiating the one-cell transverse field-line ODE at fixed interior section points gives
\[
      D_{\rm wall}P[v]=\int_0^{2\pi}\nabla_\perp u_v(x,y,s)\,ds=0
\]
as a map on the disk, in every fixed derivative order. Smooth parameter dependence of the Neumann problem and finite-time return implies that the derivative with respect to the finite controls tends to zero on the nearby KAM wall. Quantitatively its size is \(O_d(\epsilon)\) in fixed norms: the fixed-rotation analytic KAM estimate gives a wall \(O_d(\epsilon)\) from round, those norms follow by restriction to a narrower strip, and the Neumann and ODE shape maps have bounded second derivatives at the smooth round base. Thus the order-\(\epsilon^2\) straight shape correction changes the return by \(O_d(\epsilon^3)\). In particular it leaves the displayed leading \(\Omega\) intact. The argument uses fixed period, fixed points of observation, and uniform smooth bounds for the chosen finite controls.

Taking \(\kappa\le\epsilon^2/K_d\) as before proves simultaneous Euclidean flux tori, uniform positive full-device transform and the same high-order birth fraction, this time throughout the annulus between the tori. This is confinement of an elementary birth set in that annulus, rather than a particle assertion for every point of either magnetic surface. For sufficiently small \(\epsilon\), the entire ball of radius \(c_d\epsilon^{1/(d-1)}\) lies in the fixed gap because the physical section radii are separated on every intermediate phase.

There is a separate aspect-ratio choice when a smaller transform is acceptable. The round wall with metric \(g_\kappa\) has exactly longitudinal harmonic field for every small \(\kappa\), so \(D_\kappa P=0\) at the round straight base as well. Compare the corrected map with the straight KAM-wall map by Taylor expansion of the Neumann/return map in \((\kappa,t)\), at that KAM wall. Its first derivative is \(O_d(\epsilon)\) and second derivative is uniformly bounded. Consequently the per-cell change is \(O_d(\epsilon(\kappa+|t|)+(\kappa+|t|)^2)\). With \(\kappa\le c_d\epsilon\) and \(|t|\le C_d(\epsilon^2+\kappa)\) the resulting \(m_\epsilon\)-step perturbation is \(O_d(c_d+c_d^2+\epsilon)\). A small fixed \(c_d\) preserves the two KAM inequalities. This permits \(N=\lceil K'_d/\epsilon\rceil\) while keeping the same Euclidean jet and thermal fraction; the full-device transform in this regime is of order \(\epsilon\). Changing the invariant area charts under these perturbations contributes only a conjugacy of a map \(O_d(\epsilon^2)\) from identity by a near-identity chart. It does not reintroduce a first-order return at the round base.

## Independent check of a direct second-order wall

For \(d\ge3\), a direct normal graph also suffices to produce the physical barrier between two magnetic tori. Let \(\kappa=1/N=\lambda\epsilon^2+O(\epsilon^4)\) with \(\lambda>0\) fixed, and use the preceding off-axis packet \(f\). Choose a finite, mean-zero-in-\(s\), straight harmonic \(g\) whose scalar jet at \(p\) agrees through degree \(d+1\) with
\[
  \lambda x s +\frac{s^3-\frac32s((x-r_0)^2+y^2)}{6}.
\]
The same progression argument supplies these jets. In detail, put \(A(n)=I_0(nr)\sin(ns)\), \(D(n)=2I_1(nr)\cos\theta\sin(ns)/n\). The requested polynomial is \(-A'''(0)/6+(\lambda+r_0/2)D'(0)-r_0^2A'(0)/4\), with primes denoting frequency derivatives. An annihilating analytic jet functional vanishes identically, hence also on these derivatives.

On \(r=a\), choose periodic functions \(h,h_2\) by
\[
 h_s=f_r,\qquad
 (h_2)_s=g_r+h f_{rr}-a^{-2}h_\theta f_\theta-h_s f_s ,
\]
with zero constants of integration in \(s\) (zero phase average). For \(f=u(r)\sin(l\theta-ns)\), \(h=u'(a)\cos(l\theta-ns)/n\). Each product from equal frequencies is proportional to \(\sin(l\theta-ns)\cos(l\theta-ns)\); all unequal-frequency products have zero phase mean because no two different modes of \(f\) share the same \(n\). These facts ensure solvability at every \(\theta\). On the actual wall \(r=a+\epsilon h+\epsilon^2h_2\), inserting the trial potential \(s+\epsilon f+\epsilon^2g\) in the conormal condition gives residual \(O_{d,k}(\epsilon^3)\) in each fixed norm. The metric correction in the longitudinal part of that condition costs \(O(\kappa\epsilon)\). The scalar \(s\) is exactly harmonic for \(g_\kappa\); the metric perturbation in the Laplacian of the remaining packet likewise costs \(O_{d,k}(\kappa\epsilon)\). The actual normalized Neumann field differs from the trial metric gradient by \(O_{d,k}(\epsilon^3)\), by the uniform compatible Neumann estimate on this near-round graph. This produces the actual vacuum field in the whole tube.

Its scalar strength in common coordinates is
\[
 S=1+\epsilon f_s+\epsilon^2\big(g_s-\lambda x+
                              |\nabla_\perp f|^2/2\big)+O_{C^k}(\epsilon^3).
\]
The precise cancellation of \(-\lambda x\) comes from the metric factor \((1+\kappa x)^{-2}\) in the squared strength. For \(R=|(x-r_0,y,s)|\), the local quadratic bowl is \(\epsilon^2[((x-r_0)^2+y^2)/4+s^2/2]\). Subtract \(S(p)\) before using the global remainder: the resulting \(O(\epsilon^3R)\) variation is smaller than the barrier \(\epsilon^2R^2\) when \(R=c_d\epsilon^{1/(d-1)}\gg\epsilon\). This matters at \(d=3\), where the unsubtracted error and the desired barrier have the same nominal order. The Hessian costs from the packets are \(O_d(\epsilon R^{d-1})+O_d(\epsilon^3)+o(\epsilon^2)\) near this ball, so choose \(c_d\) small to enforce uniform positive definiteness there. At \(p\) the strength gradient is \(O_d(\epsilon^3)\). Strong convexity and the strict sphere barrier place a true minimum \(O_d(\epsilon)\) away. Birth and energy inequalities may still use the prescribed center \(p\).

The added \(g\) has zero phase mean and contributes zero mean transverse velocity at order \(\epsilon^2\). The metric introduces no transverse velocity at that order in the guide field, and the Neumann correction is third order. Over \(N\) repeated cells the full return approaches the limiting twist at time \(2\pi/\lambda\) with error \(O_d(\epsilon)\) in every needed fixed norm. The same comparison bounds intermediate sections uniformly, keeping the whole trapping ball between the two target annuli. This second wall construction thus recovers the stated strength barrier and population exponent with explicit first and second shape formulas once finite Fourier coefficients have been chosen. Exact matching of the physical Taylor data uses the separate inverse-function construction above.
