# A homogeneous pressure reservoir on the shaped guide must be radial

| Field | Value |
|---|---|
| ID | N-413 |
| Kind | Local kinetic rigidity, rate identification and quantitative angular residual |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 embedded tangent harmonic guide, N-275 momentum- and energy-matched BGK, N-351 certified mixed curvature of the actual wall, N-386/N-404 controlled buffer, N-409/N-410 first-flight exclusions |
| Requires | A nonempty open laboratory region during a positive time interval, the prescribed static vacuum field and zero electric field. The first test assumes Cartesian homogeneity and a common scalar scattering rate. The independent moving-frame test assumes smooth maintained gyrotropy and the stated parity or angular symmetry of sources on the sufficiently weak N-351 member. |
| Produces | Isotropy and rate identification in a homogeneous history, a quantitative angular residual, and rigidity of even spatially varying gyrotropic reservoirs on an actual shaped guide. With gyrotropic covariant sources the latter also covers parallel-asymmetric profiles. |
| Status | The vacuum continuation, kinetic comparison, entropy identity and spherical harmonic reduction are manuscript proofs. Lean checks the rank-one vacuum identity, strict integrated entropy implication, skew and angular estimates, and the finite-exposure consequence. |
| Last updated | 11 December 2026 |

The N-404 fuel-free buffer can track the actual core pressure. Can it retain the same construction while directing its pressure-carrying particles away from the wall? **Every spatially homogeneous solution on an open part of the actual shaped harmonic guide is radial at each momentum radius.** Conversely, on the sufficiently weak actual member, even a spatially varying reservoir which maintains local gyrotropy with the modeled BGK sources **must be homogeneous and radial**. A smooth gyrotropic transition cannot connect a tritium-free buffer to a region of positive tritium density. The second conclusion uses the certified geometry of the global guide and applies even in a buried open region. Both concern histories on a time interval. A homogeneous or gyrotropic initial state can immediately leave the corresponding class. [Controlled buffer history](shaped-wall-full-buffer-tracking.md) · [Matched kinetic model](shaped-wall-causal-burn.md)

## The guide supplies two distinct axes of rotation

Work in the laboratory Euclidean frame of a finite, bounded, connected N-220 vessel. Its magnetic field \(B\) is nonzero, curl-free and divergence-free in the interior, continuous up to its smooth compact material, and tangent there. It cannot be constant on an open region. Indeed the vacuum equations give \(\Delta B=0\) componentwise, so a local constant extends by analyticity to the whole connected vessel. If that constant were \(b\ne0\), the function \(x\mapsto b\cdot x\) would have a maximum on the material. Its tangential derivative there would vanish in every direction, including the supposed tangent \(b\), a contradiction.

More strongly, on every open ball the affine span of the values of \(B\) has dimension at least two. If the image lies on an affine line, write \(B=b_0+v\psi(x)\), \(v\ne0\). Curl-freeness gives \(v_i\partial_j\psi=v_j\partial_i\psi\), and solenoidality gives \(v\cdot\nabla\psi=0\). Contracting the first identity with \(v_i\) now gives \(|v|^2\partial_j\psi=0\). Thus three points in any open ball can be chosen with two independent differences \(u=B(x_1)-B(x_0)\) and \(v=B(x_2)-B(x_0)\). The points may be restricted to a set of full spatial measure by continuity. The argument uses the finite embedded vessel; a straight periodic cylinder can have a constant axial guide. [Embedded wall geometry](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [Continuation of vacuum field identities](shaped-wall-axisymmetric-core-matching.md)

## What a spatially varying relaxation rate can do

Suppose \(f_s(t,x,p)=F_s(t,p)\) on such an open space-time region in a fixed laboratory frame for each occupied charged species, with finite count, kinetic energy and momentum. Assume an ordinary kinetic density, an interior matched thermal target of positive temperature, and the characteristic or weak kinetic equation with locally integrable rates and moments. The common BGK target at time \(t\) has the form

\[
 M_s(t,p)=\exp(a_s-\beta K_s(p)+\xi\cdot p).
\]

It is position-independent since the underlying counts and total energy and momentum are. The vector \(\xi\) may initially be allowed to point in any direction. Charge-current neutrality alone would not set the total particle momentum to zero. Define \(L_uF=(p\times u)\cdot\nabla_pF\) and \(\alpha_s(r)=q_s/(\gamma_s(r)m_s)\), \(r=|p|\). Subtract the kinetic equations at two points, at the same time:

\[
   \alpha_s(r)L_{B(x)-B(y)}F_s=(\nu(t,x)-\nu(t,y))(M_s-F_s).                    \tag{1}
\]

The time derivative cancels because the *history* is homogeneous. The same argument allows any additional source which is identical at the two points when evaluated on that history, for instance a spatially universal binary reaction operator. For a weak equation one can first test in momentum and time. The right side of the non-subtracted equation is locally integrable in time against smooth compact momentum tests. A countable dense set of tests and Fubini give (1) in momentum distributions for almost every regular time and almost every pair of spatial points.

If the spatial rate is almost everywhere constant at this time, (1) gives \(L_{B(x)-B(y)}F_s=0\). Suppose instead that the rate difference \(\delta\) is positive for a pair of regular points, ordered as necessary. On each momentum sphere (1) is the rotation equation \((I+A_s)F_s=M_s\) with \(A_s=\alpha_s(r)L_{B(x)-B(y)}/\delta\). Its unique distributional solution is

\[
 F_s(r,\cdot)=\int_0^\infty e^{-z}\exp(-z A_s)M_s(r,\cdot)\,dz .
\]

Here \(\exp(-z A_s)\) is a rotation on the sphere. The formula follows by integrating along that rotation, or by the nonzero multipliers \(1+i k\omega_s(r)\) in its angular Fourier series. If the field difference vanishes it gives \(F_s=M_s\) directly. In all cases the solution lies between the minimum and maximum of \(M_s\) on each sphere. The target satisfies \(\beta c>|\xi|\); hence \(F_s\) is positive, both logarithms grow at most linearly in \(r\), and the integrals below are finite. This step also handles compact-support trial densities without assuming their logarithms exist beforehand.

Test (1) with \(\log F_s\) on each sphere. The rotation term integrates to zero as a derivative of \(F_s\log F_s-F_s\); its scalar coefficient is constant on the sphere. Sum over the occupied species and integrate in radius. Individual number matching and joint kinetic-energy and momentum matching give \(\sum_s\int(F_s-M_s)\log M_s\,d^3p=0\). Thus

\[
 \sum_s\int(F_s-M_s)(\log F_s-\log M_s)\,d^3p=0.
\]

Every term is nonnegative and strictly positive where the two densities differ. Therefore **a nonconstant spatial rate requires \(F_s=M_s\) for every occupied species at that time**. This proof allows a tilted matched target and uses the common rate across species. It also shows why altering the magnitude of scattering cannot cancel a magnetic rotation. [Number and joint momentum matching in this model](shaped-wall-causal-burn.md) · [Entropy minimization in kinetic mixture models](https://arxiv.org/abs/2101.09047)

Equation (1) now implies rotational invariance under every regular field difference, in both rate cases. In particular \(L_u F_s=L_v F_s=0\) for independent \(u,v\). For a smooth angular density the commutator is \(L_{u\times v}\). For an integrable one the same conclusion follows by testing rotation derivatives against smooth functions, or composing the two one-parameter rotation groups. Their axes and their Lie bracket span the three-dimensional rotation algebra. Rotations generated in this way are dense in \(SO(3)\); rotational continuity on \(L^1(S^2)\) gives invariance under every rotation. It follows that \(F_s(t,r,\cdot)\) is constant almost everywhere on almost every sphere. This applies for almost every time, and throughout the interval for a momentum-norm continuous history.

For a fuel-free region this gives a classification. The distributions are radial, the common momentum vanishes, number and total kinetic energy are constant, and the matched radial targets \(M_s\) are fixed. Choose a spatial mean of the rate that is integrable on the gate, and let its accumulated value be \(\Lambda(t)\). The homogeneous solution is exactly

\[
 F_s(t)=M_s+e^{-\Lambda(t)}(F_s(0)-M_s).
\]

If any species was initially out of equilibrium, it remains so at every finite exposure, and the rate must be spatially constant almost everywhere for almost every time. If all species start at their matched law, the distribution stays there under any common rate. Thus a homogeneous fuel-free reservoir that actually changes pressure has precisely the radial relaxation mechanism of N-386. If it also presents its physical outgoing trace to a transmitting material layer with the N-409 hypotheses, the radial fast-pressure and first-arrival tests apply. A buried region alone does not supply that trace. [Exact radial relaxation](shaped-wall-synchronized-buffer.md) · [Pressure headroom and physical material arrival](shaped-wall-buffer-energy-defect.md)

## A quantitative angular test

For trial spectra with a radial matched target, apply the degree-\(l\) spherical harmonic projection at fixed \(r>0\), \(l\ge1\). This includes even fuel-free trials with zero total momentum. Denote the projected angular density by \(g\), with the ordinary real \(L^2(S^2)\) norm. Let \(E_i\) be the difference of projected kinetic residuals at \(x_i,x_0\) for a spatially homogeneous trial, let \(u_1=u,u_2=v\), and put \(d_i=\nu(t,x_i)-\nu(t,x_0)\). Then \(E_i=\alpha_s L_{u_i}g+d_i g\). Rotation generators are skew, so

\[
 \|E_1\|^2+\|E_2\|^2\ \ge+ \left[\left(\frac{q_s}{\gamma_s m_s}\right)^2
        \frac{|u\times v|^2}{|u|^2+|v|^2}\,l+d_1^2+d_2^2\right]\|g\|^2 .
\]

To see this, diagonalize \(uu^T+vv^T\) on their plane. The smaller eigenvalue is at least its determinant divided by its trace, the displayed field ratio. For orthogonal unit axes in this plane, the sum of the two squared angular derivatives of \(g\) is at least \(l\|g\|^2\). The sum for all three axes is \(l(l+1)\|g\|^2\), while the derivative about the perpendicular axis has squared norm at most \(l^2\|g\|^2\) since the azimuthal indices satisfy \(|m|\le l\). If the rate is spatially constant the same residual estimate with \(d_i=0\) also applies to a tilted target. No positive common numerical residual follows from this formula for arbitrarily high momentum or arbitrarily small local field differences. [Spherical harmonic angular momentum and azimuthal order](https://dlmf.nist.gov/14.30)

## Turning the momentum frame with the field

A different proposal keeps the same pitch distribution relative to \(b(x)=B(x)/|B(x)|\), where the guide is nonzero. Suppose a smooth fuel-free trial has \(f_s=A_s(t,r,p\cdot b(x))\), with each profile even in its last variable and independent of \(x\) in this moving frame. Its magnetic rotation vanishes by gyrotropy. Its time derivative and BGK term are even under \(p\mapsto-p\), including for a varying scalar rate. The spatial streaming term is odd and must vanish separately. Explicitly it is

\[
 \frac{\partial_3 A_s}{\gamma_s m_s}\,p_i p_j\partial_i b_j .
\]

If a profile is nonconstant in pitch at one regular radius and time, its derivative is nonzero on an open angular band. The quadratic form \(p_i p_j\partial_i b_j\) must vanish on that band at each spatial point. A homogeneous polynomial vanishing on this open cone vanishes identically. Thus \(\operatorname{sym}\nabla b=0\) throughout the region. The Euclidean Killing equation yields \(b(x)=a+Sx\) with constant skew \(S\), by differentiation and permutation of indices. Since \(|b|=1\) on the open region, testing \(|b(x\pm h)|^2\) gives \(S h=0\) for small \(h\); hence \(b\) is constant. A harmonic magnetic field parallel to this constant direction is constant, which the actual guide excludes. A common even pitch law in the moving magnetic frame also has to be radial. N-335's two shifted pedestal profiles and symmetry analysis concern a different ansatz; here the argument uses any smooth even pitch law. [Killing directions recovered from kinetic streaming](shaped-wall-kinetic-momentum-symmetry.md)

Position-dependent amplitudes still face a geometric test. For \(f=A(t,x,r,z)\), \(z=p\cdot b(x)\), even in \(z\), the odd equation becomes \(p\cdot\nabla_x A+A_z p^T(\operatorname{sym}\nabla b)p=0\), with the first derivative at fixed \((r,z)\). Fix a ring where \(|z|<r\) and \(A_z\ne0\). In an orthonormal transverse frame write \(p=z b+\sqrt{r^2-z^2}(e_1\cos\phi+e_2\sin\phi)\). The spatial-amplitude term has only the constant and first azimuthal harmonics. The second harmonic of the quadratic term must vanish on its own. Thus for \(S=\operatorname{sym}\nabla b\),

\[
 e_1^T S e_1=e_2^T S e_2,\qquad e_1^T S e_2=0.
\]

Adding values at opposite azimuths removes the first harmonics; the two coordinate axes and the diagonal isolate these two coefficients. Locally \(B=\nabla\Phi\), and the transverse form \(S|_{b^\perp}\) is the second fundamental form of a level surface of \(\Phi\), up to the normal sign. Its two principal curvatures therefore must be equal wherever the distribution depends on pitch.

There are two independent ways to justify the absence of a compensating second harmonic. The preceding parity proof allows a general reversal-even source as long as the distribution is reversal-even throughout the interval. Alternatively let **all interacting species maintain gyrotropy** about this same static field and let their local sources be rotation-covariant. Then the sources at a fixed point are themselves gyrotropic, even if the parent spectra differ between positive and negative parallel velocities. This covers the unique energy- and momentum-matched BGK target, since its input moments are invariant under rotations around \(b\). It also covers the stated D–T reaction with rotationally invariant incident rate and conditionally isotropic CM emission. The time derivative of a maintained gyrotropic law on a static guide is gyrotropic. Both source and time derivative therefore have azimuthal order zero, and magnetic rotation vanishes. Projecting just the streaming term on order two gives the same two transverse restrictions. A gyroangle-dependent source from an independently prepared species would need its own test. A single gyrotropic time slice gives no corresponding bulk conclusion when the angular dependence of its time derivative is unknown. [Physical sources](shaped-wall-causal-burn.md)

## Why the transverse shear persists inside the vessel

N-351 shows that on the actual sufficiently weak shaped wall the mixed wall curvature \(\mathrm{II}_W(\tau,b)\) is nonzero somewhere, where \(n\) is its unit normal and \(\tau\) its unit tangent perpendicular to the guide. Both \(n,\tau\) are in \(b^\perp\). At the material, differentiating \(n\cdot b=0\) along \(\tau\) gives \(n\cdot\partial_\tau b=-b\cdot\partial_\tau n\), precisely that mixed curvature up to sign. On the transverse plane the derivative of \(b\) is symmetric as a bilinear form: it is the restriction of \(\nabla B/|B|\), and vacuum curl vanishes. Hence the mixed component of the **transverse shear** is nonzero at that wall point. N-351's geometric lower bound is qualitative here; no numerical lower bound on the shear of an arbitrarily buried region is required. [Certified mixed wall curvature](shaped-wall-gyrotropic-wall-compatibility.md)

One can continue the test into the full connected gas without choosing a global transverse frame. Write \(J=\nabla B\), \(D=|B|^2 I-BB^T\), and introduce the real-analytic tensor

\[
 \mathcal T=2DJD-\operatorname{tr}(DJ)D .
\]

At a nonzero field it is \(2|B|^5\) times the trace-free part of \(S\) on the transverse plane, extended by zero in the field direction. At the measured wall point \(n^T\mathcal T\tau=\pm 2|B|^5\mathrm{II}_W(\tau,b)\ne0\). Smooth approach from the gas gives a nonzero interior value. Since \(\mathcal T\) is analytic in the connected interior, its nonzero set is open and dense: otherwise every component would vanish on an open set and hence everywhere. This polynomial expression remains analytic even at possible magnetic nulls; gyrocoordinates are used only where the guide is nonzero.

Consequently a smooth maintained solution satisfying either angular-source hypothesis has \(A_z=0\) on every regular ring throughout the dense nonzero-shear set of any open gas region where it is gyrotropic. Continuity extends isotropy throughout that region. In the reversal-even argument the remaining odd streaming equation is now \(p\cdot\nabla_x A(t,x,r)=0\). In the covariant-source argument all interacting populations have become isotropic; the sources, time derivative and magnetic term are isotropic as well. The first azimuthal or spherical harmonic of streaming then gives the same equation. Varying \(p\) on the sphere forces \(\nabla_x A=0\). Every species is therefore **radial and spatially constant on each connected component**, including a component separated from the wall. Here the material is used only to certify the guide's geometry: the gas need not reach the material and no particle reflection condition is invoked.

In particular a pulse cannot maintain an everywhere locally gyrotropic bridge between the N-404 tritium-free buffer and the nominal hot core of positive tritium density on one connected open region under these premises. A kinetic repair on the original guide must allow actual gyrophase or spatial-position dependence beyond this maintained gyrotropic class, or alter the guide or forces. The theorem supplies no universal duration for approximate gyrotropy and does not reject a positive distribution depending on nonlocal orbit invariants. [Canonical slab contrast](shaped-wall-canonical-harmonic.md) · [Lean checks](../../PlasmaLean/Design/HomogeneousBufferRigidity.lean)
