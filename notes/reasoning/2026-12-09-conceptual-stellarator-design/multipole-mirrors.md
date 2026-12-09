# A family of magnetic mirrors with higher-order cancellation

Three rotating quadrupoles suffice to improve the proved fraction of Maxwellian births trapped in a Euclidean torus from \(c\varepsilon^5\) to \(c_2\varepsilon^3\). More generally, for every **fixed** integer \(K\ge1\), a choice of \(K+1\) axial harmonics gives a lower bound \(c_K\varepsilon^{\,1+4/K}\) for all sufficiently small positive \(\varepsilon\). The mechanism is to cancel the first-order contribution to the strength throughout a larger ball about the mirror minimum. The construction retains two nested magnetic surfaces and allows finite coils. All statements below are analytic arguments in the static vacuum guiding-centre model.

## An explicit harmonic potential

Use cylindrical coordinates \((r,\theta,s)\) in the straight Euclidean cell, with \(s\) of period \(2\pi\). The potential on its cover is

\[
 \Phi=s+\varepsilon^2 I_0(r)\sin s+\varepsilon f,\qquad
 f=\sum_{n=1}^{K+1}\frac{4h_n}{n^2} I_2(nr)\cos(2\theta-ns),
 \qquad h_n=\binom{K+1}{n}.
\]

The modified Bessel equation gives harmonicity and the series gives smoothness on the axis. The longitudinal period of \(d\Phi\) is \(2\pi\). The leading transverse term of harmonic \(n\) is \((h_n/2)r^2\cos(2\theta-ns)\). Thus \(h_n\) is its rotating transverse Hessian amplitude. The first two members are

| Order | \(h_n\) | Coefficients of \(I_2(nr)\cos(2\theta-ns)\) in \(f\) | Birth probability lower bound |
|---|---|---|---|
| \(K=1\) | \(2,1\) | \(8,1\) | \(c_1\varepsilon^5\) |
| \(K=2\) | \(3,3,1\) | \(12,3,4/9\) | \(c_2\varepsilon^3\) |

The first row is the [original two-harmonic field](helical-review.md) at its amplitude \(2\varepsilon\), including the strength of its axial mirror. Each helix in the table has positive amplitude. Alternating signs at \(s=\pi\) arise from its spatial phase.

## How much of the strength variation cancels?

At \(p=(0,0,\pi)\), the transverse Hessian of \(f\) is \(-\operatorname{diag}(1,-1)\), since \(\sum_{n=1}^{K+1}(-1)^n h_n=-1\). At positive integer orders the finite-difference identity gives

\[
 \sum_{n=1}^{K+1}(-1)^nh_n n^j=0
 \quad(1\le j\le K).
\]

These identities follow by applying \((t\partial_t)^j\) to \((1-t)^{K+1}\) at \(t=1\). Put \(w=s-\pi\). In the power series of \(f_s\), the terms of transverse degree \(2+2l\) and axial degree \(j\) have a common coefficient proportional to \(\sum(-1)^nh_n n^{1+2l+j}\). Indeed \(I_2(nr)/n^2\) supplies \(n^{2l}\), differentiating once in \(s\) supplies \(n\), and expanding the axial phase supplies \(n^j\). The remaining angular factor times \(r^{2+2l}\) is a homogeneous Cartesian polynomial. Every term through total degree \(K+1\) therefore vanishes. At total degree \(K+2\), the moment is \((-1)^{K+1}(K+1)!\). In particular the transverse-degree-two, axial-degree-\(K\) term survives.

Let \(S=|\nabla\Phi|\). On a fixed small ball, \(S=1+\varepsilon f_s+\varepsilon^2 G_\varepsilon\), where \(G_\varepsilon\) and its first three spatial derivatives are uniformly bounded for fixed \(K\). This follows by analytic Taylor expansion in \(\varepsilon\) about the unit guide field. The axis value at \(p\) is \(1-\varepsilon^2\) and \(\nabla S(p)=0\). The Hessian at \(p\) is diagonal, with eigenvalues

\[
 d_\perp=\frac{\varepsilon^2}{1-\varepsilon^2}-\frac{\varepsilon^2}{2},
 \qquad d_\perp,\qquad d_s=\varepsilon^2 .
\]

For the transverse entries the first term comes from squaring the transverse field Jacobian. The second comes from the \(r^2/4\) coefficient of \(I_0(r)\cos\pi\). The transverse second derivative of \(f_s\) cancels, and transverse parity rules out mixed axial terms.

For \(|X-p|\le d\), Taylor's theorem now bounds the change in the strength Hessian by \(C_K(\varepsilon d^K+\varepsilon^2d)\). Choose \(d=\kappa_K\varepsilon^{1/K}\) with \(\kappa_K>0\) sufficiently small. On that ball \(U\), the Hessian lies between positive multiples of \(\varepsilon^2\) as quadratic forms, \(|\nabla S|\le C_K\varepsilon^2 d\), and \(\min_{\partial U}S-S(p)\ge c_K\varepsilon^2d^2\). The constants at each use can depend on \(K\).

## Trapped births and time

Fix species, temperature and a compact positive moment interval independently of \(\varepsilon\). Choose a spatial birth ball of radius \(\kappa' d\) about \(p\), and a positive parallel-velocity interval \(v_1\varepsilon d<v_\parallel<v_2\varepsilon d\). Constants \(\kappa',v_1,v_2>0\) can be fixed small enough that the conserved \(H/\mu=S+mv_\parallel^2/(2\mu)\) stays strictly below the boundary strength. Bent and coil fields can be required to have strength, gradient and Hessian errors smaller than fixed small multiples of \(\varepsilon^2 d^2,\varepsilon^2d,\varepsilon^2\) on \(U\). The fixed spatial and velocity cuts therefore select an all-time trapped cohort in each physical cell, with spatial excursion at most \(C_Kd\).

The full-device guiding-centre Maxwellian has spatially constant marginal, and its phase density has a positive lower bound on the selected moment and velocity range after removal of its volume normalization. Each copy of the birth box has spatial volume of order \(d^3\) and velocity width of order \(\varepsilon d\). The fixed toroidal cross-section has total volume at most \(C_K N\) for \(N\) cells. Thus the full Maxwellian probability of the \(N\) boxes is at least \(c_K\varepsilon d^4=c'_K\varepsilon^{1+4/K}\). In particular the third harmonic permits \(d\) of order \(\sqrt\varepsilon\) and \(v_\parallel\) of order \(\varepsilon^{3/2}\). This improves a proved lower bound. It supplies no upper bound on the trapped population of the two-harmonic field. [Birth law and normalization](thermal-scaling.md)

The field lines have positive axial speed near \(p\). Along a unit field line \(b\), the second derivative of \(S\) lies between positive multiples of \(\varepsilon^2\) on \(U\). The Hessian term has these bounds and the curvature term \(\nabla S\cdot\nabla_b b\) is smaller, since the field is smooth and bounded away from zero with bounded first derivative and \(d\to0\). Frozen lines therefore reach simple mirrors on both sides of each birth. For the actual guiding centre \(|\dot v_\parallel|\le C_K\varepsilon^2d\), and the local potential has oscillation \(O_K(d)\). Sampling every \(c_K/\varepsilon\) gives a bounded number of visits to the positive-velocity birth box before the next negative excursion. The invariant energy cap has phase volume at most \(C_K\varepsilon d^4\) per cell, comparable to the birth box. For every \(k\ge1,\ 0<\eta<1\), at least \(1-\eta\) of the cohort completes \(k\) negative excursions and returns to positive velocity by \(C_Kk/(\eta\varepsilon)\). Almost every birth has infinitely many transverse crossings, and every birth remains spatially trapped. [Return-count proof](bounce-count.md) · [Recurrence proof](mirror-recurrence.md)

There is also a deterministic statement for a preselected \(k\). Differentiating the parallel acceleration as in the two-mode calculation gives \(\ddot v_\parallel+a(t)\varepsilon^2v_\parallel=f(t)\), with \(0<c_K\le a\le C_K\) and \(|f|\le C_K\varepsilon^4d\) because \(|\nabla(b\cdot\nabla S)|=O_K(\varepsilon^2)\). In time \(\tau=\varepsilon t\) and velocity \(V=v_\parallel/(\varepsilon d)\), the forcing is \(O_K(\varepsilon)\) and \(V(0)\ge v_1\). The same polar-angle estimate gives \(k\) full sign excursions by \(C_K k/\varepsilon\) for **every** birth if \(\varepsilon\le c_K e^{-C_Kk}\). [Deterministic phase estimate](thermal-scaling.md)

## Transform and finite coils on the same field

The distinct axial frequencies have zero mixed terms in the second-order one-cell average. With \(u_n=(4h_n/n^2)I_2(nr)=(h_n/2)r^2+O_K(r^4)\), the per-mode rotation formula gives

\[
 \Omega_K(r)=\sum_n\frac{h_n^2}{n}
       +\frac{r^2}{2}\sum_n n h_n^2+O_K(r^4).
\]

Both the axis rotation and its derivative with respect to radial action \(r^2/2\) are positive. For the three-mode example this is \(\Omega_2(r)=83/6+15r^2+O(r^4)\). To apply the [fixed-radii proof](fixed-radii.md), choose three small disjoint annuli with positive shear. Fix \(t_K>0\) so that \(0<t_K\Omega_K<\pi\) on the collars, and use \(m=\lfloor t_K/(2\pi\varepsilon^2)\rfloor\) iterates. The limiting angle is then \(t_K\Omega_K\) with positive shear and no winding ambiguity. The local analytic error of each step remains \(O_K(\varepsilon^3)\), and summing for \(m\) steps gives \(O_K(\varepsilon)\). With Diophantine frequencies in these fixed twist intervals, the same argument constructs the straight outer wall and two separated tori of one bent vacuum field.

For fixed \(K,\varepsilon\), choose \(N\) large enough for the bending errors above and the fixed analytic KAM tolerances. The positive-standoff [coil error estimate](coil-error.md) gives a field error \(O_K(1/M)\) for \(M\) contours per cell on the interior complex collars and in the required real derivatives. Taking \(M\ge C_K\varepsilon^{-2-2/K}\) makes this error a sufficiently small multiple of the well gap. On the \(m\)-step field-line return it contributes \(O_K(\varepsilon^{2/K})\), which tends to zero for fixed \(K\). Thus the finite [coil field](coil-realization.md) supports both of its own invariant tori and the trapped cohort. At \(K=2\) the sufficient count is \(C_2\varepsilon^{-3}\) per cell.

The order \(K\) must be chosen first. The binomial amplitudes, the largest axial frequency, analytic bounds, annuli, thermal constants and allowable amplitude all depend on it. For any fixed \(\gamma>0\), choosing \(K\ge4/\gamma\) gives a family with a lower bound \(c_\gamma\varepsilon^{1+\gamma}\). Taking \(K\) to infinity at fixed amplitude has no justification in this proof. A positive thermal fraction independent of wave amplitude, effective engineering constants and a finite-pressure plasma remain open.

## An obstruction to a fixed ball for a fixed leading profile

Suppose more generally that \(\Phi=s+\varepsilon f+O_{C^1}(\varepsilon^2)\) on a common connected straight periodic tube, with fixed single-valued periodic harmonic \(f\). If a fixed ball \(U\) and \(p\in\operatorname{int}U\) satisfy \(\min_{\partial U}|\nabla\Phi|>|\nabla\Phi(p)|\) along a sequence \(\varepsilon\downarrow0\), the expansion of the strength to first order gives \(f_s\ge f_s(p)\) on the entire boundary. The scalar \(f_s\) is harmonic. The weak and strong minimum principles make it constant on \(U\), hence throughout the tube by unique continuation. Periodicity on the central longitudinal line makes that constant zero.

If the first-order perturbation retains the straight axis and its transverse Hessian there is a nonzero quadrupole \(H\), the resulting \(f\) is independent of \(s\). The matrix \(H\) is constant along the axis, symmetric and traceless by transverse harmonicity. For a smooth perturbation with the axis maintained, the field-line linearization over one cell is \(I+2\pi\varepsilon H+O(\varepsilon^2)\). Its two distinct real first-order exponents have opposite signs, giving a hyperbolic axis. Thus a single fixed leading quadrupole cannot simultaneously give an amplitude-independent ball barrier and the elliptic-axis mechanism used above. This obstruction is specific to this perturbative ansatz and this test for a barrier.
