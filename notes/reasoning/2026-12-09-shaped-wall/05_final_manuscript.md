# A prescribed wall with an annular particle well and two winding surfaces

## Existence statement

Fix a cell length of \(2\pi\), a minor radius \(a>0\), a marked radius \(0<r_0<a\), an integer \(d\ge3\), and a positive lower target \(\iota_*\) for rotational transform. There is a family of embedded solid tori in Euclidean space whose walls are radial graphs with just two powers of a small amplitude \(\epsilon\). Their unique vacuum fields of circulation \(2\pi\) **per cell** have the following properties for all sufficiently small positive \(\epsilon\).

1. Two nested embedded magnetic tori straddle the marked radius with fixed positive radial clearance. In the untwisted circular frame their transforms are two fixed positive Diophantine numbers greater than \(\iota_*\).
2. Every cell contains a strict, nonzero, three-dimensional minimum of magnetic strength in the annulus between those surfaces. It lies within \(O(\epsilon)\) of the marked probe. There is an open set of true collisionless, static, zero-electric-field Littlejohn guiding centres confined forever to pockets of radius \(C_d\epsilon^{1/(d-1)}\) between the same tori.
3. For uniform whole-device spatial births and a Maxwellian of fixed positive temperature, the mass of this set is at least \(c_d\epsilon^{1+4/(d-1)}\). Species, field and length units, temperature, target radii and winding margins are fixed before taking the small-amplitude limit. In particular degree five gives \(c_5\epsilon^2\). The major radius grows as \(L\epsilon^{-2}\), with a fixed choice of \(L>0\).

The proof constructs the physical wall first from a finite Fourier prescription. It solves the Euclidean Neumann problem on that wall and uses the filled field for *both* the magnetic and the particle statements. Constants are existential. The calculation is an informal mathematical proof.

**One fixed choice.** With \(a=1\), \(r_0=1/2\), \(d=5\), take \(L=2^{-37}\). There is a concrete packet with frequencies 1 through 26 and rotations \(\sqrt2/8\) and \(\sqrt2/2\). A rational interval calculation certifies all three interpolation systems, gives all 52 signed packet amplitudes as enclosures, and bounds the limiting action shear below by 6 and 27 on the two collars. The exact amplitudes are specified by finite matrix inverses. The theorem applies for sufficiently small \(\epsilon\) with those inputs fixed. Its admissible upper threshold is not evaluated. [Fixed wall recipe and exact checks](packet-certificate.md)

## 1. Encode an off-axis quadrupole in one-handed modes

Write \(x=r\cos\theta,\ y=r\sin\theta\) and \(s\bmod 2\pi\) in one straight cell. Mark \(p=(r_0,0,0)\). Use finite jets of scalar potentials through order \(d+1\). For each positive angular index \(j\), consider the real harmonic functions

\[
U_{j,n}=2^j j! n^{-j} I_j(nr)\sin(j\theta-ns) .
\]

For real \(n\to0\) they limit to \(r^j\sin(j\theta)\). At \(s=0\) the jet of this zero-frequency limit is in the real linear span of the jets with positive integer \(n\) on **any fixed arithmetic progression**. To see this, apply any real jet functional annihilating those samples. The result extends to an entire function \(F(n)\). Indeed, use the angular integral for \(I_j(nr)e^{ij\theta}\) with integrand \(e^{n(x\cos u+y\sin u)}e^{iju}\), and its counterpart with opposite angular sign. Combine them with \(e^{\mp ins}\) as a sine. The zero at \(n=0\) cancels the denominator. At the probe \(s=0\), derivatives in \(s,x,y\) cost only powers of \(n\). Thus \(|F(n)|\le C(1+|n|)^k e^{r_0\operatorname{Re}n}\) on the closed right half-plane. After multiplication by \(e^{-r_0 n}(1+n)^{-k-1}\), this gives a bounded holomorphic function. Mapping to the disk, the arithmetic progression violates the zero-set condition \(\sum(1-|z_i|)<\infty\) from Jensen's formula. Therefore \(F\) vanishes identically. The annihilator argument in the finite-dimensional real jet space also puts every Taylor coefficient at \(n=0\) in the same span. This proof is an existence argument for finite coefficients with no conditioning estimate. [Jensen's formula and the zero condition](https://fac.iitg.ac.in/rksri/MA650%20Advanced%20Hardy%20Spaces%20Notes%202022.pdf)

Use even positive frequencies for \(j=2\) and odd positive frequencies for \(j=1\), with real amplitudes. The resulting finite harmonic sum \(f\) has precisely the jet of \(xy-r_0y=(x-r_0)y\) at \(p\). No longitudinal frequency is shared by distinct transverse helicities. Each retained frequency has a single phase and helicity, a condition used twice below.

Set \(\kappa=1/N\), \(N=\lceil L\epsilon^{-2}\rceil\), \(\lambda=1/L\). Then \(\kappa=\lambda\epsilon^2+O_L(\epsilon^4)\). Choose a second finite, zero-longitudinal-mean harmonic sum \(g\) with the jet of

\[
\lambda xs+\tfrac16\left[s^3-\tfrac32s\big((x-r_0)^2+y^2\big)\right].
\]

The cubic centered on the original axis is minus the coefficient of \(n^3\) in \(I_0(nr)\sin(ns)\). The coefficients of \(n\) in this function and in \(2I_1(nr)\cos\theta\sin(ns)/n\) give \(s\) and \(xs\). The same annihilator proof applies to their finite jets, and these three polynomials span the displayed target. Dependence of \(g\) on \(L\) has no effect on the leading twist.

## 2. Shape the wall and solve for the filled field

Declare the wall by \(r=a+\epsilon h(\theta,s)+\epsilon^2 k(\theta,s)\). Choose zero-mean periodic primitives in the following order, evaluating each right-hand side at \(r=a\):

\[
h_s=f_r,\qquad
k_s=g_r+h f_{rr}-a^{-2}h_\theta f_\theta-h_s f_s .
\]

For one term \(u(r)\sin(j\theta-ns)\), its primitive in \(h\) is \(u'(a)\cos(j\theta-ns)/n\). Consequently each of the three quadratic products in the second equation has zero longitudinal average at fixed \(\theta\). Distinct frequencies are orthogonal, and \(g_r\) has zero mean. Both primitives are finite trigonometric polynomials. This is a closed-wall prescription even when the seed field has no known invariant boundary. Normal tangency follows to second order by differentiating the defining graph along the gradient of \(s+\epsilon f+\epsilon^2g\).

For the fixed degree-five example, the [wall coefficient exporter](computations/wall_fourier.py) gives outward enclosures of the coefficients of the **physical normal graph** itself. It has 26 entries for \(h\) and 114 coefficient locations for \(k\), with highest longitudinal frequency at most 52. The sum of absolute coefficients bounds the displacement. In particular \(0<\epsilon\le2^{-35}\) ensures \(3/4<r_{\rm wall}<5/4\) and an embedded solid torus. At the endpoint there are \(2^{33}\) cells. This sufficient geometric bound illustrates the scale of this particular prescription. Persistence of the two magnetic tori and the particle estimate may require smaller amplitudes.

Repeat this wall for \(N\) cells and embed by \(((N+x)\cos(s/N),(N+x)\sin(s/N),y)\). The metric in a cell is exactly \(dx^2+dy^2+(1+\kappa x)^2ds^2\). For large \(N\) the graph is smooth, bounds a solid torus and avoids the axis. The one-form \(ds\) is harmonic for every \(\kappa\), and the bending defect of the periodic part in the vacuum equation is \(O(\kappa\epsilon)\). In the graph equation the inverse metric factor on longitudinal derivatives differs from unity by \(O(\kappa)\) and multiplies a wall slope \(O(\epsilon)\). The seed's volume and boundary residuals are therefore both \(O(\epsilon^3)\) in every fixed smooth norm.

Solve the scalar Neumann correction with zero mean on the one-cell quotient, and lift it through the full device. Compatibility is the divergence theorem for the same seed. On pulling back a collar of the wall to the fixed round cell, the coefficients, inverse ellipticity, trace and Poincaré constants stay uniformly bounded at every fixed regularity required. Elliptic estimates give an \(O(\epsilon^3)\) correction to the true field, with every fixed number of interior derivatives. The resulting field is the unique closed, co-closed tangent field in its period class, by the Neumann energy identity. In particular the full longitudinal circulation is \(2\pi N\). The field is nonzero for small amplitude. All estimates use one cell, so their constants do not grow with \(N\). [Period-normalized Neumann shape differentiation](https://arxiv.org/abs/2406.08178)

## 3. Field-line winding of that solution

The one-cell section map in the disk, in the physical lift of the meridional angle and with \(T=2\pi\), is

\[
P_\epsilon=\mathrm{id}+T\epsilon^2\Omega(r)\partial_\theta+O(\epsilon^3).
\]

Indeed the transverse ODE with \(s\) as clock has velocity \(\epsilon\nabla_\perp f+\epsilon^2(\nabla_\perp g-f_s\nabla_\perp f)+O(\epsilon^3)\). The metric factor on its leading transverse term costs \(O(\kappa\epsilon)\). Both single averages vanish. In the quadratic contribution, distinct longitudinal frequencies average to zero. For a single mode \(u(r)\cos(j\theta-ns)\), or its phase translate, write \(v=(u'\cos(j\theta-ns),-ju\sin(j\theta-ns)/r^2)\) in polar velocities. Averaging \(-f_s v+Dv\int_0^s v\,dt\) gives zero radial component and angular component

\[
\Omega_{j,n}(r)=\frac{j}{2n}\left[n^2(u/r)^2+((u/r)')^2+(j^2-1)(u/r^2)^2\right].
\]

Sum over the retained modes. For \(j=1,2\) and \(u\) a real multiple of \(I_j(nr)\), the power series of \(u/r\) has a common coefficient sign and nonnegative powers. The last term drops out at \(j=1\), and at \(j=2\) it also has a series with nonnegative squared coefficients. Each nonzero mode thus contributes positively and strictly increasingly for \(r>0\) (already the first term does). In particular \(\Omega\) and its derivative in \(I=r^2/2\) have positive lower bounds on any compact interior annulus. The scalar jet constraint forces a nonzero packet. This positivity is the reason that achieving local cancellation in the first-order potential preserves winding.

Choose disjoint radial collars on either side of \(r_0\), both away from the wall and axis, with a fixed gap to the marked probe. Choose \(L\) so that \(L\Omega>\iota_*\) on both, then choose one Diophantine number in the interior of each interval of \(L\Omega\). Now fix that \(L\) when forming \(g,k,N\). Comparison of each section step with the time-\(T\epsilon^2\) flow of \(\Omega(r)\partial_\theta\) costs \(O(\epsilon^3)\). Discrete Grönwall over every \(0\le j\le N\) gives \(O_L(\epsilon)\) cumulative error. The argument also holds in every fixed finite derivative norm on narrower collars. Differentiate the near-identity recurrence, whose first derivative is \(1+O(\epsilon^2)\) and whose higher derivatives are \(O(\epsilon^2)\), and induct on derivative order. In particular the **full toroidal return** converges to \((I,\theta+2\pi L\Omega(r))\) with its physical angular lift.

Magnetic flux gives the section area form with smooth density \(1+O(\epsilon)\). Flatten it by a near-identity change of coordinates. Exactness on either annular collar follows by extending the map and its area primitive over the disk bounded by the magnetic wall. The one-turn map preserves that disk. Thus the exact twist-map invariant-circle theorem, with finite differentiability chosen sufficiently high for the fixed Diophantine constants, gives embedded curves of the two **specified** frequencies close to the chosen circles. One may apply the local a-posteriori version to the approximate circle and its nonzero average shear. A cutoff of a local exact generating function also extends the map on a narrower collar if a global annular twist map is used. The lifted rotations agree with the physical numbers, including their integer parts, by the full-turn displacement bound. [González-Enríquez and de la Llave, Theorem 47](https://empslocal.ex.ac.uk/people/staff/mag208/publications/GdlL07.pdf) · [Analytic invariant-circle formulation](https://web.mat.upc.edu/jordi.villanueva/publications/kam.pdf)

Suspending each curve through one full turn gives an embedded magnetic torus. The uniform bound for intermediate iterates, and the \(O(\epsilon)\) displacement during each partial cell, keep their sections inside the respective radial collars, with clearance on both sides of every copy of the marked point. They are polar graphs for small amplitude by the same \(C^1\) estimates. The between-surfaces placement holds over the entire device.

## 4. Energy barrier and whole-device fraction

Write \(X=(x-r_0,y,s)\) near the probe and let \(S=|B|\) for the filled field. In the bending metric the expansion, uniform in fixed interior derivative norms, is

\[
S=1+\epsilon f_s+\epsilon^2\left(g_s+\tfrac12|\nabla_\perp f|^2-\lambda x\right)+O(\epsilon^3).
\]

The translated quadrupole has zero \(s\)-derivative and its squared transverse gradient is \((x-r_0)^2+y^2\). The prescribed jet of \(g\) cancels the physical \(-\lambda x\) bend term. The order-two coefficient therefore has at \(p\) zero gradient and quadratic part \(s^2/2+((x-r_0)^2+y^2)/4\). The first-order term \(f_s\) vanishes through degree \(d\). On the coordinate ball of radius \(t=c\epsilon^{1/(d-1)}\), the error it contributes to the Hessian is at most \(C_d\epsilon t^{d-1}\). Choose \(c\) sufficiently small; all other varying Hessian errors are \(O(\epsilon^2t+\epsilon^3)\). The Hessian of \(S\) in these local coordinates is then bounded above and below by fixed positive multiples of \(\epsilon^2\). At \(p\), \(|\nabla S|=O(\epsilon^3)\). As \(t/\epsilon\to\infty\), strict convexity puts the minimum inside the ball within \(O(\epsilon)\) of \(p\), and gives a boundary strength gap at least \(c'\epsilon^2t^2\) above a sufficiently small fixed central fraction of the ball. At the critical point this is a genuine physical Morse minimum. The coordinate balls have uniformly comparable physical distances and volumes.

Give the births a fixed interval \(0<\mu_1<\mu<\mu_2\), a ball of radius \(c't\) about each probe and \(c_1\epsilon t<v_\parallel<c_2\epsilon t\) with fixed, sufficiently small positive coefficients. The conserved energy \(H=mv_\parallel^2/2+\mu S\) gives \(H/\mu<\min_{\partial U}S\) with strict margin. No such orbit crosses its enclosing ball. The nonzero field, bounded velocity and compact energy sublevel in its regular domain provide continuation for all time. Each pocket is inside the annulus on the physical device, including in a whole neighborhood of the cell seam. The particle theorem requires neither a guiding centre tied to a particular magnetic surface nor vanishing instantaneous drift. [Littlejohn's guiding-centre equations](https://doi.org/10.1017/S002237780000060X)

The \(N\) disjoint pockets each contribute volume of order \(t^3\), and total volume is comparable to \(N\). The velocity-space Jacobian after gyro-angle integration is \(2\pi S\,d\mu\,dv_\parallel/m\). Its lower bound and the Maxwellian density on the chosen compact moment and velocity intervals are uniform, giving probability at least \(c_dt^3\epsilon t\). This proves the stated fraction and all-time result. Fixed-temperature constants can be different for different charged species. The argument gives no effective device dimensions or exact omnigeneity, and the full particle orbit can differ from its guiding centre.

A common positive subset also makes repeated true mirror reversals for all bounce counts. If a regular magnetic surface passes through the Morse minimum, its small regular wells have unequal bounce actions at the same energy. [Uniform bounce clock](annular-bounces.md) · [Action obstruction](morse-action-obstruction.md)
