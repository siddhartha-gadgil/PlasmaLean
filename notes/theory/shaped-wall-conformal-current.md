# Which angular currents can the original shaped wall support?

| Field | Value |
| --- | --- |
| ID | N-339 |
| Kind | Complex geometry of the physical wall and a finite-time kinetic obstruction |
| Addresses | G-1, G-2, G-8, Q-30, Q-39 |
| Depends on | N-220, N-231, N-278, N-315, N-330, N-335, N-337, N-338 |
| Dependency requirement | The original analytic wall at positive admissible shaping, or either original magnetic mark at sufficiently weak shaping. The particle statement uses electrostatic electric force, specular traces where invoked, and at most dipolar angular sources. |
| Produces | Vanishing of the ambient conformal Killing algebra tangent to each of three physical surfaces, and an upper bound on currents that can be carried by angular dipoles |
| Status | Manuscript geometric and Vlasov reductions. Lean verifies the highest-frequency polynomial eliminations, the special conformal norm, angular test and conditional current bound. |
| Last updated | 11 December 2026 |

In a symmetric chamber, a particle distribution with just an angular monopole and dipole can carry current while its physical pressure tensor stays isotropic. On the original shaped conducting wall, every such dipole vanishes on every energy shell that can reach an open wall patch. This holds at each interior time of a finite interval during which the angular form persists. For a neutral, electrostatic gas filling the chamber with a connected equipotential wall, the plasma current must vanish everywhere. There is a separate obstruction internal to the two original magnetic marks that can be used even when the enclosing liner changes. [Filled cylinder](shaped-wall-affine-thermal-current.md) · [Filled axisymmetric torus](shaped-wall-affine-thermal-torus.md)

## A spatial symmetry forced by the angular distribution

For a massive species let \(u=K(p)+q\phi(x,t)\), \(E=-\nabla\phi\), \(v=p/D\), where \(D=\sqrt{m^2+|p|^2/c^2}\). Write
\[
 f=a(x,u,t)+b(x,u,t)\cdot p .
\]
Allow arbitrary smooth energy dependence and different coefficients for every species. On a positive-radius momentum sphere, let the kinetic source contain only spherical harmonics of degrees zero and one, including the possibility of zero source. Since \(\dot u=q\,\partial_t\phi\), multiplying the Vlasov equation by \(D\) and projecting onto degree two leaves exactly the trace-free part of \(p^T(\nabla_x b)|_u p\). Indeed, time derivatives, the electric force acting directly on \(p\), and the magnetic term \(q(p\times B)\cdot b\) all have degree at most one on this sphere. Evaluation on axial directions and their bisectors gives
\[
 \partial_i b_j+\partial_j b_i=\tfrac23(\nabla\cdot b)\delta_{ij}
\]
at fixed \(u,t\). Sharp spatial truncation of this equation to a favored plasma region would require an actual kinetic boundary or a change in the angular law.

Every solution on a connected Euclidean open set in three dimensions is the restriction of a single polynomial
\[
 b(x)=A+\Omega\times x+\lambda x+2(C\cdot x)x-|x|^2 C .
\]
For example, differentiate the conformal Killing equation and permute indices to express the second derivatives of \(b\) in terms of the first derivatives of \(\operatorname{div}b\). Commuting another pair of derivatives forces \((n-2)\operatorname{Hess}\sigma+I\Delta\sigma=0\), \(\sigma=(\operatorname{div} b)/n\). In dimension three the Hessian vanishes, giving exactly the displayed fields. Specular reflection makes the normal component of \(b\) vanish at each accessible regular wall point by comparing the two reflected momenta. An open patch suffices because restriction of the polynomial normal component to a connected analytic wall is analytic. [Euclidean conformal Killing fields, §2.1](https://www.epfl.ch/labs/fsl/wp-content/uploads/2022/05/CFTandGravity.pdf#page=31)

## An elliptic curve and the two top Fourier coefficients

Give the embedded torus the complex structure of its induced oriented metric. A tangent ambient conformal field restricts to a holomorphic vector field in the real-vector-field identification. On \(\mathbb C/\Lambda\) its lift is constant since its coefficient is doubly periodic and entire. The cell rotation of the device induces a holomorphic translation on this elliptic curve. Its action in the graph parameters is \((\theta,\phi)\mapsto(\theta,\phi+2\pi/N)\), hence the identity on homology. The derivative of its holomorphic lift is constant by periodicity, and the action on periods fixes that constant to one. Therefore it preserves every intrinsic holomorphic vector field. [Flux-surface conformal structure](flux-surface-holonomy.md)

An ambient conformal field vanishing on a surface patch vanishes identically. At a point of the patch its derivative annihilates the tangent plane. This derivative is a scalar matrix plus a skew matrix. Testing on a tangent vector first makes the scalar zero, and a three-dimensional skew matrix annihilating two independent vectors is zero. In coordinates centered at this point the surviving polynomial term has norm \(|C||x|^2\). Vanishing at another point gives \(C=0\). Apply this argument to the difference between \(b\) and its image by cell rotation. Since \(N\ge3\), its constant vectors \(A,\Omega,C\) must all be vertical. Writing their signed components as \(a,\omega,c\), its cylindrical components are
\[
 b_R=(\lambda+2c Z)R,\qquad b_Z=a+\lambda Z+c(Z^2-R^2),\qquad b_\phi=\omega R.
\]

In minor-length units use \(R=N+r\cos\theta,\ Z=r\sin\theta,\ s=N\phi\), with the original material wall \(r=\rho(\theta,s)>0\). At \(\theta=\pi/2\) the tangency equation multiplied by \(\rho\) becomes
\[
 c\rho^3+\lambda\rho^2+(a-cN^2)\rho+\lambda N\rho_\theta+
 2cN\rho\rho_\theta-N\omega\rho\rho_s=0.
\]
All factors have frequencies between \(-52\) and \(52\). The unique positive top harmonic of \(\rho\) comes from the mode \((4,52)\). Its coefficient \(d\) at this angle is nonzero for every positive admissible shaping, by the exact wall certificate. At frequency 156 the equation reads \(cd^3=0\). With \(c=0\), frequency 104 gives \((\lambda-52iN\omega)d^2=0\). Real and imaginary parts give \(\lambda=\omega=0\), then \(a\rho=0\) gives \(a=0\). In an ordinary polynomial encoding set \(w=e^{is}\), \(P=w^{52}\rho,\ U=w^{52}\rho_s\). Their degrees are at most 104 and \(U_{104}=52iP_{104}\). The cubic comparison extracts degree 312 after clearing, and the quadratic comparison extracts 208 after clearing afresh. Both are implemented for arbitrary lower coefficients. The conclusion is unchanged by translating or scaling the physical device. [Exact top wall coefficient and admissible geometry](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-symmetries.md) · [Polynomial proofs](../../PlasmaLean/Design/ConformalWallCurrent.lean)

## Two interior tests independent of the liner

Each original magnetic mark is also a cell-periodic analytic torus. For weak shaping, its four certified co-rotating tangent planes at common \(R,Z\) have normals spanning three dimensions. A tangent conformal field is axisymmetric by the elliptic-curve argument above, and takes the same co-rotating value at all four points. Hence it vanishes at one of them. A holomorphic vector field on an elliptic curve with a zero vanishes everywhere. Ambient uniqueness then gives \(b=0\). Thus even one marked surface excludes a nonzero conformal field tangent to it. [Four-plane certificate for each original mark](shaped-wall-marked-normal-crossings.md)

There is a way to deduce this tangency without presupposing it. Suppose that on an accessible shell containing an entire neighborhood of one original mark, the electromagnetic fields and distribution are stationary, the kinetic equation is source-free, and the magnetic field is the original guide there (a constant nonzero multiple also works). The odd equation at fixed \(u\) is \(\nabla a+q B\times b=0\). With \(\beta=\iota_B\,dV\) this implies \(d(\iota_b\beta)=0\). Since \(d\beta=0\), the local flow of \(b\) preserves \(\beta\), hence its characteristic lines. The small-time image of the mark is another invariant torus, still a graph on its section, with the same winding. The flow is isotopic to the identity in the collar and preserves the orientation of the lines for small times.

For clarity, the marked graph is locally unique among such graphs. Its full-toroidal return is strictly monotone in the radial coordinate in the angular lift, and its circle dynamics is conjugate to the prescribed irrational rigid rotation. If two compact invariant graphs intersect, the orbit of an intersection point is dense in the original graph, so the graphs agree. Disjoint nearby graphs are strictly ordered. At each angular coordinate strict twist orders the two lifted angular maps with the same strict sign. Conjugate both maps by the conjugacy taking the original to a rigid rotation. Compactness yields a uniform positive pointwise gap from the rigid rotation, or a uniform negative one. Iteration then gives different rotation numbers. Thus the image must coincide with the original, and \(b\) must be tangent and vanish. This interior test uses the actual full-turn twist hypothesis. A general field matching solely the value of the winding would need its own symmetry or graph-uniqueness test. [Full-turn twist and irrational invariant circles](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

## Which carriers remain on a finite interval?

At any fixed time all shells \(u>\max_{\bar\Omega}q\phi\) see the whole connected gas and a regular open patch of the reflecting wall. Their dipoles vanish. Lower shells on components reaching an open patch have the same conclusion. In particular, if the spectrum's dipole at each point is real analytic in positive kinetic energy, vanishing on the open tail forces it to vanish at every positive energy there. If the gas is pointwise neutral with connected equipotential boundary, Gauss's law and the Dirichlet uniqueness theorem make \(\phi\) spatially constant, so every positive energy is already covered without assuming analyticity. Both conclusions hold on any positive interval maintaining the stated angular and source assumptions. They exclude the angular dipole as a steady carrier for a loaded N-220 wall even with free energy-dependent drift amplitudes.

For smooth nonanalytic dipoles and nonconstant potential, any current at \(x\) in this class can only come from \(K\le\max q\phi-q\phi(x)\). At higher energies the spherical distribution has zero current. Consequently if the chamber potential range is at most one volt, the speed in the current-bearing population is below \(6.0\times10^5\) m/s for electrons and \(1.0\times10^4\) m/s for D/T ions. This uses \(K\ge m|v|^2/2\) and the physical particle masses. If the electron and combined singly charged ion densities are each at most \(10^{20}\) m\(^{-3}\), then \(|j|<9.8\times10^6\) A/m². A section of area at most 0.34 m² cannot carry 8 MA under these hypotheses. This is a conditional capacity calculation. Applying a wall-based bound to a separately constructed liner requires a tangency test for that liner. [Earlier section current measurement](shaped-wall-liner-current-capacity.md)

A higher angular harmonic, inductive electric field, different particle boundary law or genuinely evolving angular distribution changes the kinetic proof. A departure of the distribution from angular degree one need not produce appreciable transport over the operating interval. In particular, N-333 uses an evolving distribution and a different argument decides its gate pressure. [Reacting three-dimensional pulse](shaped-wall-evolving-thermal-pedestal.md)
