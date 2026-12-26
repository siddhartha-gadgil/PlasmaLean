# A long-wave external kink that survives redistribution of the current

In a straight cylinder of radius \(a\) and periodic length \(L\), put \(T_e=K/a\), where \(K/r\) is the azimuthal vacuum field, and let \(B_e\) be its constant axial field. If \(B_eT_e\ne0\), **every static isotropic, ideal screw-pinch equilibrium with this free edge admits a negative-energy rigid helical translation for sufficiently large \(L\)** with a transparent exterior. The current can be smooth, reversed in parts of the plasma, or carried on finitely many material interfaces. The explicit sufficient period is
\[
 L>\frac{\pi a(A+B_e^2)}{|B_eT_e|},\qquad
 A=\frac2{a^2}\int_0^a B_z(r)^2r\,dr.
\]
The amount of enclosed current enters through \(2\pi aT_e/\mu_0\). Its distribution drops out of this particular test. A second derivation below also covers a nonradial interior sharing the same circular periodic edge and exterior. All statements concern a static, unflowing equilibrium, uniform magnetic permeability, and a freely moving material plasma edge with no structural surface tension or surface elasticity. Each limits the interpretation for other configurations.

## Direct energy-principle check

On each smooth material layer write \(B=T(r)e_\theta+Z(r)e_z\), \(q=p+|B|^2/(2\mu_0)\), and assume a regular axis, \(T(0)=0\). Force balance gives \(q'=-T^2/(\mu_0r)\), and \([q]=0\) at every sheet; brackets denote outer minus inner trace. Allow arbitrary finite jumps of \(T,Z,p\) consistent with this relation. Use the \(m=1\) translation \(\xi=(e_x+i e_y)e^{ikz}\), with \(k=2\pi n/L\). Its divergence vanishes and its normal trace at every radius is \(\eta=e^{i(\theta+kz)}\). Divide \(2\mu_0\delta W\) by \(2\pi aL\) for this unit complex amplitude. Any negative sign applies to a real perturbation as well. [Bernstein, Frieman, Kruskal and Kulsrud, ideal plasma/free-boundary energy principle](https://doi.org/10.1098/rspa.1958.0023)

In the cylindrical orthonormal frame, after dropping the common phase of \(Q=\operatorname{curl}(\xi\times B)\),
\[
 Q=\left(i(kZ+T/r),-(kZ+T'),-Z'\right),\quad
 \mu_0J=(0,-Z',T'+T/r).
\]
The directional current term in the energy has a plus sign with this ordering. In particular \((\xi^*\times Q)_\theta=Z'\), \((\xi^*\times Q)_z=-2kZ-T'-T/r\). Hence
\[
 |Q|^2+\mu_0\Re\{J\cdot(\xi^*\times Q)\}=2k^2Z^2-2T'T/r.
\]
Both pressure-volume terms vanish by incompressibility. Integrating the second term separately over each material layer \((r_-,r_+)\) gives \(-[T^2(r_+^-)-T^2(r_-^+)]/a\). The interface contribution is \(\mu_0[q']|\eta|^2=-[T^2]|\eta|^2/r\) per unit interface area. Its area relative to the outer edge is \(r/a\). Adding all layers and all interfaces, including the interface to vacuum, leaves exactly \(-T_e^2/a\). This calculation uses ordinary one-sided traces at a sheet.

In the vacuum the normal perturbation is \(g=i(kB_e+T_e/a)\eta\) at \(r=a\). The corresponding minimum vacuum magnetic energy is \(N(1,k)|g|^2\), where \(N>0\) is the inner Neumann-to-Dirichlet compliance for this Fourier harmonic, with inner outward normal \(-e_r\). The resulting exact restricted energy is therefore
\[
 {\cal W}(k)=aA k^2+N(1,k)(kB_e+T_e/a)^2-T_e^2/a. \tag{1}
\]

## Wavelength, finite collar and the Kruskal–Shafranov limit

At infinity, finite perturbation energy selects \(K_1(|k|r)\). Its logarithmic derivative gives
\[
 N_\infty(1,k)=a\,\frac{K_1(x)}{K_1(x)+xK_0(x)}<a,\qquad x=a|k|>0 .
\]
At \(k=0\) the decaying solution is \(1/r\) and \(N_\infty=a\), giving neutral translation. These computations concern the perturbation energy; annular truncation also defines the calculation when the background vacuum itself has infinite energy. Equation (1) gives
\[
 {\cal W}_\infty(k)\le a(A+B_e^2)k^2+2B_eT_e k .
\]
All opposite-helicity modes with \(0<|k|<2|B_eT_e|/[a(A+B_e^2)]\) are unstable in the ideal energy-principle sense. The fundamental gives the period stated above. In a long family one can instead select the nearest lattice wave number to \(k_*=-B_eT_e/[a(A+B_e^2)]\) to retain a strict margin approaching \(B_e^2T_e^2/[a(A+B_e^2)]\). For \(A=B_e^2\), the sufficient condition reads \(|2\pi a B_e/(L T_e)|<1\), the familiar periodic Kruskal–Shafranov scale. This identifies the exterior field-line pitch; calling it the interior edge safety factor additionally requires matching the corresponding edge pitch. Distributed pinches have further internal stability criteria. Line tying changes the displacement class. [Newcomb, variational treatment of the diffuse linear pinch](https://doi.org/10.1016/0003-4916(60)90023-3) · [Kruskal–Shafranov derivation and historical references](https://magnetohydrodynamics.physics.wisc.edu/lecture20.html)

Place an auxiliary coaxial ideal boundary at \(c>a\) and impose zero normal perturbation there. Monotonicity of the radial Dirichlet energy in \(k^2\), or its dual Neumann variational principle, gives \(N_c(1,k)\le N_c(1,0)=aC\), \(C=(c^2+a^2)/(c^2-a^2)\). Minimizing this upper bound in \(k\) yields
\[
 k_c=-\frac{CB_eT_e}{a(A+CB_e^2)},\qquad
 {\cal W}_c(k_c)\le-\frac{T_e^2}{a}\frac{CB_e^2-(C-1)A}{A+CB_e^2}.
\]
This is strictly negative whenever \(2a^2 A<(c^2+a^2)B_e^2\). Thus a **finite** trial collar suffices, and \(c\) can be chosen before the period. Nearby allowed wave numbers preserve the sign. The annular perturbation, extended by zero through \(c\), is distributionally divergence-free. A tangentially vanishing vector potential at \(c\) is constructed by radial integration in this nonzero Fourier mode. Its zero extension is admissible in the full exterior magnetic-energy variational principle. The trial can have a tangential magnetic jump at its support boundary because only its curl potential and integrated magnetic energy enter. A conductor supporting a prescribed equilibrium DC return current can be inside the collar if its **incremental** static permeability is \(\mu_0\), its impressed perturbation currents are zero and no current or flux constraint introduces additional shielding. A perfectly conducting physical wall inside the collar imposes its own normal-flux condition and requires the corresponding smaller compliance domain. [Compact trial and wall coupling](finite-wall-transfer.md)

## A material-coordinate proof and its extension

For a real translation use \(u(z)=(\cos kz,-\sin kz)\). The material map \(F_\lambda(x_\perp,z)=(x_\perp+\lambda u(z),z)\) has unit Jacobian for every \(\lambda\) and advects all internal ideal interfaces. In material variables the ideal magnetic field changes by \(D F_\lambda B=B+\lambda B_z u'\). The internal-energy integral stays constant because every material volume and entropy stays fixed. The second derivative of the internal magnetic energy is exactly \(\mu_0^{-1}k^2\int B_z^2\,dV\). The normalization by the real integrated normal amplitude, \(\int_{\partial{\rm core}}|\xi\cdot n|^2\,dS=\pi aL\), gives \(a k^2 A\) with \(A=(\pi a^2L)^{-1}\int B_z^2\,dV\). Orientation of \(u\) is important for the exterior term linear in \(k\). [Newcomb, Lagrangian formulation of magnetohydrodynamics](https://www-thphys.physics.ox.ac.uk/people/AlexanderSchekochihin/notes/PlasmaClassics/newcomb62.pdf)

In particular the same test works for **any** static perfectly conducting interior for which this motion is admissible, with finite \(A\), inside the same circular cylinder, provided the exterior vacuum energy and prescribed-source work depend only on the moving outer edge and the same prescribed exterior flux data. To see the exterior contribution without differentiating the vacuum functional twice, compare with a constant axial reference interior and choose its constant pressure to give the same edge total pressure. Both equilibria have the identical exterior, identical deformed boundary for every \(\lambda\), and identical external flux/source ensemble, so their exterior energy curvatures agree. Subtract the two internal curvatures just computed and apply (1) to the reference. Only stationarity of the total equilibrium is used, and hence acceleration of the chosen material path cannot affect the total second variation. This extension asks for an existing equilibrium with matching surface traction and a single common free edge; it does not construct such interiors or apply to a conducting solid insert tied to the laboratory.

## What transfers to a physical wall

* A passive thin shell of finite surface conductance, or an Ohmic layer of finite conductivity with electrically insulating faces, has a finite cost \(\gamma D\) on this compact-potential trial, in addition to plasma inertia \(\gamma^2 M\). This assumes magnetoquasistatic induction, fixed impressed perturbation sources, and no imposed perturbation voltage. For static margin \(d>0\), \(M>0\), and \(0\le D<\infty\), the pencil remains negative at every \(0<\gamma<2d/(D+\sqrt{D^2+4Md})\) in consistent energy units. The source of the sign is the static free-boundary energy. Equality of permeability alone cannot specify the dynamic response of a conductor or its external circuit. [Haney and Freidberg, variational treatment of resistive walls](https://hdl.handle.net/1721.1/95019) · [Fitzpatrick, thick-wall model](https://doi.org/10.1063/5.0239148)
* A strict negative trial persists on an **existing** family of gently bent, repeatedly shaped equilibria that converges in local coordinates, on a fixed collar and each material layer, to this straight equilibrium. Sufficient assumptions include uniform piecewise \(C^1\) convergence of the fields and pressures, \(C^2\) convergence of interface and collar charts, uniformly positive layer widths and bounded finite material coefficients. Move the displacement through the charts, keep common normal motion of all internal sheets, gauge-correct the vacuum tangential-potential trace at the plasma edge, and extend by zero through \(c\). Each normalized per-cell integral then converges. Select full-torus wave numbers near a strict negative \(k\), with nontrivial cell character when the full equilibrium and hardware have the repeated-cell symmetry. This gives a negative trial on sufficiently close members; an arbitrary bent stellarator or isolated proposed smooth-pressure solution needs its own equilibrium and margin.
* A negative static direction for an ideal self-adjoint dynamics implies negative spectrum under the usual closed, semibounded energy realization. A finite positive-rate negative pencil is a stricter variational diagnostic, but the claim that the dissipative system has a particular growing **eigenmode** needs a spectral existence argument. For distributed currents the indefinite volume term and possible internal continua remain. The trace-normalized compactness proof for a current-free core assumed nonnegative bulk terms and spanning interface fields. It cannot be invoked from (1) alone. The finite-pulse displacement and \(80\ {\rm s}^{-1}\) rate in the separate reference apply to the specified current-free-bulk equilibrium and wall coefficients. Neither a uniform rate nor a nonlinear loss time follows here. [Reference model and its spectral hypotheses](finite-wall-transfer.md)

The calculation leaves concrete escape routes. A current-neutralized core has \(K=0\), eliminating this linear-in-\(k\) drive; \(B_e=0\) also eliminates the cross term. A short period can exclude the sufficient wave band, and a close ideal conductor can change the result. These observations specify which quantities must change to escape this trial, without asserting stability in the other modes or a particular confinement performance.
