# A thin conducting gap controls all ideal interface displacements of a tilted sheet

Let \(\Sigma\) be a smooth closed toroidal plasma edge enclosing \(D\). The core has constant \(p>0\) and a smooth curl-free field \(H\); the vacuum trace \(V\) is smooth, tangent and nowhere collinear with \(H\). The pressure jump is balanced pointwise. Assume the \(V\)-flow has a unique invariant density up to scale among signed \(L^2\) surface densities, represented by a positive smooth \(\rho\) with area average one. An analytic conjugacy in physical time to an irrational constant flow suffices. Write \(S=|\Sigma|\), \(q=p+|B|^2/(2\mu_0)\), \(Q=\partial_n q_+-\partial_n q_-\) with \(n\) directed into vacuum. A sufficient condition for stability upon adding a sufficiently close, rigid, perfectly conducting liner is

\[
                 \frac{\gamma p\, S}{|D|}+\frac1S\int_\Sigma Q\,\rho^2\,dA>0.       \tag{1}
\]

The proof controls the entire surface displacement, including variation between cells. The vacuum collar may have variable thickness. It suffices that the liner encloses \(\Sigma\), leaves a positive vacuum gap on each individual device, and is contained in a tubular neighborhood of width \(h\to0\). The only perturbed flux boundary condition used at its outer face is \(\delta B_+\cdot n_{\rm liner}=0\). If the equilibrium requires a magnetic boundary there as well, the liner may follow a nearby exterior invariant torus. [Plasma–vacuum energy principle, Bernstein et al., §3](https://doi.org/10.1098/rspa.1958.0023) · [Energy and trace conventions for this free interface](adverse-sheet-stability.md)

## Uniform compactness as the conductor approaches

Set \(b_-=\operatorname{curl}(\xi\times H)\) for the core displacement, \(b_+\) for an admissible divergence-free vacuum perturbation, and \(\eta=\xi\cdot n|_\Sigma\). The bulk force-free currents here vanish. The energy principle gives

\[
 2\delta W=\mu_0^{-1}\big(\|b_-\|_2^2+\|b_+\|_2^2\big)
       +\gamma p\|\operatorname{div}\xi\|_2^2+\int_\Sigma Q|\eta|^2\,dA .
\]

The normal traces in the same orientation are \(b_-\cdot n=\operatorname{div}_\Sigma(\eta H)\) and \(b_+\cdot n=\operatorname{div}_\Sigma(\eta V)\), by the linearized flux boundary condition. These identities hold weakly by testing the induction equation or the vacuum boundary condition. Additional restrictions on cut flux may reduce the trial class.

Consider a sequence \(h_j\to0\) with real normalized traces \(\|\eta_j\|_{L^2(\Sigma)}=1\) and bounded-above energy. Since \(Q\) is bounded, both magnetic norms and the compressive norm are bounded. The core div-curl normal-trace identity with a fixed \(H^1\) extension gives a bound on \(\operatorname{div}_\Sigma(\eta_j H)\) in \(H^{-1/2}(\Sigma)\). For the vacuum term, fix a bounded right inverse \(E:H^{1/2}(\Sigma)\to H^1(\text{one fixed outer collar})\) to the trace. Integration by parts in the *actual* vacuum gap \(\mathcal V_j\) yields

\[
 \big|\langle\operatorname{div}_\Sigma(\eta_j V),\varphi\rangle\big|
 =\left|\int_{\mathcal V_j} b_{+,j}\cdot\nabla E\varphi\,dx\right|
 \le \|b_{+,j}\|_2\|\nabla E\varphi\|_{L^2(\mathcal V_j)} .
\]

There is no outer term because of perfect conduction. The last factor is uniformly bounded by \(C\|\varphi\|_{H^{1/2}}\), using restriction of the fixed extension. For each *fixed* test it tends to zero by absolute continuity of the integral as \(|\mathcal V_j|\to0\). This gives weak convergence to zero in \(H^{-1/2}\) against every fixed \(H^{1/2}\) test. The trace estimate uses no lower bound on the vanishing gap, no transport between varying outer boundaries, and no uniform outer-surface derivative estimates.

On the fixed torus the transverse pair \(H,V\) spans the tangent plane with a smooth dual frame. In local charts, express each coordinate derivative of \(\eta_j\) as a smooth linear combination of \(\operatorname{div}(\eta_j H)\), \(\operatorname{div}(\eta_j V)\) and \(\eta_j\), undoing the zero-order divergence terms. Smooth multipliers preserve \(H^{-1/2}\). A partition of unity and the Fourier characterization of \(H^{1/2}\) therefore give

\[
 \|\eta\|_{H^{1/2}}\le C_{H,V}
 \big(\|\operatorname{div}_\Sigma(\eta H)\|_{H^{-1/2}}
     +\|\operatorname{div}_\Sigma(\eta V)\|_{H^{-1/2}}+\|\eta\|_{L^2}\big).
\]

The constant can diverge as the tilt vanishes. At fixed fields it is independent of \(h_j\). Compact embedding gives \(\eta_j\to\eta_\infty\) strongly in \(L^2\) along a subsequence, with norm one. The limiting vacuum constraint gives \(\operatorname{div}_\Sigma(\eta_\infty V)=0\). The resulting signed measure is invariant (test against smooth functions composed with the flow). Conjugacy to a constant irrational flow, or the assumed uniqueness, gives \(\eta_\infty=c\rho\). This argument allows a sign-changing trace at every finite gap.

The divergence theorem in the core and Cauchy–Schwarz give \(\|\operatorname{div}\xi_j\|_2^2\ge|\int_\Sigma\eta_j\,dA|^2/|D|\). Passing to the limit, the infimum of \(2\delta W\) on unit \(L^2\) traces has

\[
 \liminf_{h\to0}\inf 2\delta W \ \ge\
 \frac{\gamma p S/|D|+S^{-1}\int_\Sigma Q\rho^2\,dA}
      {S^{-1}\int_\Sigma\rho^2\,dA}.
\]

If (1) holds there is a positive \(L^2\) interface gap at every sufficiently small admissible \(h\). In fact a positive \(H^{1/2}\) interface bound holds there for these fixed fields. The trace estimates bound \(\|\eta\|_{H^{1/2}}^2\) by a fixed multiple of \(\|b_-\|_2^2+\|b_+\|_2^2+\|\eta\|_2^2\). Absorb the last term and the adverse bounded surface contribution using the positive \(L^2\) gap. For \(\eta=0\), bulk energy is nonnegative and fluid relabelings can be neutral. A convenient stronger sufficient test is

\[
       \frac{\gamma S}{|D|\langle\rho^2\rangle_A}
              >\sup_\Sigma(-Q/p)_+, \qquad
       \langle\rho^2\rangle_A=S^{-1}\int_\Sigma\rho^2\,dA .
\]

## Orders of limits for the tilted N-220 branch

Take a fixed transverse action tilt in the normalization of the [current cone](current-pressure-cone.md). The covector \(a+\sigma b^\circ\) of the first action variation is uniformly bounded in the physical first-cell metric as \(\epsilon\to0\), by the full-turn clock and \(b^\circ=du/(2\pi)\). Choose \(|\sigma|\) strictly above the supremum of the limiting ratio \(4\pi r_*/\iota\); the actual ratio converges uniformly on a cell, and the guide, its unique rectifying covectors and the torus are equivariant under cell shifts. On the small accepted graphs \(V-H=t(a+\sigma b^\circ)^\sharp+o_\epsilon(t)\), with \(\mu_0p/t\to\omega\cdot a\) in dimensionless units. These give a common upper bound on \(|V-H|/t\) and a positive lower bound on \(\mu_0p/t\) by first restricting \(\epsilon\), then \(t\) on that device. [Physical-time clock and periodic suspension](shaped-sheet-curvature.md) · [Smooth action-graph construction](moving-sheet-extension.md)

The signed traction satisfies \(\mu_0Q={\rm II}(V,V)-{\rm II}(H,H)\). On the target torus \(\|{\rm II}\|_\infty=O(1)\) while \(\|{\rm II}(H,\cdot)\|_\infty=o(1)\) as \(\epsilon\to0\) in the dimensionless physical metric. Indeed the surface embeddings on a cell converge with two derivatives to the circular cylinder, its outward normal is radial, and the limiting \(H\) is axial. The field and surface geometry repeat on every cell. Expanding the two quadratic forms thus gives \(\sup|Q|/p=o(1)\) in inverse minor-length units in these ordered limits, even though \({\rm II}\) itself does not become small.

For the core field, the invariant probability in its suspension starting at section angle \(u\) is \(du\,dT/(2\pi\overline T_N)\), with \(T\) the physical flow time. On each cell \(dT/ds=1+O(\epsilon)\) and \(dA/(du\,ds)=r_*+o(1)\), uniformly; successive cells differ by a section-angle rotation. Hence the area-normalized invariant density tends uniformly to one over the *whole torus*. At fixed \(\epsilon\), the smooth accepted angular conjugacies of \(V\) converge in \(C^1\) to those of \(H\), so their normalized invariant densities converge uniformly to the corresponding core density. No uniform action-to-density derivative is needed. The area-to-volume ratio tends to \(2/r_*\) in the same minor-length units. Thus (1) is strictly satisfied for small \(\epsilon\) followed by small accepted \(t>0\). The final small gap is chosen **after** these fields have been fixed. No clearance, noncollinearity margin or mode-energy constant uniform in \(t\) follows.

The result applies to a passive conducting liner added inside the original vessel. In a field model allowing a prescribed static normal flux on this rigid conductor, its interior face may be a parallel surface. If it must be magnetic, the Diophantine tilted trace has nonzero ambient twist for small \(t\) at fixed \(\epsilon\) by continuity from the N-220 guide, and the exterior divergence-free KAM theorem gives enclosing magnetic tori accumulating from outside. The thin-gap proof works along that sequence. One may continue the *static* field through the liner and place impressed windings farther out if those are independently included in the exterior model. A finite set of coils or isolated conductive turns is not a closed perfect liner; its vacuum perturbations need not satisfy the zero-flux outer condition used here. Stability with only the original distant vessel, finite-resistivity wall response, attainable engineering clearance, and tilt-current allowances at a specified operating pressure remain separate tests. [Supported exterior fields and winding caveats](original-wall-winding.md) · [Divergence-free KAM accumulation, Corollary 6.3](https://arxiv.org/pdf/2104.08149#page=25)
