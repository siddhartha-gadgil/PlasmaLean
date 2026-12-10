# Static pressure layers that keep the vacuum field lines

Let $H$ be a vacuum field throughout a connected Euclidean domain $D$, with $\nabla\cdot H=\nabla\times H=0$. Put $S=|H|^2$ and $h=H\cdot\nabla S$. **If $h$ is nonzero anywhere, every smooth static scalar-pressure equilibrium of the form $B=fH$ on any connected open subset of $D$ has constant $f$ and constant $p$.** A nonzero strict interior magnetic-strength minimum suffices. The N-220 filled vacuum has such a minimum. Its two nested invariant tori also cannot carry a pressure jump by using different scalar multiples of the same vacuum solution on their two sides. The nonvacuum branches that change the magnetic field direction are outside this conclusion. [N-220 strength well](../2026-12-09-shaped-wall/05_final_manuscript.md) · [Pressure-bearing branch](nominal-eccentric-pulse.md)

## Smooth static fields

Use $\mu_0J=\nabla\times B$, $J\times B=\nabla p$ and $g=f^2$. Solenoidality gives $H\cdot\nabla f=0$. The vector triple product then gives

$$
 2\mu_0\,dp=-S\,dg,\qquad H\cdot\nabla g=0.
$$

Since the left hand side is exact, $dS\wedge dg=0$. Contracting with $H$ yields $h\,dg=0$, including at critical points of $S$ and zeros of $f$. The equations also hold for $C^1$ multipliers and pressure, taking the exterior derivative in distributions. The Cartesian components of $H$ are harmonic and hence real analytic in the interior; no analytic boundary or global single-valued potential is required. If $h$ is nonzero somewhere in $D$, its nonzero set is open and dense in every open subset. Continuity therefore forces $dg=0$. Connectedness and continuity of $f$ imply that $f$ is constant, including its sign, and then $dp=0$. In particular a smooth multiplier that changes sign or vanishes on a subregion cannot glue two distinct equilibria. If an unchanged nonzero circulation of $H$ is imposed, the constant multiplier is one.

At an interior critical point, $\nabla h=(D^2S)H$. Any nondegenerate critical point with $H\ne0$ gives the required nontriviality of $h$. Even for a degenerate strict minimum with $H\ne0$, the integral curve through the minimum is nonconstant and cannot carry constant $S$ in its neighborhood. Equivalently a single measured mirror segment with changing field strength is a sufficient input. The condition is imposed once on the connected analytic continuation of $H$, so an attempted smooth current layer outside the well still fails.

Nulls of $H$ elsewhere do not affect the proof for a regular multiplier. A null of a nontrivial analytic vacuum field even suffices independently to make $h$ nontrivial. Write $H=\nabla\Phi$ near the null and let $P_d$ be the leading nonconstant homogeneous term of the analytic potential, of degree $d\ge2$. At a nonzero extremal value of $P_d$ on the unit sphere, with direction $e$, $\nabla P_d(e)=dP_d(e)e$. Euler's identity then gives $\nabla P_d(e)\cdot\nabla|\nabla P_d|^2(e)=2(d-1)dP_d(e)|\nabla P_d(e)|^2\ne0$. This is the leading coefficient of $h(te)$, of degree $3d-4$. A singular multiplier at a null calls for a specified weak field and stress.

There is a local residual test for a proposed approximate layer. With the magnetic field exactly solenoidal set $\mathcal R=2\mu_0\,dp+S\,dg$. Then $\iota_H d\mathcal R=h\,dg$. In a subregion where $|h|\ge h_*>0$, a pressure-producing multiplier gradient requires $|d\mathcal R|\ge h_*|\nabla g|/|H|$. This concerns a derivative of the residual and cannot be inferred just from a small force error in supremum norm.

## Weak fields and enclosed current sheets

For a locally bounded Sobolev multiplier $f\in W^{1,1}_{\rm loc}$ the identities above hold almost everywhere and distributionally. The zero set of the nontrivial analytic $h$ has Lebesgue measure zero, so the weak derivative of $g$ vanishes almost everywhere and $g$ is constant on each connected component. If $g>0$, $dg=2f\,df$ then implies $df=0$ almost everywhere as well. For a locally bounded BV multiplier and distributional stress balance, the same derivation gives the measure identity $h\,Dg=0$: the BV chain rule gives $H\cdot Dg=0$ from $H\cdot Df=0$, and the divergence of the conservative stress gives $2\mu_0Dp=-S\,Dg$. In that class singular gradients can be supported on the analytic zero set. This proof alone does not eliminate them. [Mityagin, analytic zero sets](https://doi.org/10.1134/S0001434620030189)

For finitely many ordinary smooth interfaces take piecewise $C^1$ fields and pressure with a common smooth vacuum $H$. The classical result makes $f$ and $p$ constant in each connected phase. Write $[\,\cdot\,]$ for the difference across an interface with unit normal $n$. The divergence condition is $[f]H\cdot n=0$. Wherever $[f]\ne0$ the surface must be magnetic. In the absence of a mechanical membrane or independently applied surface load, continuity of the normal stress there requires

$$
 [p]+\frac{S}{2\mu_0}[f^2]=0.
$$

A jump in squared strength, and therefore a pressure jump, requires $S$ constant on the connected interface component. Equal-magnitude sign reversals can carry surface current $n\times[B]/\mu_0$ on a tangent surface with continuous pressure. A nonzero normal component forces both traces of $f$, and hence both traces of $p$, to agree.

For a closed interface bounding a bounded subdomain $U$ wholly filled by the same regular vacuum $H$, constant $S=c$ and tangency are impossible for a nonzero field. The vacuum virial with the Euclidean dilation gives $\int_U S=\int_{\partial U}(x\cdot n)S=3c|U|$. Subharmonicity, $\Delta S=2|DH|^2\ge0$, gives $\int_U S\le c|U|$. The remaining case $c=0$ forces $H=0$ throughout $U$ and hence throughout $D$. This excludes pressure jumps on *any* nested filled magnetic torus of N-220, even when the interface position is freed. Open sheets meeting the wall, singular fields in the enclosed region, different magnetic directions across the interface, and independent mechanical loads have different hypotheses. [Quantitative wall-strength virial](../2026-12-09-shaped-wall/wall-strength.md)

## An exact static example with $h=0$

Take an actual Euclidean solid torus $(R-R_0)^2+z^2<a^2$ with $R_0>a>0$. The smooth nonzero vacuum $H=(C/R)e_\phi$, $C\ne0$, is tangent to its wall. Here $S=C^2/R^2$ is constant on each circular field line. Set

$$
 f=R/R_0,\qquad B=(C/R_0)e_\phi,\qquad
 p=p_*-\frac{C^2}{\mu_0R_0^2}\log(R/R_0).
$$

Then $J=(C/\mu_0R_0R)e_z$ and $J\times B=\nabla p$ exactly. A pressure offset makes $p>0$ on the closed vessel. The example has zero rotational transform and a varying pressure trace on a rigid conducting wall. A uniform magnetic field on a straight periodic cylinder supplies another elementary example: any smooth, positive transverse multiplier gives $p+f^2 S/(2\mu_0)=\mathrm{constant}$ and permits a radial pressure profile. More generally, where $h=0$, choosing $g=G(S)>0$ gives a global scalar pressure by a one-variable quadrature. For a more general $g$, a closed force one-form must also have zero periods to define a global pressure. Schief's static constructions of several equilibria sharing field-line geometry expressly impose constant magnetic magnitude on individual lines. [Schief, nested toroidal flux surfaces](https://doi.org/10.1017/S0022377803002472)

## Steady field-aligned flow and pressure closures

For steady *incompressible* scalar-pressure ideal MHD put $v=uH$, $B=fH$, and let $\rho>0$. Solenoidality and incompressibility give $Hf=Hu=0$, where $H$ acts as the field-line derivative. Steady mass conservation gives $uH\rho=0$. Thus $g=f^2$ and $w=\mu_0\rho u^2$ are first integrals even at zeros of $u$. Because $(H\cdot\nabla)H=\nabla S/2$, the momentum equation becomes

$$
 2\mu_0\,dp=-S\,dg-w\,dS.
$$

Taking the exterior derivative yields $dS\wedge d(g-w)=0$. The same dense-set argument as before proves the classification

$$
 g-w=C,\qquad 2\mu_0p+wS=C_p
$$

on each connected smooth phase of the mirror-bearing vacuum. Conversely these constants and the stated divergence and mass conditions give stationary momentum and induction, since $v\times B=0$. The direct calculation covers the limiting case $C=0$. For nonzero $C$ this relation recovers the known field-aligned transformations from a static seed. An arbitrary multiplier is admissible only if the required first integrals exist. The two specified KAM tori alone give no smooth global flux label. [Bogoyavlenskij's symmetry transformations](https://doi.org/10.1103/PhysRevE.66.056410) · [Evangelias and Throumoulopoulos, §II.1 and Eq. (7)](https://arxiv.org/abs/1810.06868)

For example $B=H$, $v=u_0H$ and constant $\rho$ give $p=p_*-\rho u_0^2S/2$. The flow can be sub-Alfvénic, with $\mu_0\rho u_0^2<1$. Inertial acceleration supplies the pressure gradient while the magnetic current is zero. The static scalar C4 equation would still require constant pressure. If the *additional* adiabatic ideal-gas closure $v\cdot\nabla(p/\rho^\gamma)=0$ is required, mass conservation and incompressibility give $v\cdot\nabla p=0$. Dotting the momentum equation with $v$ then gives $\rho u^3 h/2=0$. On the analytic mirror-bearing geometry, continuous $u$ consequently vanishes. Barotropic pressure with advected density has the same consequence. Heating, compressibility and nonparallel flows require different equations.

A static tensor-pressure variant also has an exact example on this very vacuum. Keep $v=0$, $B=H$, and choose constant $c$ and $p_*$ with $p_*>|c|\sup S/2$. Set $P=p_*I+c(H\otimes H-SI/2)$. The vacuum Maxwell stress has zero divergence, hence $\nabla\cdot P=J\times B=0$. The perpendicular and parallel pressures are $p_*-cS/2$ and $p_*+cS/2$; the scalar trace mean is $p_*-cS/6$. This is a macroscopic gyrotropic stress with its own wall traction. A kinetic distribution realizing it, suitable stability, and an operating heat balance remain additional requirements.
