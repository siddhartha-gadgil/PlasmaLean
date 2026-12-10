# Can singular plasma carriers support the shaped current sheet?

| Field | Value |
| --- | --- |
| ID | N-347 |
| Kind | Weak kinetic momentum balance, curvature obstruction and current bound |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-222 sharp ideal state, N-225 Maxwell transmission, N-330 shaped tilted sheet, N-335 principal curvature, N-337 magnetic jump |
| Dependency requirement | A fixed sharp interface, the same one-sided fields, nonnegative massive carriers with locally finite momentum flux, and the specified identification of pressure or normal traction |
| Produces | Three tests for an exact sharp sheet, a necessary normal load in pascals, and a thin-layer limit obstruction at bounded areal inventory |
| Status | The weak surface balance and shaped geometry are manuscript results. Lean verifies shrinking-probe integration, the stationary stress virial, the phase-measure exclusions, the quantitative estimates and a common-state design exclusion. |
| Last updated | 11 December 2026 |

The magnetic jump at the third N-330 torus requires more than \(9.94\times10^5\ {\rm A/m}\) of surface current. Replacing the ideal current by particles concentrated on that torus gives the current its own positive momentum flux. Three measurements decide whether that flux is compatible with the sharp equilibrium.

| Measurement on the same state | Consequence for the prescribed sheet |
| --- | --- |
| C4 uses one third of the full raw kinetic trace, including the carriers as a measure | Scalar force balance at even one time excludes a nonzero carrier current. |
| The regular bulk raw trace supplies at least the declared pressure in volume integral, and the total momentum virial is stationary or returns to its initial value | The integrated stress excludes the stationary sheet, or its persistence over the return interval. Bulk anisotropy and uncounted carriers are allowed. |
| Only the actual regular bulk normal traction is known to match across the interface | On a strictly convex patch of the fixed torus the current must vanish at almost every pulse time. Both the bulk and sheet populations may evolve. |

The ideal MHD configuration supplies the magnetic and pressure comparison used below. N-225 excludes ordinary currents from furnishing its magnetic jump. The tests here allow surface phase measures, including cold directed streams and multiple species with opposite charges. N-322 and N-324 use incident hot particles and velocity tails. The tests here use their surface momentum flux and also apply to bounded velocity support. [Original sharp equilibrium](../reasoning/2026-12-10-shaped-wall-equilibrium/README.md) · [Ordinary kinetic transmission](../reasoning/2026-12-10-shaped-wall-equilibrium/kinetic-interface.md) · [Thermal first contact](shaped-wall-thermal-sheet-first-contact.md) · [Tilted interface](shaped-wall-uniform-tilted-collar.md)

## The current and its momentum flux

Let the static smooth closed surface \(\Sigma=\partial\Omega\) have unit normal \(n\) from the core to the exterior. Brackets mean exterior minus interior. The magnetic fields are tangent and \(E=0\), so Ampère transmission and ideal pressure balance prescribe
\[
 K=\mu_0^{-1} n\times[B],\qquad
 \Delta p=p^- -p^+=(|B_+|^2-|B_-|^2)/(2\mu_0)>0.
\]
Consequently \(|K|\ge\Delta p/B_{\max}\) wherever \(|B_\pm|\le B_{\max}\). N-330 has \(\Delta p=480652.9902\) Pa, \(B_{\max}<5.12\) T and in fact \(|[B]|>1.25\) T on sufficiently weakly shaped members. We use \(\mu_0<1.257\times10^{-6}\ {\rm H/m}\). The current is continuous and nonzero everywhere. [End-field estimates](shaped-wall-affine-thermal-current.md)

For species \(s\), write \(v=p/(\gamma m_s)\) and let \(F_s\ge0\) be its surface phase measure. Define the sheet momentum \(g=\sum_s\int p\,dF_s\), surface current \(K=\sum_s q_s\int v\,dF_s\) and symmetric momentum flux \(S=\sum_s\int\gamma m_s\,v\otimes v\,dF_s\). These can all be measures in the base variables. Every test below uses their action on the surface and, for an evolving state, against compactly supported time tests. We assume the moments used exist locally. A signed charge current can cancel between species; each term of \(\operatorname{tr}S\) is nonnegative.

## C4 measures the entire kinetic trace

Suppose the field and scalar force equation are interpreted as distributions and \(p_{\rm meas}=\operatorname{tr}\Pi_{\rm reg}/3+p_\Sigma\), with surface pressure measure \(p_\Sigma=\operatorname{tr}S/3\). C4 requires
\[
  \operatorname{Div}\!\left[\left(\tfrac13\operatorname{tr}\Pi_{\rm reg}\,I+
     M(B)\right)dx + I\,dp_\Sigma\right]=0,\qquad
  M(B)=(|B|^2 I/2-B\otimes B)/\mu_0.
\]
Here the regular stress is locally integrable, including across a bounded jump of \(B\). Let \(d\) be signed distance and take the vector test \(Y_\epsilon=d\,\chi(d/\epsilon)\,n\,\phi\), with \(n=\nabla d\) on a collar, \(\chi=1\) near zero and smooth of compact support, and \(\phi\) a smooth local scalar test. Its gradient is uniformly bounded, vanishes eventually off \(\Sigma\), and equals \(\phi\,n\otimes n\) on \(\Sigma\). Dominated convergence removes the entire regular contribution. The scalar surface stress pairs with the remaining gradient as \(\int\phi\,dp_\Sigma\), so \(p_\Sigma=0\). Positivity forces \(v=0\) almost everywhere for every sheet population. Ampère then gives \(K=0\), contradicting the field.

This argument needs no carrier stationarity, no prescribed bulk normal pressure, and no choice for the product of a discontinuous magnetic field and a singular current. It is applicable to any fixed time at which the stated static scalar balance holds. It also applies to a time-averaged scalar balance with positive time weight. If the actual instrument counts only thermal species, subtracts drift energy, or samples only open bulk volumes, identifying its output with the entire raw trace as a measure requires separate evidence.

## C4 measures the regular bulk trace

Suppose the scalar pressure comparison counts only regular matter but equals \(\operatorname{tr}\Pi_{\rm reg}/3\) in the bulk. For the stationary sharp fields subtract the known ideal stress \(pI+M(B)\) from actual total momentum conservation. The spatial stress difference is
\[
  T_{\rm diff}=(\Pi_{\rm reg}-pI)\,dx+S.
\]
Assume the difference has compact support, for example the actual exterior is the prescribed vacuum and the field is unchanged up to the liner. Equivalently one can use an enclosing cut with coincident exterior traction. Testing each stationary divergence row on its Euclidean coordinate, times a cutoff equal to one on the support, gives
\[
       0=\int\big(\operatorname{tr}\Pi_{\rm reg}-3p\big)\,dx+
           \int_\Sigma\operatorname{tr}S .
\]
It suffices that the first term be **nonnegative**. The second then forces every surface carrier to be at rest. For example, if the declared pressure counts only the regular thermal species' raw trace, any omitted fast regular species can only increase that first term. Uncounted moving sheet carriers still make the second term positive. This excludes any such *stationary combined momentum state*, even with anisotropic regular stress and an arbitrary one-sided normal traction. When the carriers and the bulk evolve, the right-hand side instead equals \(d\int x\cdot dm_{\rm diff}/dt\), where \(m_{\rm diff}\) includes all their momentum. The same conclusion follows on a pulse whose endpoint momentum virials agree and whose first term has nonnegative time integral. An otherwise unconstrained finite-time change of that virial can store the impulse.

## A fixed sheet with matched actual bulk normal traction

For an evolving solution let \(T_b=\Pi_{\rm reg}+M(B)\) be the regular total stress. Its normal traces exist on both sides. Assume weak conservation of the **combined** momentum up to the sheet, with no additional surface force, field momentum concentration or material surface stress. The static Maxwell field carries no momentum. The singular terms consist of the sheet momentum \(g\), its flux \(S\), and the ordinary traction jump \([T_b]n\,dA\). In the weak surface equation they give
\[
  \int (\partial_tY)\cdot dg+\int \nabla Y:dS
       =\int Y\cdot[T_b]n\,dA\,dt .
\]
Piecewise regular bulk fields with a distributional Green formula and these normal traces suffice. This is the embedded weak equation in ambient Euclidean coordinates; it includes the normal force needed to bend particle orbits. [Cermelli, Fried and Gurtin on local interfacial balance](https://doi.org/10.1017/S0022112005006695)

Use the same signed-distance test. Its value and time derivative vanish on the sheet; its gradient gives the nonnegative double-normal surface flux. Hence \(n^TSn=0\) as a measure. This forces \(v\cdot n=0\) for every positive species measure, and in particular \(Sn=0\) and \(g\cdot n=0\). Use a second test \(Y=\phi n\). The time derivative again pairs to zero since the geometric normal is fixed. The derivative of \(\phi\) pairs to zero by tangency. The result is the local curvature identity
\[
             [T_b]_{nn}\,dA\,dt=D_\Sigma n:S.                 \tag{1}
\]
We use outward curvature positive on a sphere. At a principal frame \((e_1,e_2)\) the right side is \(\sum_s\int\gamma m_s(k_1v_1^2+k_2v_2^2)\,dF_s\). Tangential velocity can vary in location, momentum, species and time. A normal force from a strut, membrane, or another concentrated constitutive stress changes (1).

Every such compact core has an open patch where both principal curvatures are strictly positive. Choose any \(o\in\Omega\) and maximize \(|x-o|\) on \(\overline\Omega\), obtaining \(x_*\in\Sigma\) and \(R_*=|x_*-o|>0\). The enclosing ball gives \(x_*-o=R_*n(x_*)\). For a unit-speed surface curve \(\gamma\) through \(x_*\), with initial velocity \(w\), the restricted second derivative gives \(0\ge 1+R_*n\cdot\gamma''=1-R_*\langle D_w n,w\rangle\). Continuity gives an open patch with \(D_\Sigma n\ge I/(2R_*)\) in the tangent planes. This local convexity holds even on a torus whose inner side has negative Gaussian curvature.

If \([T_b]_{nn}=0\) there, (1) forces \(\operatorname{tr}S=0\) on the patch and hence its current vanishes for almost every time. A persistent prescribed jump gives a nonzero current there on every time interval of positive length. The same test works if the matched normal load is known only after integration against one strictly positive space-time weight on the patch. It does not require stationary distributions, nor stationarity of their integrated momentum virial.

For the fields here the actual residual, in pascals, is
\[
           [T_b]_{nn}=\Delta p-(\Pi^-_{nn}-\Pi^+_{nn}).
\]
An isotropic bulk realizes the prescribed ideal normal pressure. Measuring only the bulk raw scalar trace permits a different \(\Pi_{nn}\), hence a positive residual can in principle bend moving sheet carriers. The virial test above still applies under stationarity or recurrence. For a single evolving pulse with hidden bulk anisotropy, the scalar-bulk measurement alone does not establish the local normal-traction hypothesis.

## How much unmatched normal load is required?

For areal number densities \(N_s\) let \(\Lambda=\sum_s q_s^2N_s/m_s\). For any unit tangent direction \(e\), weighted Cauchy–Schwarz gives
\[
 |K\cdot e|^2
 \le \left(\sum_s\int\frac{q_s^2}{\gamma m_s}dF_s\right)
       \left(\sum_s\int\gamma m_s(v\cdot e)^2dF_s\right)
 \le\Lambda\, e^TS e .
\]
If \(\Lambda=0\), there are no charged carriers. On a patch with \(D_\Sigma n\ge\kappa I\), choose \(e\) along \(K\). Equation (1) requires \([T_b]_{nn}\ge\kappa |K|^2/\Lambda\) when the densities exist. The weighted integral version works for Radon measures: multiply the species phase measures by a common nonnegative test weight, align the local direction with the prescribed \(K\), and use the integrated inventory in the denominator. This gives the same bound on the integrated load with \(\left(\int\phi |K|\right)^2\) in the numerator. On the supporting-ball patch of N-330, the magnitude bound gives a required load exceeding \(4.94\times10^{11}/(R_*\Lambda)\) Pa for \(R_*\) in metres.

There is also a bound independent of the major radius at a fixed reference minor scale. In the cylindrical limit the third torus has minor radius \(4A\) m with \(0.68<A<0.70\); its strong principal curvature tends to \(1/(4A)>0.35\ {\rm m}^{-1}\), and that direction tends to the circular meridian. The other eigenvalue is separated from it and tends to zero. The inner axial magnetic component is 5 T; the exterior component satisfies \(z^2(1+A^2/6)<26.209\), hence \(z<4.94\) T. The meridional projection of \(n\times[B]\) has magnitude \(5-z>0.06\) T. Uniform \(C^2\) convergence of the surface, the eigenvalue gap, and uniform convergence of its two field traces imply that the strong principal direction of each sufficiently weak member sees more than \(0.05\) T of equivalent surface current. On the elliptic patch the other principal curvature contributes a nonnegative load. At dilation \(\lambda>0\), this gives
\[
       [T_b]_{nn}>
       \frac{0.35}{\lambda\Lambda}
        \left(\frac{0.05}{1.257\times10^{-6}}\right)^2
       >\frac{5.50\times10^8}{\lambda\Lambda}\ {\rm Pa}.
\]
The first inequality uses the strong-direction current floor and \(k_1>0.35/\lambda\ {\rm m}^{-1}\); the magnetic jump is unchanged under dilation. For example, a stipulated areal susceptibility at most \(3\times10^{12}\) in these SI units would require more than \(1.83\times10^{-4}/\lambda\) Pa. The ideal model specifies no areal carrier inventory. An arbitrarily large mobile inventory removes a uniform positive lower bound in pascals while leaving the exact zero-load exclusion intact. [Curvature of the actual surface](shaped-wall-kinetic-momentum-symmetry.md) · [Axial field formula](shaped-wall-reflected-thermal-pedestal.md)

The bulk-raw-trace virial also gives a finite duration test when the endpoint virials differ. Write \(J=\int_\Sigma |K|\,dA>0\). Suppose \(\int_\Sigma\Lambda\,dA\le\Lambda_{\rm tot}\) throughout a pulse of length \(T\). Cauchy–Schwarz applied across position and phase gives \(\int_\Sigma\operatorname{tr}S\ge J^2/\Lambda_{\rm tot}\). Thus the momentum virial must gain at least \(TJ^2/\Lambda_{\rm tot}\). If its magnitude is at most \(M_*\) at the endpoints, the necessary condition is
\[
                  T J^2\le 2M_*\Lambda_{\rm tot}.
\]
For matter within radius \(R\) of the chosen origin, an endpoint bound is \(M_*=R E_{\rm particles}/c\) with \(E_{\rm particles}\) an upper bound on total relativistic energy including rest energy. This uses \(c|p|\le\gamma m c^2\) and the static zero-electric comparison. The duration inequality uses finite budgets and permits unequal endpoint virials. The N-330 field alone supplies neither budget.

## What follows for shrinking ordinary layers

In a local surface tube of width \(w\), include the normal-coordinate volume Jacobian in the integrals across its thickness. If the integrated projected ordinary current tends to a nonzero \(K_e\) and the integrated susceptibility remains at most \(\Lambda_0<\infty\), the same Cauchy estimate gives
\[
       \liminf_{w\to0}\int_{\rm layer}p_{\rm raw}\,ds
           \ \ge\ |K_e|^2/(3\Lambda_0)>0 .
\]
Here \(p_{\rm raw}=\sum_s\int\gamma m_s|v|^2f_s/3\), and the assertion can equally be made after surface localization by a positive test. The positive mass of the scalar pressure concentrates on the limiting surface. Suppose in addition that the scalar balance residual tends distributionally to zero and the regular stresses converge with no other surface concentration that can cancel it. Uniformly bounded magnetic fields have no magnetic-stress concentration on a vanishing-volume tube. With bounded off-layer pressure mass and sufficient local compactness of the pressure measures, the shrinking-probe argument then excludes that sharp limit. For the normal-traction version, assume convergence of the momentum, normal traces and stress measures, no concentrated field or material stress, and convergence of the carrier moments (or a controlled positive kinetic defect). A positive extra tangent stress cannot cancel the elliptic lower bound. Smooth finite-width layers can change either the limiting stress or the inventory scaling. A finite-width front carrying magnetic volume current is a separate case. [Finite thermal layer with turning field](shaped-wall-thermal-trace-arc.md) · [Evolving closed vessel](shaped-wall-reacting-trace-arc.md)

The conclusions apply to the pressure-bearing sharp realizations of N-222 and N-330 with the respective measurement hypotheses. The N-220 harmonic field alone prescribes no such particle sheet. Motion of the interface, new concentrated field stresses, or exclusion of selected carriers from scalar thermometry changes the relevant test. The three cases above specify exactly which data a competing sharp realization would have to supply. [Lean measure, virial and current proofs](../../PlasmaLean/Design/KineticSurfaceStress.lean)
