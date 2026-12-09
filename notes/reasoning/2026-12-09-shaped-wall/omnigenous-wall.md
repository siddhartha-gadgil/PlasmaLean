# Escape from filled near-axisymmetric vacuum tori

At fixed physical size, field strength, species and temperature, sufficiently small smooth shape perturbations of an axisymmetric **filled** vacuum solid torus lose nearly the entire collisionless Maxwellian population. The proof gives finite exit times for every birth above an explicit energy threshold. There are separate estimates for first-order guiding centres and exact Lorentz particles. The estimates use the actual three-dimensional field. A second obstruction tests exact omnigeneity on the trace of a proposed magnetic surface.

## A height that every sufficiently energetic guiding centre must cross

Let \(D\) be a bounded Euclidean device with smooth nonzero static vacuum field \(B\) up to its wall. Write \(S=|B|,\ b=B/S,\ Q=|q|>0\), with mass \(m>0\), parallel velocity \(v\), moment \(\mu\ge0\), and conserved energy \(H=mv^2/2+\mu S\). There is no electric field. For a smooth bounded observable \(W(X)\) suppose throughout the closed device
\[
 |b\cdot\nabla W|\le e,\qquad
 \frac{(b\times\nabla S)\cdot\nabla W}{S^2}\ge d>0 .
\]
For physical height \(W=Z\), \(e\) is dimensionless and \(d\) has units of inverse field times inverse length. Vacuum implies \(B^*_\parallel=S\), and the collisionless first-order Littlejohn velocity gives
\[
 \mathrm{sgn}(q)\dot W\ge \frac{dH}{Q}-e\sqrt{2H/m}.
\]
Indeed its perpendicular part is \((\mu S+mv^2)(b\times\nabla S)/(qS^2)\); the coefficient in parentheses is at least \(H\). Therefore every positive-energy birth satisfying
\[
 H\ge H_*=\frac{8Q^2e^2}{m d^2}
\]
hits the wall by time \(2Q\,\mathrm{osc}_D W/(dH)\), for either charge sign. Integration to any larger time would put \(W\) outside its entire range. A solution with pre-hit times approaching a finite limit has bounded speed and bounded right-hand side on the energy cap, hence extends to a point on the closed device. If this point were interior the ODE could continue there. This proves finite-time first contact even for an absorbing wall at which the field is specified only up to the inside. No ergodicity, field-line winding, or flux foliation enters.

For a full three-velocity Maxwellian at temperature \(\mathcal T>0\) in energy units, the guiding-centre initialization is \(\mu=m|v_\perp|^2/(2S)\). Thus \(H=m|\mathbf v|^2/2\) irrespective of the birth position. The all-time retained fraction is at most
\[
 F_{\mathcal T}(H_*)=\frac{2}{\sqrt\pi}\int_0^{H_*/\mathcal T}u^{1/2}e^{-u}\,du
 \ \le\ \min\!\left(1,\frac{4}{3\sqrt\pi}(H_*/\mathcal T)^{3/2}\right).
\]
At a specified finite time \(t\), replace \(H_*\) by \(\max(H_*,\,2Q\,\mathrm{osc}_D W/(dt))\). These bounds hold for any normalized spatial birth law with the stated conditional velocity distribution. They do not assume thermalization during the flight.

A stronger bound follows by retaining the positive parallel kinetic term in the drift. Complete the square in \(d m v^2/2-Qe|v|\) to get

\[
 T_{\rm hit}\le
 \frac{Q\,\operatorname{osc}_D W}{dH-Q^2e^2/(2md)}
 \quad\text{when } H>Q^2e^2/(2md^2).
\]

In particular the last threshold can be used as the all-time Maxwellian energy cutoff. The earlier, larger cutoff keeps the simpler finite-time formula. The [standalone Lean proof](lean/WallEscape.lean) derives this sharpened inequality from the actual project orbit and its Hamiltonian conservation, given the two bounds on the physical height and routine differentiability assumptions.

### Application to the unique harmonic Neumann fill

On any axisymmetric solid torus staying away from \(R=0\), the positive longitudinal period \(2\pi c\) determines \(B_0=c\,e_\phi/R\), since this field is vacuum and tangent and the normalized Neumann solution is unique. Here \(b_Z=0\) and \((b\times\nabla S)\cdot e_Z/S^2=1/c\) identically. In fact \(\mathrm{sgn}(q)\dot Z=(\mu S+mv^2)/(Qc)\), so all positive-energy guiding centres leave this bounded fill. For any perturbed fill compute \(d,e\) from its field. Uniform \(C^1\) closeness to \(B_0\) guarantees \(d\ge1/(2c)\), and \(\|b_Z\|_\infty=e\) tends to zero. Actual tangent Neumann fields have this closeness under smooth wall deformation with fixed circulation. In a smooth shape family of size \(\delta\), \(e=O(|\delta|)\) and the preceding upper bound is \(O(|\delta|^3)\). The field need not be axisymmetric and may have nonzero boundary transform. [Roussel, Theorem 2.1 on shape differentiation of the filled field](https://arxiv.org/html/2406.08178v1)

**Physical scaling.** Set \(c=B_*R_0\), with reference major radius \(R_0\), \(v_T=\sqrt{\mathcal T/m}\), \(\rho_T=mv_T/(QB_*)\), and \(\Lambda=cd\). Then
\[
 \frac{H_*}{\mathcal T}=\frac{8}{\Lambda^2}
       \left(\frac{R_0e}{\rho_T}\right)^2,\qquad
 t_{\rm hit}\le\frac{2R_0\,\mathrm{osc}W}{\Lambda\rho_T v_T}\frac{\mathcal T}{H}.
\]
Thus a restrictive thermal ceiling needs \(e\ll \Lambda\rho_T/R_0\), with \(\Lambda>0\) actually verified. The constants need not be uniform as aspect ratio, field amplitude or spatial derivatives of the shaping vary. At constant \(B_*\) a homothetic change of length by \(L\) multiplies \(R_0\) and \(\mathrm{osc}Z\) by \(L\), so the time bound at fixed \(H\) scales as \(L^2\).

### Improving the height for a smooth family

For a fixed smooth torus of revolution and a twice smoothly varying shape, the order-\(\delta\) field-aligned component of height can be removed. This gives an \(O(|\delta|^6)\) guiding-centre thermal ceiling for this family at fixed scales. Write \(B_\delta=c\nabla\phi+\nabla u_\delta\), choosing the additive constant so \(u_0=0\). For normal boundary displacement \(h\) the first shape potential \(u_1\) solves
\[
 \Delta u_1=0,\qquad \partial_nu_1=\operatorname{div}_{\partial D_0}(hB_0)
 =\frac c{R^2}\partial_\phi h .
\]
The base wall is a surface of revolution, so the toroidal average of \(u_1\) solves homogeneous Neumann data and is constant throughout the filled domain. Solve on every toroidal circle
\[
\partial_\phi w=-\frac{R^2}{c}\,\partial_Zu_1
\]
with zero mean. The right side has zero mean, giving a smooth periodic \(w\) up to the boundary. Extend \(w\) smoothly a little past the original wall and use \(W_\delta=Z+\delta w\) in physical coordinates. On \(D_\delta\) pulled back to \(D_0\), the first coefficient of \(b_\delta\cdot\nabla Z\) is \((R/c)\partial_Zu_1\), while \(b_0\cdot\nabla w=R^{-1}\partial_\phi w\). The displacement of the reference evaluation point contributes zero to the vertical component of \(B_0\), which vanishes identically. This proves \(e=O(\delta^2)\) and \(d=1/c+O(\delta)>0\) for the corrected height.

The quadratic remainder uses twice differentiable dependence of the pulled-back Neumann solution in a \(C^1\) norm. For a smooth normal-graph family this follows by pulling the scalar variational Neumann problem back to \(D_0\), fixing its constant and differentiating its uniformly elliptic inverse twice. More explicitly, the fixed-domain operator maps mean-normalized \(C^{k+2,\alpha}\) functions to compatible interior \(C^{k,\alpha}\) and boundary \(C^{k+1,\alpha}\) data. With the compatibility functional transported to a fixed data space, this is a bounded isomorphism at zero and its inverse depends twice smoothly on the coefficients. A fixed smooth or analytic one-parameter shape supplies the requisite norms. First differentiability alone yields \(e=o(\delta)\). Roussel gives the first shape potential and the boundary return-map variation; the corrected physical height above uses its toroidal mean throughout the fill. [Roussel, shape derivative and Neumann boundary data](https://arxiv.org/html/2406.08178v1)

**Comparison with the large-radius helical construction.** The shaped helical field uses \(R_0=N\ell,\ N=\lceil K_d\epsilon^{-2}\rceil\) at fixed cell length \(2\pi\ell\) and fixed field scale. For a toroidal reference at this radius the radial strength gradient is only \(O(B_*\epsilon^2/(K_d\ell))\). At each genuine three-dimensional mirror pocket of the constructed field, \(\nabla S=0\) exactly. Consequently the infimum defining \(d\) cannot be positive on this device for **any** smooth height \(W\). Small relative field amplitude by itself could not guarantee a bulk thermal bound even if \(d\) stayed positive, because of the factor \(R_0/\rho_T\). Its two magnetic tori lie on separated positive-radius annuli and its trapped births occupy local interior pockets. The lower bound \(c_d\epsilon^{1+4/(d-1)}\) for those births is consistent with this criterion. A height test run on an annulus alone bounds the time until the orbit exits that annulus, which may occur towards the interior rather than towards an absorbing wall. [Single filled helical witness and radius scaling](combined-helical.md)

## A full Lorentz obstruction on the same fills

This second estimate requires only uniform closeness of the **magnetic field**, with no spatial derivative bound. Put the origin of \(Z\) at the middle of the vertical range and assume \(|Z|\le a,\ R\le R_{\max},\ R>0\). Write \(L=R_{\max}+a,\ B_{\max}=\sup_D|c\,e_\phi/R|,\ \Delta_B=\|B-c\,e_\phi/R\|_\infty\). The exact nonrelativistic Lorentz equations \(m\dot{\mathbf v}=q\mathbf v\times B,\ \dot X=\mathbf v\) conserve \(s=|\mathbf v|\). For \(s>0\) define
\[
 \gamma=\min\left(\tfrac12,\frac{m^2s^2}{2Q^2a^2B_{\max}^2}\right),\qquad
 \mathcal V=qcZ+m(X_h\cdot v_h+\gamma Z v_Z),
\]
where the subscript \(h\) is horizontal projection. For the toroidal reference, \(X_h\cdot(\mathbf v\times B_0)=-cv_Z\). Differentiating \(\mathcal V\) cancels this term identically and gives
\[
\dot{\mathcal V}\ge
 m(|v_h|^2+\gamma v_Z^2)-\gamma QaB_{\max}|v_h|-QLs\Delta_B
 \ \ge\ \gamma m s^2-\frac{\gamma^2Q^2a^2B_{\max}^2}{2m}-QLs\Delta_B .
\]
The second inequality uses Young's inequality and \(\gamma\le1/2\). For
\[
s\ \ge\ s_*=\max\left(\frac{8QL\Delta_B}{m},
   \left(\frac{8Q^3La^2B_{\max}^2\Delta_B}{m^3}\right)^{1/3}\right)
\]
the last two errors are each at most \(\gamma m s^2/4\). Since \(|\mathcal V|\le Qca+mLs\), **every gyrophase** hits the wall by time \(4(Qca+mLs)/(\gamma m s^2)\). This gives finite-time exit for all nonzero speeds in the unperturbed toroidal field. At fixed scales the all-time thermal survival fraction in the Lorentz model is bounded by the Maxwellian mass below \(s_*\), which is \(O(\Delta_B)\) as \(\Delta_B\to0\). Small-speed and shape limits need not commute. This proof gives no \(O(|\delta|^6)\) Lorentz rate.

## Tests directly on the magnetic wall

**Where an omnigenous maximum ridge could lie.** For every smooth filled vacuum field, \(\Delta S^2=2\sum_{i,j}(\partial_iB_j)^2\). Constant strength would force a constant vector field, and a nonzero constant vector cannot be tangent everywhere to a bounded invariant solid torus. The strong maximum principle and Hopf boundary lemma therefore place every global strength maximum on the wall with \(\partial_n S>0\) for the outward normal. Curl freedom gives \(\langle\nabla_b b,n\rangle=\partial_n\log S>0\) there. A regular omnigenous maximum contour that crosses all field lines must therefore lie entirely in the part of the wall with **positive outward signed normal curvature in the actual field direction**. In particular it cannot cross a strictly convex outward patch. This is an independently checkable geometric condition for a proposed full-device outermost omnigenous surface, subject to existence of that maximum contour. On a torus of revolution the inner equator has the required sign; the test alone does not establish omnigeneity or retention.

**Prompt losses at the edge.** On a smooth nonvanishing magnetic wall let \(\alpha=B^\flat|_W\). The normal magnetic drift for any \(H>0\) has the sign of \((\alpha\wedge d_WS)/q\), with the wall oriented by its outward normal. Since \(d\alpha=0\), the integral of this two-form over the closed wall vanishes. If it is nonzero somewhere, both signs occur, so each charge has an open outward patch. By continuity, births in an interior one-sided neighbourhood with velocities and moments in suitable bounded open positive-energy intervals exit in finite time and have positive mass under a Maxwellian that samples that patch. Conversely if \(\alpha\wedge d_WS=0\) everywhere, the *full guiding-centre velocity* is tangent there for every \(v,\mu\). Uniqueness prevents an interior orbit from crossing that wall. On a solid torus the marked nonzero longitudinal period defines a primitive circle potential modulo that period, with connected fibres on the nonvanishing wall; they are connected by the submersion theorem and primitivity on first homology. In this case the exact pointwise wall-tangency condition is \(S=F(\Phi\bmod 2\pi c)\). This concerns all pitches and edge births. Bounce-averaged omnigeneity concerns the action well by well and permits instantaneous radial drift.

**A local action obstruction.** On an analytic magnetic flux torus, an isolated strict minimum of the surface strength prevents exact trapped-particle omnigeneity for every regular well. Around the minimum take a rectangular field-line flowbox \((a,s)\), \(s\) arclength. Take a regular height \(h\) strictly above the minimum and below every boundary value of the box. Its sublevel in this box is compactly contained in the interior. Extend the sum of the reduced actions on all its well intervals by zero for labels that miss the sublevel. Up to a common factor it is
\[
 J_\Sigma(a)=\int_{s_-}^{s_+}\sqrt{\max(h-S(a,s),0)}\,ds .
\]
This is continuous in \(a\), positive on some labels and zero near the transverse ends. The compact regular analytic level is a finite union of smooth closed analytic curves. Their projections to \(a\) have finitely many critical values: a projection constant on an entire component would put a closed curve in a straight flowbox coordinate segment. Off these values each of the finitely many simple-mirror well branches would have constant action if omnigeneity held. Their sum would be piecewise constant with only finitely many breakpoints and continuous, an impossibility. This test permits different wells to have different minimum values. If omnigeneity is asserted only on interior surfaces approaching a physical edge, transferring the conclusion requires a smooth persisting family of regular wells or genuinely isolated minima on those surfaces. [Parra et al., Eqs. 3–8 and the distinct-well qualification](https://sites.fusion.ciemat.es/dcarralero/files/Publications/Parra_NF_2015.pdf) · [Cary and Shasharina](https://doi.org/10.1063/1.872473)

For the marked Hopf traces of the previous exploration, the obstruction holds for *every* projection pole off the torus and \(0<|\delta|<\pi/2\). Write \(X=e^{i\alpha}U(\lambda)\); the wall strength is \(C(1-p\cdot X)\). The fibre maximum of \(p\cdot X\) is \(|\langle p,U(\lambda)\rangle|\). Its square is \((1+n_p\cdot n(\lambda))/2\), with sphere directions from the Hopf map. The base curve \(n=(\sin\chi\cos\lambda,\sin\chi\sin\lambda,\cos\chi)\), \(\chi=\pi/2+\delta\cos2\lambda\), lies in no plane. Indeed \(\lambda\mapsto\lambda+\pi\) forces both horizontal components of any putative plane normal to vanish, while \(\cos\chi\) is nonconstant. The squared fibre maximum is therefore a nonconstant analytic periodic function with finitely many optimizing labels. Its maximum is positive, so each of these labels has exactly one maximizing phase. There are only finitely many strength minima, all isolated. This rejects an exactly omnigenous Hopf **trace**. For the canonical pole the stronger known Green moment already prevents that trace from being the filled field. The global height and Lorentz estimates above apply directly to the actual nearby fill regardless of the proposed trace. [Hopf geometry](../2026-12-09-chern-hodge-complex/hopf-particles.md) · [Neumann compatibility calculation](../2026-12-09-chern-hodge-complex/conformal-wall.md)
