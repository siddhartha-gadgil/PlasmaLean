# Independent review of the López deep-well obstruction

**Result.** Two sufficiently deep, distinct physical mirror heights already obstruct one smooth magnetic foliation on which this particular well's action is constant at both heights. This strengthens the threshold-based test. Real analyticity extends the rejection to any open energy interval reached by analytic continuation of this well before its first singularity. Individual energy-dependent action contours and approximate confinement remain viable. The result assumes the published field coordinates and uses exact rational arithmetic and an informal analytic argument. [Project computation](computations/lopez_well_rank.py) · [López, equations (13), (19), (23)–(26)](https://arxiv.org/html/2610.29921v1)

## Independent arithmetic

Use \(r=\sqrt\lambda\), \(u=r\cos\varphi,\ v=r\sin\varphi,\ \zeta=u+iv\). The submitted script differentiates \(X\) and squares its speed. I used a second expression supplied by equation (19), \(P=r^2|D|^2/(1+r^2)^2\). Substituting the real coordinates of \(X\) into the cubic derivative \(D=6i\zeta^2+2(x-iy+2)\zeta-2z\) gives

\[
\Re D=-12uv+2((x+2)u+yv)-2z,\qquad
\Im D=6(u^2-v^2)+2((x+2)v-yu).
\]

Apply the angular derivative \(L=-v\partial_u+u\partial_v\) to this rational \(P\), holding \(\beta\) fixed. Radial label derivatives use \((u\partial_u+v\partial_v)/r\). At the rational witness of §1a, this gives \(LP=0\),
\[
H=L^2P=-\frac{43877832473490308244083763968}{43526578711939381508403462481},
\quad
\det\frac{\partial(P_0,H)}{\partial(r,\beta)}
=\frac{118667527664850179144166514248008807900834175875819366183502481212135522304}{68971903478964756016881936262133907510842100717187078351932123493568634621}.
\]
The determinant is approximately \(1.72052\). In the second column of the Jacobian of the map \(\ell\mapsto(P_0,H)\), as in the first, the curvature is differentiated **along the moving extremum**. For either label \(i\),
\(\partial_i\varphi_*=-\partial_i(LP)/H\) and \(D_iH=\partial_i(L^2P)-(L^3P)\partial_i(LP)/H\). Changes from \(r\) to \(\lambda\) or \(\log r\) have nonsingular Jacobian at this point. The arclength density is \(\sqrt P\,d\varphi\), since \(B=X_\varphi/P\). All the derivatives in this check came from the cubic formula for \(P\).

## Two fixed heights and the threshold

Let \(\ell\) denote the two real line labels, and let \(b(\ell)=P_0^{-1/2}\) be the local magnetic minimum. A local analytic coordinate \(x\), depending on \(\ell\), puts \(|B|=b+x^2\) with the minimum at \(x=0\). Orient \(x\) so that the arclength density \(a(\ell,x)\,dx\) is positive. For \(\delta=h-b>0\) small, the one-way normalized action is
\[
J=\int_{-\sqrt\delta}^{\sqrt\delta}\sqrt{\delta-x^2}\,a(\ell,x)\,dx
=\delta\int_{-1}^{1}\sqrt{1-y^2}\,a(\ell,\sqrt\delta\,y)\,dy .
\]
Odd powers integrate to zero. Thus \(J=C\delta+K\delta^2+O(\delta^3)\) jointly analytically in labels and excess height, with \(C=\pi P_0^{5/4}/\sqrt{-H}>0\). This extension to \(\delta=0\) is an analytic device. The negative-\(\delta\) extension represents no physical well.

At \(\ell_0\), define \(U(s)=d_\ell J(\ell,h)|_{\ell=\ell_0,h=b(\ell_0)+s}\), where label differentiation holds **absolute height \(h=E/\mu\) fixed**. Then
\[
U(0)=-C\,db,\qquad U'(0)=dC-2K\,db .
\]
The map \((P_0,H)\mapsto(b,C)\) has nonsingular Jacobian. Hence \(U(0)\wedge U'(0)=-C\,db\wedge dC\ne0\). Moreover \(U(s)\wedge U(t)/(t-s)\) extends continuously through \((s,t)=(0,0)\), by writing the quotient as \(U(s)\wedge\int_0^1 U'(s+v(t-s))\,dv\). For **every** \(0<s<t\) sufficiently small this wedge is nonzero. For each fixed pair, shrink the label neighborhood so both heights lie above all the local bottoms and both first mirrors stay in their respective regular well. Any regular surface label has a nonzero tangent vector; it cannot be annihilated by these two actions. Choosing \(\delta\) independently on each line would change energy and lose this argument. The determinant supplies existence of an interval of heights, without a numerical size for that interval.

The same calculation gives a tolerance test. In a specified metric on the label plane, the two-row matrix of \(U(s),U(t)\) has smallest singular value at least \(|\det(U(s),U(t))|/\sqrt{|U(s)|^2+|U(t)|^2}\). For every unit common leaf tangent, at least one absolute directional derivative is at least that bound divided by \(\sqrt2\). Its near-bottom order is \(t-s\) at this witness. A numerical drift floor would also require bounds on this metric's relation to physical flux and time.

Suppose instead that leafwise constancy is imposed on an open interval of energies elsewhere. At this fixed label, continue the **same first-well cycle** through a connected interval of regular heights back toward its bottom, with simple endpoints, a smooth component identification, and no intervening separatrix or change of well. Joint analyticity in the labels and height holds locally, by factoring the simple endpoint zeros and moving both roots to fixed integration endpoints. For a nonzero tangent \(v\) of the asserted common leaf, \(h\mapsto d_\ell J_h(v)\) is real analytic on that interval. If it vanishes on an open subinterval, it vanishes at the deep pair as well, a contradiction. A single far-away energy, a different component, an interval across a separatrix, a varying foliation with \(h\), or a bounded finite-time orbit population falls outside this argument. The conclusion concerns any regular common foliation near the specified line; other regions of the device require their own test.

## The positive alternative from a Morse extremum

Suppose in a field with analytic label coordinates that a regular line-wise magnetic minimum continues on a disk of line labels, and that its floor \(b(\ell)\) has a nondegenerate **extremum in the two-dimensional disk** at \(\ell_*\). Let \(h_*=b(\ell_*)\). At the vanishing cycle,
\[
d_\ell J(\ell_*,h_*)=0,\qquad
\operatorname{Hess}_\ell J(\ell_*,h_*)=-C\,\operatorname{Hess}b(\ell_*).
\]
The implicit function theorem for \(d_\ell J=0\) supplies a unique nearby critical label \(\ell(h)=\ell_*+O(h-h_*)\). Since \(db(\ell_*)=0\), one has \(b(\ell(h))=h_*+O((h-h_*)^2)\), placing this cycle strictly inside the allowed chamber for \(h>h_*\) small. The definite Hessian persists. By the Morse lemma the neighboring regular action levels are simple closed curves at each such fixed height. One may choose a small closed height interval **strictly above** threshold and two nearby regular levels relative to the critical value, uniformly separated from each other and confined in that label disk. A Morse saddle gives crossing branches instead. For an averaged Hamiltonian flow tangent to these action levels this yields bounded label motion. Extending this to a true particle requires control of its action error, the full bounce's radial excursion, time, and birth mass. For physical interpretation one also needs to know which spatial curve the labeled disk surrounds. [Reduced first-well Hamiltonian, Burby–MacKay–Naik, §2](https://arxiv.org/abs/2211.13367)

**A further obstruction for this specific cubic.** In López's parametrization \(X=X_0+\beta n\), with \(n=(2r\cos\varphi,2r\sin\varphi,r^2-1)/(1+r^2)\). Thus
\[
P_{\beta\beta}=2|n_\varphi|^2=8r^2/(1+r^2)^2>0,\qquad
(P_0)_{\beta\beta}=P_{\beta\beta}-P_{\varphi\beta}^2/H>0 .
\]
At a critical label of \(b\) this forces \(b_{\beta\beta}<0\). Therefore a local **minimum** of this well floor in label space is impossible. A local **maximum** in the label plane remains a candidate for the positive contour theorem. Finding one requires solving \(P_\varphi=P_\beta=P_r=0\), then testing the Schur-complement Hessian of the continued branch and its location in the published ellipse. A general spatial minimum of \(|B|\) anywhere inside this chart is also impossible, since it would require \(P\) to have a maximum under variations of \(\beta\) at fixed \((r,\varphi)\).

Other auxiliary vacuum fields can realize that missing sign. For example the harmonic scalar potential
\[
\Phi=B_0 z+\tfrac G2(x^2-y^2)+\tfrac C6\big[z^3-\tfrac32z(x^2+y^2)\big]
\]
has \(|\nabla\Phi|=B_0+(C/2)z^2+(G^2/(2B_0)-C/4)(x^2+y^2)+O(|(x,y,z)|^3)\) when \(B_0>0\). If \(C>0\) and \(2G^2>B_0C\), the origin is a strict nonzero magnetic minimum. On a sufficiently small surrounding sphere \(\min|B|>B_0\). In the static energy-conserving guiding-centre model, births inside with \(B_0<E/\mu<\min_{\rm sphere}|B|\), \(\mu>0\), cannot cross that sphere, since at every point \(E/\mu\ge|B|\). For a regular guiding-centre vector field on the compact well and bounded parallel speed, ODE continuation gives all positive times. This is an explicit three-dimensional local trap with open sets of eligible births. Its topology and fields would need additional construction to meet the toroidal clauses of the stellarator contract.
