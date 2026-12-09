# A nonzero normal twist on the Euclidean Hopf collar

**Result.** The analytic Euclidean vacuum field determined by the Hopf wall and its intrinsic harmonic one-form has nonzero **averaged normal shear** on that very wall. Select a small, nonzero Diophantine wall rotation. There are then distinct invariant magnetic tori accumulating it from either side in the same vacuum collar. The torsion can be computed from surface geometry before solving for the field in the collar. The calculation also survives the special conformal deformation used to test extension through the solid torus.

## The Cauchy data fix the return map's first normal derivative

Write \(x,y\) for orthonormal coordinates on the *flat covering plane* of the intrinsic conformal torus. Align \(x\) with the lifted meridian of length \(L\). Write the other lattice vector as \((a,Y)\), with \(Y>0\). The Euclidean metric induced on the physical wall is \(e^{2\lambda}(dx^2+dy^2)\); bars on the vectors \(\bar e_x,\bar e_y\) denote Euclidean wall-unit tangents corresponding to these coordinates. Normalize the vacuum period to one, so the wall potential differential is \(d\Phi=dy/Y\). A different common multiplier gives the same field lines. Use the actual Euclidean signed normal distance \(t\). The analytic local vacuum problem is
\[
   \Delta_{\mathbb R^3}\Phi=0,\qquad \Phi|_{t=0}=y/Y,\qquad
   \partial_t\Phi|_{t=0}=0 .
\]
Analytic Cauchy existence and uniqueness apply in local surface charts and identify the local solutions up to their constant period increments. Compactness gives a two-sided collar for the resulting field. The tangential scalar \(y/Y\) is harmonic for the induced surface metric because the surface is two-dimensional. The normal decomposition of the Laplacian at \(t=0\) consequently gives \(\partial_t^2\Phi=0\). No global interior continuation is used.

Use the convention \(II(U,V)=\langle\nabla_U V,n\rangle\), giving \(\partial_t g_{ab}=-2II_{ab}\) in normal coordinates. Inverting that metric to first order, with the displayed Cauchy data, gives
\[
 \frac{dx}{dy}=2t\,k_{xy}(x,y)+O(t^2),\qquad
 \frac{dt}{dy}=O(t^2),\qquad
 k_{xy}=II(\bar e_x,\bar e_y).
\]
The common scalar velocity \(B^y=e^{-2\lambda}/Y\) on the wall cancels in these ratios. The section \(y=0\bmod Y\) is transverse throughout a sufficiently small collar for a full return. Its angular coordinate is \(u=x/L\bmod1\). At \(t=0\) the \(y=Y\) deck identification gives the rotation \(\rho=-a/L\) in the specified lift. At first order the return is
\[
  u'=u+\rho+a_1(u)t+O(t^2),\qquad t'=t+O(t^2),\qquad
  a_1(u)=\frac{2}{L}\int_0^Y k_{xy}(Lu,y)\,dy .
\]
The true section area preserved by a divergence-free field is the magnetic flux form. Choose its positive sign. Its density in \((u,t)\) at the wall is the *constant* \(L/Y\), since the wall area factor \(e^{2\lambda}\) cancels \(B^y\). Divide the form by this constant and integrate its density normally from \(0\) to \(t\). This gives a canonical action \(I=t+O(t^2)\) with area \(du\,dI\). The shear coefficient in this normalization is still \(a_1\). Averaging over \(u\) yields the flat-area formula
\[
   \mathcal T=\int_0^1 a_1(u)\,du
        =\frac{2Y}{L}\langle k_{xy}\rangle_{\rm flat}.
\]
The rectangle \([0,L]\times[0,Y]\) integrates any lattice-periodic quantity over one period even for a slanted longitude. Reversing the normal changes the sign convention for \(I\) and the shear. Multiplying the section flux area by another constant would rescale the reported torsion.

## The Hopf average

Use the unit \(S^3\subset\mathbb C^2\), with the upper side of the base curve represented by
\[
 z_1=e^{i\alpha}\cos(\chi/2),\qquad
 z_2=e^{i(\alpha+\varphi)}\sin(\chi/2),\qquad
 \chi(\varphi)=\frac{\pi}{2}+\delta\cos(2\varphi).
\]
Define \(h=\sin^2(\chi/2)\), \(k=\sqrt{\chi'^2+\sin^2\chi}/2\). In \(\zeta=\alpha+\int h\,d\varphi-i\int k\,d\varphi\) the induced spherical metric is flat. Write \(A=\int_0^{2\pi}h\,d\varphi=\pi\) and \(H=\int_0^{2\pi}k\,d\varphi=\pi+3\pi\delta^2/4+O(\delta^4)\). The lifted meridian and zero-linking longitude are \(m=A-iH\) and \(2\pi-m\). Thus \(L=|m|=\sqrt{A^2+H^2}\), \(\tau=2\pi/m-1\), \(a=L\operatorname{Re}\tau\), \(Y=L\operatorname{Im}\tau=2\pi H/L\), and
\[
   \rho=-\operatorname{Re}\tau
      =1-\frac{2\pi A}{L^2}
      =\frac{H^2-A^2}{H^2+A^2}.
\]
The final equality uses \(A=\pi\). The wall rotation is positive for every sufficiently small nonzero \(\delta\). Its leading term is \(3\delta^2/4\). As the rotation varies through an interval of positive values, one may choose a quadratic irrational or another Diophantine value there. [Pinkall's Hopf lifts and flat lattice](https://www.maths.ed.ac.uk/~v1ranick/papers/pinkall.pdf)

Let \(T=iz\) be the unit vertical Hopf tangent and \(U\) the unit horizontal lift in increasing base arclength. The flat unit vectors used above are
\[
  e_x=(AT+HU)/L,\qquad e_y=(HT-AU)/L .
\]
Indeed the horizontal direction in the stated \(\zeta\)-plane points along its negative imaginary axis. In the frame \((T,U)\) the spherical mixed form satisfies \(II_3(T,T)=0\), \(II_3(T,U)=\sigma=\pm1\) with one consistent choice of normal \(n_3\), and \(II_3(U,U)\) is the signed geodesic curvature of the base curve on the sphere of radius \(1/2\) for its induced choice of normal. The first two identities follow because Hopf fibres are great circles and \(\nabla_U T=iU\), a unit horizontal normal. The last identity follows by horizontally lifting the base covariant derivative; only the horizontal normal component enters. All three entries are constant along each fibre. In particular
\[
  II_3(e_x,e_y)
    =\frac{\sigma(H^2-A^2)-AH\,II_3(U,U)}{L^2}.
\]
The curve encloses exactly one hemisphere in area, since \(\int_0^{2\pi}(1-\cos\chi)\,d\varphi=2\pi\) on the unit base sphere. Gauss–Bonnet gives \(\int II_3(U,U)\,ds_{\rm base}=0\), in either normal convention and also on the radius-\(1/2\) base. The induced flat area is the product of the fibre-angle differential and base arclength.

Stereographic projection from \((0,1)\) gives the Euclidean wall scale \(e^\lambda=1/(1-\operatorname{Re}z_2)\) in these unscaled plane coordinates. Under an ambient conformal change the off-diagonal normal curvature in *unit* orthogonal directions changes by \(e^{-\lambda}\); the term involving the normal derivative of the conformal factor multiplies the inner product of the two directions and vanishes. Therefore \(k_{xy}=e^{-\lambda}II_3(e_x,e_y)\). The fibre average of \(e^{-\lambda}=1-\operatorname{Re}z_2\) is one at every base point. It follows that
\[
       \boxed{\displaystyle \mathcal T
          =\sigma\,\frac{2Y}{L}\,\frac{H^2-A^2}{H^2+A^2}
          =\sigma\,\frac{4\pi H}{H^2+A^2}\,\rho .}
\]
The untwisted round example \(\delta=0\) gives zero and separately verifies this cancellation. The nonzero value for \(\delta\ne0\) comes from the mixed curvature of the Hopf fibres. The remaining normal curvature term has zero integrated contribution here.

The same evaluation works after postcomposing the stereographic map by
\(F_\eta(X)=(X-\eta |X|^2 e_1)/(1-2\eta X_1+\eta^2|X|^2)\), when its pole misses the wall and the chosen collar. With \(X_1=\operatorname{Re}z_1/(1-\operatorname{Re}z_2)\) and \(|X|^2=(1+\operatorname{Re}z_2)/(1-\operatorname{Re}z_2)\), the total inverse scale is
\[
  (1+\eta^2)-(1-\eta^2)\operatorname{Re}z_2
                         -2\eta\operatorname{Re}z_1 .
\]
Its mean on *every* fibre is \(1+\eta^2\). The modulus and \(\rho\) stay fixed, while \(\mathcal T\) in physical signed normal distance is multiplied by \(1+\eta^2\). A separate rescaling of physical length would rescale the torsion inversely.

## Invariant tori in the same physical collar

The area-preserving return has the expansion \(F(u,I)=(u+\rho+a_1(u)I+O(I^2),\,I+O(I^2))\). On the central curve it acts as the rigid rotation itself. Its local intersection property follows from flux preservation and the invariant circle. Equivalently, \(F^*(I\,du)-I\,du\) is a closed one-form on the annular section neighborhood with zero period on \(I=0\), hence it is exact. Distinct disjoint homologous image circles would enclose a strip with positive flux area. This rules out such a pair inside the local domain where the return and its isotopy are defined.

For Diophantine \(\rho\), the analytic cohomological equation \(g(u+\rho)-g(u)=\mathcal T-a_1(u)\) has a solution on a smaller strip. The canonical change whose tangential component is \(u+g(u)I+O(I^2)\), generated by \(g(u)I^2/2\), makes the first shear constant. This checks the nondegeneracy for the invariant-curve twist theorem. More explicitly, the local stroboscopic map has an analytic finite-order normal form about its Diophantine circle. Its first angular variation in canonical action is \(\mathcal T I\). The recentered rotation curve in the translated-curve theorem has derivative \(\mathcal T\) at zero: differentiating invariance shows that a normalized invariant graph with mean height \(I\) has first-order normal variation one, and averaging the tangential equation gives this derivative. Thus nearby Diophantine frequencies occur on either sign of the normal, varying away from \(\rho\). In the smooth category the one-sided local conclusion, including positive area of invariant circles in arbitrarily narrow neighborhoods, also follows from Fayad–Krikorian's Theorem 3 and Remark 3. Their theorem applies to a germ around an invariant circle and uses the intersection property. [Moser's invariant curve theorem](https://www.mathnet.ru/eng/mat236) · [Fayad and Krikorian, Theorem 3 and Remark 3](https://www.numdam.org/item/10.24033/asens.2093.pdf)

Flowing each such section circle around one circuit gives a smooth embedded invariant torus. Its physical location approaches the Hopf wall as the selected height tends to zero, and one can choose a nested pair on either side with rotation of magnitude at least \(\rho/2\) for the positive lift used here. In the sufficiently small perturbations of the stereographic ring torus, the geometric azimuth is transverse to the field by continuity from the round guide. The longitude defining the lift has zero poloidal winding in that framing. A change of section from the potential phase to this geometric azimuth preserves the homological slope, since the two angular clocks have the same degree along the longitude and zero degree along the meridian. Every meridian in the collar has zero circulation by the wall periods and closedness of the harmonic one-form. These statements concern the source-free collar. Extension through the enclosed solid torus poses a separate Cauchy continuation problem. The separation of any two selected tori and the measure of a confined particle population require additional estimates.
