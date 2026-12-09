# Which part of a non-Abelian monopole can carry a toroidal period?

An alternative to integrating the projective-bundle curvature is to take an eigenline of a non-Abelian Higgs field. The distinction between two natural projections matters on a solid torus. Work on a bounded smooth Euclidean domain without Higgs zeros, using the adjoint \(SU(2)\) vector convention with invariant dot product, cross product as bracket, and unit coupling. Take a smooth Bogomolny pair \(F_A=*D_A\Phi\), write \(f=|\Phi|>0,\ n=\Phi/f\), and use the ordinary positive-sign scalar Laplacian \(\Delta=\sum_j\partial_j^2\). Constants rescale with the chosen root/coupling normalization. [Hitchin, *Monopoles and geodesics*](https://ora.ox.ac.uk/objects/uuid%3A9d810b44-31e1-4386-a39a-e2d099c76d4a) · [’t Hooft's electromagnetic projection](https://webspace.science.uu.nl/~hooft101/gthpub/magnetic_monopoles.pdf)

The component parallel to the Higgs direction has dual
\[
 *\langle n,F_A\rangle=df .
\]
Its period on every closed curve is zero. The Bianchi identity and the field equation give \(\sum_i D_iD_i\Phi=0\), hence \(\Delta f=f|D_A n|^2\). Thus interpreting this parallel component as a vacuum magnetic field forces \(D_A n=0\). A tangent vacuum gradient on a bounded connected domain is zero, by integration by parts. Nonzero topology or noncommuting connection coefficients upstairs do not change this period argument.

The Abelian **eigenline curvature** includes an additional term. Let
\[
  \kappa_{ij}=n\cdot(D_i n\times D_j n),\qquad
  \Omega_{ij}=n\cdot F_{ij}-\kappa_{ij},\qquad
  \alpha=*\Omega=df-*\kappa .
\]
In a local gauge with \(n=e_3\), the quadratic connection terms cancel and \(\Omega=d A^3\) in this adjoint normalization. Thus \(\Omega\) is globally closed; the eigenline's normalized first Chern form differs by the fixed representation factor. The Euclidean vacuum and magnetic-wall tests for this projected field are \(d(*\kappa)=0\) and \((df-*\kappa)(\nu)=0\). They are additional to the Bogomolny equations.

**Period and energy costs.** The two nonzero singular values of \(D_A n:T_x\Omega\to n^\perp\) are \(s_1,s_2\), with zeros allowed. Therefore \(|*\kappa|=s_1s_2\le |D_A n|^2/2\). A longitudinal period \(\Gamma\ne0\) in the projected vacuum field requires, on *every* rectifiable smooth longitude representative \(\gamma\),
\[
   2|\Gamma|\ \le\ \int_\gamma |D_A n|^2\,d\ell .
\]
In particular, some point of each such loop has rank two. A reducible connection preserving the Higgs line direction, or any rank-one change of Higgs direction, cannot furnish the required period by this projection. This test concerns the covariant derivative in the actual connection.

There is also a boundary requirement visible before a search over connections. Let \(B=\alpha^\sharp\) be a smooth tangent field and \(f_{\min}>0\) on the closed device. Closedness of \(\Omega\) makes \(B\) solenoidal. Integration gives \(\int B\cdot\nabla f=0\), whence
\[
 \|B\|_2^2=-\int \langle B,(*\kappa)^\sharp\rangle
 \le\frac{\|B\|_\infty}{2f_{\min}}\int_{\partial\Omega}\partial_\nu f\,dA .
\]
Thus a nonzero tangent output requires a positive *outward integrated Higgs-norm derivative*, with an explicit lower bound once field norm and Higgs gap are fixed. With zero such boundary integral the proposed nonzero output is impossible. The calculation permits Higgs zeros or boundary forcing to change the hypotheses; zeros need a separate treatment of singular classes.

**A control and a remaining inverse problem.** With a unit fixed algebra element \(T\), the fields \(\Phi=T(z+c)\), \(A=(T/2)(x\,dy-y\,dx)\) satisfy the equation on \(z+c>0\). Here \(D_A n=0\), \(F_A=T\,dx\wedge dy\), and the projected constant field has zero circulation and fails magnetic tangency on a bounded solid torus. At the opposite extreme, a central affine Higgs shift in \(U(k)\) can carry a longitudinal period: \(*\operatorname{tr} F_A=d\operatorname{tr}\Phi\) is globally closed even when the lifted trace changes by a constant on a period. Traceless commutators cannot tune this central output. The genuine remaining \(SU(2)\) design problem is to realize a prescribed nonexact harmonic \(\alpha\) with \(df-*\kappa=\alpha\), positive Higgs gap, compatible boundary norm flux, and the Bogomolny equations. The product/fibre [exact construction](chern-weil.md) solves a different projection and makes no claim to solve this inverse problem.
