# One projective plane suffices to represent every solid-torus flux

Let \(\Omega\subset\mathbb R^3\) be any compact smooth solid torus, including a knotted one, and \(\beta\) any smooth closed real two-form on it. With \(\int_{\mathbb{CP}^1}\omega_{\rm FS}=1\), there is a smooth map \(F:\Omega\to\mathbb{CP}^2\) such that
\[
                         F^*\omega_{\rm FS}=\beta.
\]
No period restriction is needed for this equality of ordinary real forms. If \(\beta\) pulls back to zero on the boundary and its oriented meridian-disk flux is integral, the induced line connection also realizes its **relative** class with parallel boundary framing. This is a low-dimensional explicit construction in the spirit of universal connections. [Narasimhan–Ramanan, Theorem 1](https://repository.ias.ac.in/44931/1/20-PUB.pdf)

**Construction.** Since \(H^2(\Omega;\mathbb R)=0\), take a real one-form \(A\) with \(dA=2\pi\beta\). Extend its Cartesian coefficients smoothly to \(\mathbb R^3\) using a collar and cutoff. Subtract the differential of \(u(x,y,z)=\int_0^z A_z(x,y,t)\,dt\). The new connection potential is \(a\,dx+b\,dy\) on \(\Omega\). The extension here is of the primitive; it need not preserve the vacuum equations outside the device.

Choose \(K\) large so \(p_1=1/4+a/K,\ p_2=1/4+b/K,\ p_0=1-p_1-p_2\) are strictly positive everywhere. Map into the unit sphere \(S^5\subset\mathbb C^3\) by
\[
       z=(\sqrt{p_0},\ \sqrt{p_1}\exp(iKx),\ \sqrt{p_2}\exp(iKy)).
\]
Project to \(F=[z]\). With the Hopf connection \(\eta=\operatorname{Im}\sum_j\bar z_j\,dz_j\) and \(d\eta/(2\pi)=\pi^*\omega_{\rm FS}\), its pullback is
\[
       z^*\eta=Kp_1\,dx+Kp_2\,dy
              =a\,dx+b\,dy+d(K(x+y)/4).
\]
This proves the form identity, and an overall sign of the Chern form can be implemented with the dual line convention. All phases are ordinary functions of the physical Cartesian coordinates. The map lies in a single affine chart. Its ability to encode nonzero relative flux resides in the boundary framing.

For the framed assertion, a flat connection on the boundary has trivial holonomy iff its two generator periods are multiples of \(2\pi\). The meridian period is \(2\pi\int_D\beta\) by Stokes. Before the axial-gauge step, add a smooth closed one-form proportional to a longitudinal generator to set the other period to zero. The exact gauge terms above leave these periods unchanged. A parallel boundary frame then exists; the relative Chern number on the meridian disk is the given flux. An arbitrary real field can instead be given a physical flux scale and an integral normalized representative.

**A lower-dimensional obstruction.** If \(F\) takes values in \(\mathbb{CP}^1\), a nonzero pullback of its area form requires rank two and \(\ker F^*\omega=\ker dF\). Hence \(F\) is constant on each magnetic line, and by continuity on an invariant torus with a dense line. Its derivative then vanishes in both torus directions there, contradicting rank two. Thus a single projective line cannot represent this class of examples, whereas a single projective plane can. This argument requires a nonzero field on the invariant torus. [Prior obstruction](../2026-12-09-conceptual-stellarator-design/auxiliary-candidates.md)

**Inverse design inside the chart.** In the above gauge the physical field for \(2\pi\beta\) has components \(B=(-b_z,a_z,b_x-a_y)\). Its magnetic energy is
\[
  \int_\Omega\left(b_z^2+a_z^2+(b_x-a_y)^2\right)\,dV.
\]
The representation retains the full linear convex minimization in flux space, modulo gauge freedoms of the potentials. Enforce boundary tangency and the meridional flux, and minimize over global smooth potentials (or the corresponding closed energy class), allowing \(K\) large enough for the minimizer. At fixed geometry the minimizer is the ordinary relative Hodge field. Arbitrary \(p_j\) give closed curvature but can have nonzero Euclidean curl. For instance, \(a=z^2,b=0\) gives \(B=(0,2z,0)\) with curl \((-2,0,0)\). This chart removes a representation obstruction. Achieving magnetic wells or transform still requires shaping the physical domain, retaining particle constraints, or solving a further restricted inverse problem.
