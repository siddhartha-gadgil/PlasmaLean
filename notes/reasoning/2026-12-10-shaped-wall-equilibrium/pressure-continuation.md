# A pressure layer at a Diophantine torus of the prescribed wall

Fix one of the bounded smooth Euclidean solid tori of N-220 and its nonvanishing tangent harmonic field \(B_0\). Hold the domain fixed throughout. One embedded interior magnetic torus with a sufficiently smooth Diophantine straight-line parametrization suffices for a **smooth approximate finite-pressure construction**. The profile is constant on both sides of a thin transition. In fixed nondimensional device units its pressure difference is \(\beta h\) and its entire-volume ideal force error in supremum norm is at most \(C\beta h^2+C_h\beta^2\). The field is exactly solenoidal and tangent to the same wall. Its total toroidal plasma current can be exactly zero. The construction requires shrinking the pressure difference for arbitrarily small relative error. It supplies no exact equilibrium at a predetermined pressure difference. [N-220 shaped-wall result](../2026-12-09-shaped-wall/05_final_manuscript.md)

## 1. What a single pressure-surface jet requires

The SI equilibrium equations are \(\nabla\cdot B=0,\ J=\mu_0^{-1}\nabla\times B,\ J\times B=\nabla p\). Linearize a differentiable fixed-wall family about \(B_0,p_0=\mathrm{const}\), writing its field, pressure and current derivatives as \(b,p_1,J_1\). Set \(Z=B_0/|B_0|^2\). Then

\[
 B_0\cdot\nabla p_1=0,\qquad J_1=Z\times\nabla p_1+\sigma B_0,\qquad
 B_0\cdot\nabla\sigma=-\nabla p_1\cdot\operatorname{curl} Z .
\tag{1}
\]

The cross product in (1) fixes the sign because \((Z\times\nabla p_1)\times B_0=\nabla p_1-Z(B_0\cdot\nabla p_1)\). The last equation follows by taking the divergence of \(J_1\). It is Newcomb's magnetic differential equation. An earlier project note gives its closed-line solvability test. The following surface formula also bounds the current response away from exact resonance. [Newcomb (1959)](https://doi.org/10.1063/1.1724405) · [Earlier project obstruction](../2026-12-09-conceptual-stellarator-design/mhd-obstructions.md)

Let \(K(\theta,\zeta)\) parametrize the selected torus \(T\) by angles of period \(2\pi\), with \(B_0=c(\iota K_\theta+K_\zeta)\), \(c>0\). Set \(D=\iota\partial_\theta+\partial_\zeta\), \(A=|K_\theta\times K_\zeta|\), \(n=(K_\theta\times K_\zeta)/A\), and \(z_j=Z\cdot K_j\). These coordinates follow from a smooth conjugacy of the section return map to a rigid rotation by suspension with positive passage speed. They allow the magnetic travel time to vary along the torus. In signed-distance coordinates \(r\) for this normal, suppose \(p_1=p_e+r\gamma(\theta,\zeta)+O(r^2)\). From divergence freedom of \(B_0\) and tangency to \(T\), \(\partial_r (B_0\cdot n)|_T=-\operatorname{div}_T B_0\). The coefficient of \(r\) in \(B_0\cdot\nabla p_1\) is therefore

\[
 B_0\cdot\nabla_T\gamma-\gamma\,\operatorname{div}_T B_0
   =A c^2 D(\gamma/(A c)).
\]

On an irrational torus, density of the trajectories forces \(\gamma=C A c\) for a constant \(C\). This also constructs a nonzero slope of either sign satisfying the first-integral equation through first normal order. No neighboring magnetic foliation was used. In particular the pressure slope is generally nonuniform when measured per unit normal distance.

On \(T\) one has \(A n\cdot\operatorname{curl} Z=\partial_\theta z_\zeta-\partial_\zeta z_\theta\) and \(z_\zeta+\iota z_\theta=1/c\). Consequently (1) becomes exactly

\[
 D(\sigma-Cz_\theta)=-C\,\partial_\theta(1/c).
\tag{2}
\]

For Diophantine \(|m\iota+n'|\ge\kappa(|m|+|n'|)^{-\tau}\) at nonzero integer frequencies, (2) has a solution unique up to a constant. Divide each nonzero Fourier coefficient of the right-hand side by \(i(m\iota+n')\). The zero mode vanishes identically. For instance \(1/c\in H^{s+\tau+1}\) gives \(\|\sigma-C z_\theta-\mathrm{mean}\|_{H^s}\le C_\tau |C|\kappa^{-1}\|1/c\|_{H^{s+\tau+1}}\). Smooth data give a smooth solution, and finite regularity sufficient for the estimates below can be selected in the N-220 KAM argument. Confirm the actual straightening norms before assigning numerical constants.

For each mode with nonzero denominator,

\[
  |\widehat\sigma_{mn'}-C\widehat{z_\theta}_{mn'}|
   = \frac{|C m|\,|\widehat{(1/c)}_{mn'}|}{|m\iota+n'|}.
\tag{3}
\]

Since \(\sigma=J_1\cdot B_0/|B_0|^2\), subtracting \(|C\widehat{z_\theta}_{mn'}|\) on the right gives an observable lower bound for the supremum of its nonconstant part. For a rational torus with a *regular* pressure slope the general solution of the normal-jet equation is \(\gamma=C(\theta,\zeta)Ac\), \(DC=0\), with \(C\) nonzero. Dividing the surface equation by \(C\) gives \(D(\sigma/C-z_\theta)=-\partial_\theta(1/c)\). Integration along each closed line requires its magnetic travel time \(\int_0^{2\pi q} c(\theta_0+\iota\zeta,\zeta)^{-1}\,d\zeta\), for \(\iota=p/q\) reduced, to be independent of \(\theta_0\). This recovers the period condition, including its dependence on magnetic time. A genuine resonant coefficient is essential before this test excludes a proposed pressure slope. A rational transform alone does not do so. [Hamada (1962)](https://doi.org/10.1088/0029-5515/2/1-2/005)

## 2. Global approximate pressure continuation on the same solid torus

Assume \(T\) separates the core from the wall, has a smooth two-sided tubular neighborhood disjoint from the wall, and has the regularity used in (2). Both inner tori in the shaped construction have this topology. Choose the sign of \(C\) and an increasing or decreasing smooth transition \(F\) so the core plateau has higher pressure. Take \(F'\) supported in \((-1,1)\), and let the two plateau values of \(F\) differ by one. Signs below allow either orientation. Let \(0<h\ll1\) be a layer-width parameter, with the device, \(\gamma\), and \(F\) fixed.

1. **Pressure and trial current.** Put \(\rho=r\gamma\) in the collar, and extend the solution \(\sigma\) of (2) smoothly, for example constantly along the normal segments. Write \(J_* = Z\times\nabla\rho+\sigma B_0\). Uniformly along \(T\),
   \[
     B_0\cdot\nabla\rho=O(r^2),\quad
     J_*\cdot\nabla\rho=O(r^2),\quad
     \operatorname{div} J_*=O(r).
   \]
   The first identity follows from the normal-jet calculation, the second from the cross product, and the third from (2). These estimates persist under any fixed allowed number of tangential derivatives. Put \(p_1=h F(\rho/h)\), extended constantly over the rest of each side, and \(J_{\rm trial}=F'(\rho/h)J_*\), extended by zero. As \(\inf_T|\gamma|>0\), the transition occupies \(|r|\le C_0h\). The force defect is \(J_{\rm trial}\times B_0-\nabla p_1=-F'(\rho/h) Z(B_0\cdot\nabla\rho)=O(h^2)\). Its divergence source
   \[
     g=\operatorname{div}J_{\rm trial}
       =F'(\rho/h)\operatorname{div}J_*+h^{-1}F''(\rho/h)J_*\cdot\nabla\rho
   \]
   is \(O(h)\), with the same bound under fixed tangential derivatives. Indeed derivatives of \(\rho/h\) tangent to a signed-distance leaf are \(O(r/h)\) on the support.

2. **Make the current exactly solenoidal.** Let \(A(r,\theta,\zeta)\) denote the positive volume Jacobian of the normal collar. Define \(u=-A(r)^{-1}\int_0^r A(t)g(t)\,dt\), holding the angles fixed. Then \(\operatorname{div}(u n)=-g\), and \(u=O(h^2)\) uniformly with its tangential derivatives, because the source occupies only \(O(h)\) length. Choose a smooth cutoff \(\chi(r)\) equal to one on a fixed smaller collar and zero near both ends of the larger collar. The current \(J'=J_{\rm trial}+\chi u n\) is supported away from the physical wall. Its residual divergence is \(\chi' u\) on the fixed outer bands where \(\chi'\ne0\). There \(A u\) is constant in \(r\), so the residual is \(O(h^2)\) in fixed Hölder norm. It has zero volume integral by the divergence theorem. Solve \(\Delta v=\operatorname{div}J'\), \(\partial_n v=0\) on the physical wall, \(\int v=0\). The fixed-domain Neumann estimate gives \(\|\nabla v\|_\infty=O(h^2)\). Thus \(J_1=J'-\nabla v\) is exactly divergence-free, tangent to the wall, and still satisfies \(\|J_1\times B_0-\nabla p_1\|_\infty\le Ch^2\).

3. **Set the net current and reconstruct the magnetic field.** Let \(D_m\) be a meridional disk, with nonzero vacuum flux \(\Phi_0=\int_{D_m}B_0\cdot n_D\,dS\). This is nonzero for the N-220 transverse sections. Subtract \(B_0(\int_{D_m}J_1\cdot n_D\,dS)/\Phi_0\) from \(J_1\). The subtracted current is solenoidal, tangent and parallel to \(B_0\), so the linearized force is unchanged. Total toroidal current now vanishes through every homologous meridional cut. On a solid torus \(H^2_{\rm dR}=0\); the closed two-form \(\mu_0\iota_{J_1}dV\) has a primitive, hence some \(\widetilde b\) has \(\operatorname{curl}\widetilde b=\mu_0J_1\). Correct \(\widetilde b\) by a scalar gradient using the compatible Neumann problem to make \(b_1\) divergence-free and tangent to the physical wall. Add a multiple of \(B_0\) to give \(b_1\) zero toroidal magnetic flux. These operations preserve its curl. [Vector-potential existence and boundary flux conditions](https://doi.org/10.1016/j.apnum.2014.05.014)

The smooth fields \(B_\beta=B_0+\beta b_1,\ p_\beta=p_{\rm edge}+\beta p_1\), with the additive constant chosen to set the desired outer pressure, now obey Ampère's law, solenoidality, wall tangency, unchanged toroidal magnetic flux and zero net toroidal current exactly. For \(\beta>0\) the pressure difference is \(\beta h\). Their global residual is bounded by

\[
 \left\|\mu_0^{-1}(\nabla\times B_\beta)\times B_\beta-\nabla p_\beta\right\|_\infty
 \le C\beta h^2+\beta^2\|J_1\times b_1\|_\infty .
\tag{4}
\]

The first constant is independent of \(h\) for this fixed device. At each fixed \(h\), the second norm is finite; no uniform high-order norm of the thin layer is presumed. Measured against the pressure difference divided by a fixed minor length \(a\), the residual is at most \(aCh+a C_h\beta/h\). Choose \(h\) first and then \(\beta>0\). Both the relative residual and the absolute pressure jump can be made small. An arbitrarily large pressure offset adds no force and supplies no additional pressure difference. This argument gives a controlled *relative* residual on a prescribed wall from one Diophantine surface. Constantin, Drivas and Ginsberg construct small-force configurations via a different nearly symmetric metric and obtain nested surfaces. [Constantin, Drivas and Ginsberg (2021)](https://doi.org/10.1017/S0022377820001610)

**An explicit simultaneous scaling.** The constants in (4) can be sharpened for fixed device geometry. Before subtracting its parallel component the constructed \(J_1\) has \(L^1\) norm \(O(h)\), since it is bounded in an \(O(h)\)-volume layer with an \(O(h^2)\) correction elsewhere. Choose a toroidal angle \(\varphi\) defining meridional cuts. Since the current is solenoidal and tangent, its common cut flux equals \((2\pi)^{-1}\int_\Omega J_1\cdot\nabla\varphi\,dV=O(h)\). The parallel subtraction therefore costs \(O(h)\) in any fixed derivative norm. For \(p=4\), the final current satisfies \(\|J_1\|_\infty=O(1)\), \(\|J_1\|_{L^4}=O(h^{1/4})\). The normal-boundary div–curl estimate with zero cut flux gives \(\|b_1\|_{W^{1,4}}\le C\mu_0\|J_1\|_{L^4}\). Sobolev embedding gives \(C_h=O(h^{1/4})\) in (4). Thus taking \(\beta=h^{7/4}\) makes the force error relative to \(\Delta p/a\) at most \(C h\), with \(\Delta p=h^{11/4}\). [Amrouche and Seloula, vector-potential and cut-flux estimates](https://doi.org/10.1016/j.crma.2011.04.008)

For any fixed integer \(k\ge2\) within the regularity of the construction, \(\|J_1\|_{W^{k,4}}\le C_k h^{1/4-k}\). Each normal derivative costs at most \(h^{-1}\) in the layer, while the cutoff remainder and its Poisson correction have \(O(h^2)\) higher norms on the fixed domain. Higher-order div–curl regularity and Sobolev embedding then give \(\|b_1\|_{C^k}\le C_k h^{1/4-k}\). Choosing \(\beta=h^k\) simultaneously yields \(B_\beta\to B_0\) in \(C^k\), relative force error \(O(h)\), and strictly positive pressure difference \(h^{k+1}\). This is a power-law choice for any finite regularity threshold required by the torus and mirror persistence arguments. All constants refer to this device and this chosen \(k\). [Amrouche and Seloula, higher-order div–curl estimates](https://doi.org/10.1142/S0218202512500455)

## 3. What would give exact first-order continuation

**An exact obstruction to preserving every vacuum field line.** Suppose an actual smooth equilibrium on this whole connected solid torus has \(B=a B_0\), where \(a\) is everywhere nonzero. Solenoidality gives \(B_0\cdot\nabla a=0\), and force balance gives \(\mu_0\nabla p=-a|B_0|^2\nabla a\). Its curl forces \(\nabla |B_0|^2\times\nabla a=0\). Wherever \(B_0\cdot\nabla |B_0|^2\ne0\) the last two identities imply \(\nabla a=0\). Each Cartesian component of a vacuum field is harmonic in the Euclidean interior, hence real analytic. The analytic scalar \(B_0\cdot\nabla|B_0|^2\) is nontrivial because its directional derivative along \(B_0\) at a positive Morse strength minimum is \(\operatorname{Hess}(|B_0|^2)(B_0,B_0)>0\). Its nonzero set is dense in the connected interior. Continuity now forces \(a\) and \(p\) constant throughout. Thus changing magnitudes along precisely the N-220 vacuum lines cannot generate a smooth pressure difference. The field-line directions may change in an equilibrium on the same physical wall. As a sharp check, a straight constant guide \(B_0=e_z\) on a periodic cylinder admits \(B=a(x,y)e_z,\ p=p_* -a^2/(2\mu_0)\); here the analytic scalar above vanishes identically.

If the full \(B_0\) has a smooth global first integral \(p_1\), constant on the outer wall, and (1) has a smooth single-valued solution \(\sigma\) throughout the device, then \(J_1=Z\times\nabla p_1+\sigma B_0\) is exactly divergence-free and tangent to the wall. Step 3 above constructs a full exact solution of the *linearized* fixed-wall equilibrium with zero total net current and unchanged toroidal flux. Conversely any smooth linearized solution supplies just these two equations. If a regular nested flux foliation is supplied from axis to wall, a stronger first-order current condition is possible. Let \(\Psi\) be enclosed toroidal flux, strictly increasing on a common meridional section, let \(I(\Psi)\) be the enclosed trial current, and assume \(I\) is smooth including at the axis with \(I(0)=0\). Adding \(f(\Psi)B_0\) to the trial current adds \(\int_0^\Psi f(t)\,dt\) to its enclosed current and leaves (1) unchanged. The choice \(f=-I'\) sets the entire enclosed-current profile to zero. The requisite smooth foliation and global magnetic-differential-equation inverse are additional hypotheses.

For fixed \(h\), \(B_\beta\to B_0\) in each available fixed regularity norm as \(\beta\to0\). Thus the persistence estimates used for the nondegenerate return-map tori and the strict strength minimum in N-220 can be imposed by a further upper bound on \(\beta\), after fixing the device and the norms. An equilibrium-level particle or ideal-energy theorem would still require the exact nonlinear force law and a stability calculation. The constants in (2)–(4) have not been evaluated for the actual wall or bounded uniformly in N-220's large-aspect-ratio family. The thin region has vanishing width as accuracy improves. Checking (4) against a predeclared minimum volume, pressure difference and residual remains an independent design test.
