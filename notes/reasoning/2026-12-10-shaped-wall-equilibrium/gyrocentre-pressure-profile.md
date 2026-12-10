# A collisionless cylinder with a 100:1 temperature profile at constant pressure

In a straight circular cylinder with a specular wall, exact full-orbit Vlasov distributions can give each species zero flow, zero heat flux and constant isotropic pressure while its temperature falls by a factor of 100 from axis to wall. The edge density rises by the same factor. For nominal 10 keV core electrons at \(10^{20}\,\mathrm{m}^{-3}\), the edge still intercepts more than **4 TW/m²** of one-way kinetic energy. A perfectly reflecting stationary wall returns all of it.

## The distribution and the boundary

Take \(r=|x_\perp|\le a\) in a straight circular cylinder with periodic axial coordinate, \(E=0\), \(\mathbf B=B e_z\), \(B\ne0\). Fix a species with mass \(m>0\), signed charge \(q\ne0\), core density \(n_0>0\) and desired core pressure temperature \(\Theta_c>0\) in energy units. Set \(\kappa=m/(qB)\). For the nonrelativistic Lorentz law \(\dot v=\kappa^{-1}v\times e_z\), the energy and

\[
G=x_\perp+\kappa(v\times e_z)
\]

are conserved between reflections. Indeed \((v\times e_z)\times e_z=-v_\perp\), which gives \(\dot G=0\). At the radial wall specular reflection reverses \(v_r\) and preserves \(v_\theta,v_z\). The vector \(G\) may change at impact, but its squared length \(r^2+2\kappa r v_\theta+\kappa^2(v_r^2+v_\theta^2)\) does not. Both invariants used below thus preserve the specular trace.

Choose any smooth compactly supported nonnegative radial velocity density \(M\), normalized to one and rescaled so \(\mu_2=3\Theta_c/m\), where \(\mu_j=\int |v|^j M(v)\,dv\). The same dimensionless radial template can serve all species, with its middle velocity scale chosen separately for each mass and core temperature. Let \(M_\lambda(v)=\lambda^{-3}M(v/\lambda)\), take speed ratios \(\lambda_1=1/\sqrt{1000},\ \lambda_2=1,\ \lambda_3=\sqrt2\), and set

\[
g=\sum_{i=1}^3 w_i M_{\lambda_i},\qquad
(w_1,w_2,w_3)=\left(\frac{2000000}{999\cdot1999},-\frac2{999},\frac1{1999}\right),\qquad
f(x,v)=n_0\left[M(v)+\frac{99}{a^2}|G|^2g(v)\right].
\]

Smooth radial bumps supported in a sufficiently narrow annulus give three disjoint shells if desired. The formulas also hold for overlapping supports. Require \(|\kappa|\sup_{v\in\operatorname{supp}M}|v|\le a\), a bound on the **middle** shell. Since \(g\ge-(2/999)M\), points in that support have \(f\ge n_0(1-792/999)M\) by \(|G|\le2a\). Elsewhere \(M=0\) and \(g\ge0\). Thus \(f\ge0\) everywhere, and it is smooth in Cartesian variables, including on the axis. Dependence on the two conserved quantities proves the stationary Vlasov equation and the specular boundary condition exactly, at finite Larmor radius.

## Moments and field closure

Put \(S_j=\sum_i w_i\lambda_i^j\). Scaling gives \(\int |v|^j g\,dv=S_j\mu_j\). With denominator \(999\cdot1999=1997001\), the numerators for \(j=0,2,4\) are respectively \(2000000-3998+999\), \(2000-3998+1998\) and \(2-3998+3996\). Thus \(S_0=1\) and \(S_2=S_4=0\). For a radial signed density, its second moment tensor is its second radial moment times \(\delta_{ij}/3\), and its fourth moment tensor is its fourth radial moment times \((\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk})/15\). Its odd tensor moments vanish by parity.

Expand \(|G|^2=r^2+2\kappa x_\perp\cdot(v\times e_z)+\kappa^2|v_\perp|^2\). In the density integral only the \(r^2\) part of the correction survives. In the first velocity moment the linear part multiplies the zero second tensor of \(g\), and the other parts are odd. In the second tensor the constant part multiplies the zero second tensor, the linear part is odd, and the quadratic part multiplies the zero fourth tensor. In the third tensor only the linear part has even parity, and again multiplies the zero fourth tensor. Consequently, for every radius,

\[
 n=n_0(1+99r^2/a^2),\qquad \int v f\,dv=0,\qquad
 P_{ij}=m\int v_i v_j f\,dv=n_0\Theta_c\delta_{ij},\qquad
 \int v_i v_j v_k f\,dv=0.
\]

The heat flux \(m\int |v|^2v f\,dv/2\) vanishes. The thermal energy density equals \(3n_0\Theta_c/2\), and \(\Theta=(\operatorname{tr}P)/(3n)=\Theta_c/(1+99r^2/a^2)\). These are full tensor and moment-temperature identities. The distribution itself can depend on pitch even on the axis. For multiple species use the same radial multiplier and choose \(\sum_s q_s n_{0s}=0\), for example \(n_{0D}=n_{0T}=n_{0e}/2\) for singly charged D–T. Then the actual charge and current densities vanish pointwise, so \(E=0\) and the imposed constant axial magnetic flux obey the stationary Maxwell equations. Constant total pressure also obeys static scalar ideal-MHD balance. In particular the extra kinetic invariant permits the varying density and temperature ruled out for global energy-only populations in a quasineutral bulk. [Energy-only profile theorem](../../../PlasmaLean/Theory/Kinetic/NeutralEnergyProfile.lean)

## Incident power at the nominally cold edge

At \(r=a\) let \(Q^+=(m/2)\int_{v_r>0}|v|^2v_r f\,dv\) denote one-way incident kinetic energy per unit area and time. For the uniform angular law on the unit sphere, with \(u=v/|v|\), the averages of \(1_{u_r>0}u_r\), \(1_{u_r>0}u_r^3\), and \(1_{u_r>0}u_r u_\theta^2\) are \(1/4,1/8,1/16\). These follow by using \(u_r\) uniform on \([-1,1]\) and averaging the remaining squared tangential components equally. The term linear in \(v_\theta\) still integrates to zero on the incident hemisphere. Hence the exact one-way flux is

\[
 Q^+=\frac{mn_0}{8}\left[(1+99S_3)\mu_3+\frac{297}{4}\frac{\kappa^2}{a^2}S_5\mu_5\right].
\]

Here \(S_5>0\) since \(4\sqrt2/1999>2/999\). Also \(1+99S_3\ge1+99(2\sqrt2/1999-2/999)>0.94\), for example by \(\sqrt2>7/5\). Jensen's inequality for the probability density \(M\) gives \(\mu_3\ge\mu_2^{3/2}\). Thus

\[
 Q^+>0.94\,\frac{3n_0\Theta_c}{8}\sqrt{\frac{3\Theta_c}{m}}.
\]

For the nominal electrons alone, \(m_e<9.12\times10^{-31}\,\mathrm{kg}\), \(n_{0e}=10^{20}\,\mathrm{m}^{-3}\), and \(\Theta_c=10\,\mathrm{keV}\) give \(Q^+>4.0\times10^{12}\,\mathrm{W/m^2}\) in this nonrelativistic model. A stationary specular wall returns the same energy and receives normal momentum per unit area and time \(2m\int_{v_r>0}v_r^2 f\,dv=n_0\Theta_c\). Under an additional deposition law retaining a fraction of incident electron energy, a 10 MW/m² deposition cap requires that fraction below \(2.5\times10^{-6}\) if all other loads are nonnegative. A change to absorbing or inelastic wall data changes the stationary solution. [CODATA electron mass and eV conversion](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf#page=51)

## Symmetry and collision assumptions

An alternative calculation uses only the energy \(H=m|v|^2/2\) and canonical angular momentum \(P_\theta=mr v_\theta+qBr^2/2\). Replace \(|G|^2\) by \(2P_\theta/(qB)+2\kappa^2H/m=|G|^2+\kappa^2v_z^2\). This nonnegative multiplier is bounded above by \((r+|\kappa||v|)^2\). Specular invariance and positivity persist, and the extra term has zero density, first, second and third moments against \(g\) by the same tensor cancellations. The one-way-flux formula changes \(297/4\) to \(99\), leaving the same lower bound. This identifies a single additional angular momentum sufficient for this particular straight-guide reference. The exact shaped N-220 wall has only finite rigid symmetries. An exact continuation of this kinetic state on the shaped wall would require another invariant or a different construction. [Physical wall symmetries](wall-symmetries.md)

All of these are stationary **collisionless**, nonreacting reference solutions in a periodic straight cylinder. The field lines of the uniform guide have zero rotational transform. Positive compact velocity shells are outside the local Maxwellian equilibrium class of the ordinary elastic Landau collision operator. Maintaining the profiles with collisions or D–T nuclear reactions requires an evolution or source model, as does net pulse output. Neither the 100:1 moment-temperature contrast nor zero net specular heat alone controls material incidence. [Multispecies Landau entropy and equilibria](https://arxiv.org/abs/1602.07135) · [Finite-pulse transport requirements](../2026-12-10-finite-thermal-transport/README.md)
