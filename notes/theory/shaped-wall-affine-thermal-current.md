# An isotropic thermal current layer with a sharp wall-flux cost

| Field | Value |
|---|---|
| ID | N-337 |
| Kind | Exact relativistic Vlasov–Maxwell and scalar-pressure equilibria, with an analytic necessary size bound |
| Addresses | G-1, G-2, G-7, G-8, Q-22, Q-39 |
| Depends on | N-318 end-field jump, N-323 thermal virial, N-328 cold incidence, N-330 weakly shaped field traces, N-334 cylindrical canonical momenta, N-336 trace-pressure test |
| Dependency requirement | A pair of tangent end fields frozen at one point of the N-330 interface, or their round limits on a periodic filled straight cylinder. Static specular boundary and the laboratory trace-pressure observable. |
| Produces | A finite slab attaining both prescribed fields and minimizing ideal potential energy, a regular filled cylinder attaining the round axis and wall fields, a compulsory power cost, and an ideal interchange obstruction for the cylinder |
| Status | Complete mathematical proofs of the kinetic constructions, operating readouts and slab energy minimum. Suydam's sourced necessary ideal stability criterion excludes the filled cylinder. |
| Lean evidence | In `PlasmaLean.Design.AffineThermalCurrent`, `weighted_virial` assumes the Boltzmann derivative and integrable, decaying energy moments, `operating_wall` checks the quoted numerical budgets, and `necessary_scale` takes the virial lower bound and field jump. `slab_internal_energy` and `slab_magnetic_remainder` check the two finite-deformation energy estimates. `cylinder_ampere`, `cylinder_suydam` and `cylinder_local_mode` check the explicit profiles and the negative reduced interchange trial. |
| Last updated | 11 December 2026 |

The laboratory pressure tensor can be isotropic at every point of a layer carrying a nonzero current. The current in this example comes entirely from a term odd in mechanical momentum. A positive thermal distribution with this term has a compulsory even part at the cold wall. For the N-330 end fields and the N-328 operating pressure, the resulting **600 W/m² gross incidence cap forces a slab width greater than 46 million metres**. One explicit slab and one filled cylinder give less than **491 W/m²** at the outer wall and species temperatures below **0.035 keV** there. Both have a hot, populated open core region. The slab realizes the full vector endpoints on finite cuts. The cylinder supplies regularity at the axis and has a single radial material boundary. [Thermal trace-pressure obstruction for the two-cutoff front](shaped-wall-thermal-scalar-stress.md) · [Pressure-function inverse kinetic constructions](https://arxiv.org/abs/1606.01661) · [Kinetic asymmetric sheets](https://doi.org/10.1002/2017GL074168)

## Finite planar layer at the stable tilt

Fix \(n\) pointing from the hot plane to the cold plane. Let \(B_\pm\) be the two tangent N-330 traces at the chosen point and put \(U_\pm=-n\times B_\pm\), \(d=|U_+-U_-|\), \(e=(U_+-U_-)/d\). Write \(u=U_-\cdot e\) and \(S=\mu_0 p_h\) with \(p_h=480652.9902\) Pa. The jump gives \(du+d^2/2=S\). The admitted round data \(B_-=5e_z,\ B_+=z e_z+v e_\theta\) have \(u=5(z-5)/d<0\), \(4.89<z<5,\ v^2>1.6\). Thus \(u<0,\ d>1.25\) T for sufficiently weak shapes, and \(0<S<0.605\) T². The exact jump persists on the shaped branch. [End-field and pressure data](shaped-wall-reflected-thermal-pedestal.md) · [Uniform stable tilt and clearance](shaped-wall-uniform-tilted-collar.md)

On \(0\le x\le L\) prescribe \(A'(x)=U_-+(x/L)d e\) and \(B=n\times A'\). Let \(a=e\cdot A\) and \(D=a(L)-a(0)=SL/d\), in tesla metres. The normalized hot fraction is
\[
 H(x)=\frac{a(L)-a(x)}D=1-t+g t(1-t),\qquad t=x/L,\qquad
 g=\frac{d^2}{2S}>1 .
\]
Thus \(H(0)=1,\ H(L)=0,\ H\ge0\) throughout and \(H>1\) for \(0<t<1-1/g\). The constant current from Ampère's equation is \(j=-d e/(\mu_0 L)=-p_h e/D\). The field stays below the larger endpoint strength, which is below 5.12 T.

For species \(s\in\{D,T,e\}\) write \(K=\sqrt{m_s^2c^4+c^2|p|^2}-m_sc^2,\ v_s=\nabla_p K,\ R=|p|/|q_s|\), and \(b(R)=\sqrt{R^2+\delta^2}\) with \(\delta=10^{-6}\) T m. Use radial Maxwell–Jüttner distributions \(M_{h,s},M_{c,s}\) normalized to their indicated densities. Set
\[
 f_s(x,p)=M_{h,s}(p)
     \left[H(x)+\frac{b(R)-p\cdot e/q_s}{D}\right]+M_{c,s}(p).
\]
This is smooth and positive for every momentum because \(b(R)>R\). In a static magnetic field the kinetic energy is conserved. The combination \(a+p\cdot e/q_s\) is the tangential canonical momentum divided by charge. Consequently each \(f_s\) solves stationary Vlasov. It is even in \(p_n\) at both ends and satisfies the full specular law.

The odd part integrates to zero against density, energy, and every component of \(p\otimes v_s\). The remaining part is radial. Momentum integration by parts in \(M_{h,s}\) gives \(\int v_i p_jM_{h,s}\,dp=n_s^h\Theta_h\delta_{ij}\), with \(\Theta_h\) in joules. Thus
\[
 j=-p_he/D,\qquad P=p_{\rm tr} I,\qquad
 p_{\rm tr}=p_h H+p_0,\qquad p_h=\sum_s n_s^h\Theta_h .
\]
The constant \(p_0>0\) consists of the buffer and cold pressures given below. This is the actual laboratory raw second moment, including the contribution of species flows in that frame. Directly \(j\times B=-(p_h/D)a'n=\nabla p_{\rm tr}\). Each species may have nonzero tangential mean velocity. The tensor defined by subtracting that mean velocity is a different observable. [Pressure observable in the common-state contracts](../formalization/00-model-contracts.md) · [Relativistic component virial](shaped-wall-juttner-pedestal.md)

## Populated hot core and occupied cold edge

Take \(D=3\times10^7\) T m, \(\eta=10^{-6}\), \(b_*=0.05\) T m, \(k=\eta+b_*/D\). With \(n_s^0=(5\times10^{19},5\times10^{19},10^{20})\) m⁻³ in D,T,e order, use
\[
 \Theta_h=15(1+k)\ {\rm keV},\quad n_s^h=n_s^0/(1+k),\quad
 \Theta_c=0.001\ {\rm keV},\quad
 n_{c,s}=n_s^h[k-\mathbb E_s b/D].
\]
Here and below \(\mathbb E_s\) is expectation under \(M_{h,s}/n_s^h\). The bounds below imply \(\mathbb E_s b<b_*\), hence \(0<\eta n_s^h<n_{c,s}\le k n_s^h\). The density is exactly \(n_s=n_s^h(H+k)\) for every species. The signed charges therefore sum to zero pointwise, allowing \(E=0\) in Gauss's law. This cancellation uses the combined populations. The hot pressure coefficient keeps its given value since \(n_s^h\Theta_h=15\,n_s^0\) in keV density units.

In a common energy unit the pressure per species divided by \(n_s^h\) is
\[
 \Theta_h H+C_s,\qquad
 C_s=\frac{\mathbb E_s[(p\cdot v_s)b]}{3D}
           +\Theta_c[k-\mathbb E_s b/D]>0.
\]
At \(H\ge1\), \(n_s\ge n_s^0\), and \(\Theta_h H-15(H+k)=15k(H-1)\) in keV. Each measured temperature \((\Theta_h H+C_s)/(H+k)\) therefore exceeds 15 keV. Density equals its nominal value at the hot planar end and strictly exceeds it on the indicated open interval.

For uniform estimates let \(X=K/\Theta_h\), \(\tau=\Theta_h/(m_sc^2)<0.03\). Its radial density is proportional to \(x^{1/2} e^{-x}(1+\tau x)\sqrt{1+\tau x/2}\). The normalization is at least \(\Gamma(3/2)\). Replacing the factor after the exponential by \(1+5\tau x/4+\tau^2x^2/4\), and integrating the Gamma moments, gives
\[
 \mathbb EX\le 3/2+(5\tau/4)(15/4)+(\tau^2/4)(105/8)<1.65,\qquad
 \mathbb EX^2\le 15/4+(5\tau/4)(105/8)+(\tau^2/4)(945/16)<5.
\]
For singly charged species and \(M=m_sc^2,\Theta_h\) expressed in keV, the mass shell gives
\[
 \mathbb E R^2=\frac{10^6}{c^2}(\Theta_h^2\mathbb EX^2+2M\Theta_h\mathbb EX).
\]
Using \(M<2810000\) keV, \(\Theta_h<15.00002\) keV and \(c>2.99\times10^8\) m/s gives \(\mathbb E b^2=\mathbb E R^2+\delta^2<0.0017\) (T m)². Cauchy–Schwarz yields \(\mathbb E b<0.05\) T m and \(\mathbb E[Xb]<0.10\) T m, separately for all three species. At \(H=0\), \(p\cdot v_s\le2K\) gives \(\Theta_{{\rm tr},s}\le0.001+2\Theta_h\mathbb E[Xb]/(3Dk)<0.035\) keV. [Species constants and kinetic energy coordinates](shaped-wall-hot-core-thermal-retention.md)

## A compulsory heat-flux term

At a boundary where the unit dipole is tangent, its odd contribution to one-way energy incidence is zero by reflection of the tangent momentum, which preserves the incident hemisphere. The directional average of \((v_n)_+\) at fixed momentum magnitude is \(|v_s|/4\). Write \(e_0=|q_s|\) for the elementary charge. Since \(R\le b\le R+\delta\), the hot part includes the exact mandatory term
\[
 Q_R=\sum_s\frac{n_s^h}{4e_0D}\mathbb E_s[K\,p\cdot v_s].
\]
Integration of \(\partial_{p_i}(K p_i M_{h,s})\) over momentum and summation give
\[
 \mathbb E_s[K\,p\cdot v_s]
 =\Theta_h(3\mathbb E_s K+\mathbb E_s[p\cdot v_s])
 =3\Theta_h(\mathbb E_s K+\Theta_h).
\]
The boundary integrals vanish by the exponential tail. Since \(p\cdot v_s\le2K\) and its mean is \(3\Theta_h\), the mean kinetic energy is at least \(3\Theta_h/2\). It follows that
\[
 Q_{\rm gross}\ge Q_R\ge\frac{15}{8}\frac{p_h}{D}\frac{\Theta_h}{e_0}.
\]
The inequality holds for **any radial buffer** in the full distribution with this fixed thermal dipole at the wall. At fixed \(|p|\) the total radial even component must be at least \(M_{h,s}R/D\) for \(f_s\ge0\) in both aligned momentum directions. Adding an arbitrary nonnegative cold radial population cannot remove this lower bound on the total. At \(\Theta_h/e_0\ge15000\) V and \(Q_{\rm gross}\le600\) W/m², it implies \(D>2.25\times10^7\) T m. Since \(L=Dd/S\), the N-330 end fields require \(L>4.6\times10^7\) m within this unit-dipole, linear-field model.

For our smooth buffer the excess above \(Q_R\) is at most \(p_h\delta c(1.65)/(4D)\) at \(H=0\). Hence
\[
 Q_h\le\frac{p_h}{D}
   \left[\frac34(2.65)\frac{\Theta_h}{e_0}+
                  \frac{\delta c(1.65)}4\right]<479.7\ {\rm W/m^2}.
\]
N-328's exact one-way cold integral gives \(\mathbb E_c[K|v_s|]<0.0046\,c\Theta_c\) for the three species. Their combined cold density is at most \(2\times10^{20}k\) m⁻³. This adds less than 11.1 W/m², for a total below 491 W/m². Under N-328's insulated, perfectly specular material model with zero additional heat sources, the uniform 300 K material solution persists. The planar hot end is an auxiliary inner boundary and has a large gross incidence of its own. The next construction removes that inner material boundary. [Cold kinetic and material boundary models](shaped-wall-pedestal-edge-temperature.md)

## The planar layer minimizes ideal potential energy

Give the slab finite tangential periods, keep its two planar walls fixed, and take any orientation-preserving smooth ideal fluid diffeomorphism \(\Phi\) of the slab onto itself isotopic to the identity. Its displacement \(w=\Phi-\mathrm{id}\) lifts periodically in both tangential coordinates. In Lagrangian variables put \(F=D\Phi,\ J=\det F>0,\ Y=FB\). Conservation of magnetic flux and adiabatic transport of the initial scalar pressure \(p=p_{\rm tr}\) give the potential energy
\[
 \mathcal W(\Phi)=\int\left[\frac{p}{\gamma-1}J^{1-\gamma}
                +\frac{|Y|^2}{2\mu_0J}\right]\,dx,\qquad \gamma>1 .
\]
The integration variable is the initial fluid label. The tangent inequality for the convex function \(J^{1-\gamma}\) bounds the internal-energy change below by \(-p(J-1)\). Subtracting the tangent from the magnetic change gives an exact remainder,
\[
 \frac{|Y|^2/J-|B|^2}{2\mu_0}
  +\frac{|B|^2}{2\mu_0}(J-1)-\frac{B\cdot(Y-B)}{\mu_0}
  =\frac{|Y-JB|^2}{2\mu_0J}.
\]
The sum \(p+|B|^2/(2\mu_0)\) is constant by the planar balance, and \(\int(J-1)=0\) by change of variables. Also \(Y-B=(B\cdot\nabla)w\). At fixed \(x\), \(B\) is constant in both tangent coordinates and has no normal component, so the tangential integral of \(B\cdot(Y-B)\) vanishes by periodicity. These two cancellations give
\[
 \mathcal W(\Phi)-\mathcal W(\mathrm{id})
     \ \ge\ \int \frac{|FB-JB|^2}{2\mu_0J}\,dx \ \ge\ 0 .
\]
Thus every smooth admissible displacement has nonnegative second variation of this static ideal potential energy, even when its tangential wavelength is long. Equality is possible, for example for a rigid tangential translation. The result concerns the scalar ideal-fluid model on the measured pressure and field, with the stated rigid boundary and adiabatic perturbation law. Kinetic or resistive stability uses other evolution equations. [Newcomb's Lagrangian potential energy, equation 2.28](https://www-thphys.physics.ox.ac.uk/people/AlexanderSchekochihin/notes/PlasmaClassics/newcomb62.pdf) · [Modern Lagrangian formulation](https://pubs.aip.org/aip/pop/article/21/10/102109/376361/Variational-integration-for-ideal)

## A filled cylindrical equilibrium through the axis

On the periodic Euclidean cylinder \(0\le r\le W\) let \(\beta=z-5<0,\ d=\sqrt{\beta^2+v^2},\ (e_\theta^*,e_z^*)=(\beta,-v)/d\). Take
\[
 W=\frac{2Dd}{S},\quad B_z=5+\beta (r/W)^2,\quad B_\theta=v r/W,\quad
 \xi=e_\theta^*(r/W)\,\hat e_\theta+e_z^*\,\hat e_z .
\]
The angular part of \(\xi\) is smooth in Cartesian coordinates through the axis and \(|\xi|\le1\), with equality at \(r=W\). For a regular axisymmetric vector potential choose \((rA_\theta)'=rB_z,\ A_z'=-B_\theta\) and set \(a(r)=e_\theta^*(r/W)A_\theta+e_z^* A_z\). The combination \(a+\xi\cdot p/q_s\) is a constant linear combination of the exact axial canonical momentum and angular canonical momentum divided by \(W\), both divided by \(q_s\). Replace \(p\cdot e\) in the planar distribution by \(\xi\cdot p\), and use \(H(r)=[a(W)-a(r)]/D\). It suffices to prove \(H\ge0\) to obtain the same smooth positive distributions. [Weber's cylinder Vlasov invariants](https://doi.org/10.3934/krm.2020040) · [Two cylindrical momenta and regular-axis equations](shaped-wall-cylindrical-thermal-pedestal.md)

With \(t=(r/W)^2\), direct integration gives
\[
 \frac{a(r)-a(0)}D=\frac{(5\beta+v^2)t+\beta^2 t^2/2}{S}.
\]
The linear coefficient is positive by \(\beta>-0.11\) and \(v^2>1.6\). Thus \(H\) decreases strictly from the axis to the wall. The given magnetic jump is \(5\beta+(\beta^2+v^2)/2=S\), so
\[
 H(0)=1+\frac{v^2}{2S}>1,\qquad H(W)=0.
\]
There is an axis-containing open region with hot species strictly above both operating floors. The larger axis pressure relative to the slab supplies the magnetic hoop stress. Ampère's two equations agree identically with the computed current,
\[
 -B_z'=\mu_0 j_\theta,\qquad (rB_\theta)'=\mu_0 rj_z,\qquad
 j=-p_h\xi/D .
\]
Moreover \(a'=(e_\theta^*r/W) B_z-e_z^* B_\theta\), so \(p_h H'=j_\theta B_z-j_z B_\theta\). This proves full scalar force balance at the kinetic trace pressure \(p_h H+p_0\). The wall is specular, every charged species has the same relative density, and Gauss's law permits \(E=0\) on the entire cylinder. All fields and distributions are regular at the axis. In particular there is no line current. The axial and wall fields are exactly \(5\hat e_z\) and \(z\hat e_z+v\hat e_\theta\). Since \(|B|^2=(5+\beta t)^2+v^2t\) is convex in \(t\), its strength is everywhere at most the outer value. The temperature and incidence proof applies unchanged at \(r=W\) because the local unit dipole is tangent and \(H(W)=0\).

At \(D=3\times10^7\) T m the filled radius exceeds \(1.23\times10^8\) m. In an axial period \(\Lambda\), field lines wind by \(\iota(r)=\Lambda v/(2\pi W B_z(r))\) poloidal turns. The nonzero winding goes with nonzero enclosed axial current for every \(r>0\). An imposed zero-enclosed-current core surface would exclude this filled cylinder. [Protected-surface winding test](shaped-wall-cylindrical-thermal-pedestal.md)

## Why the filled cylinder fails ideal stability

For the static ideal scalar-pressure model on the same \(p_{\rm tr},B\), Suydam's necessary local interchange test uses
\[
 \mathcal D=p'_{\rm tr}+\frac{rB_z^2}{8\mu_0}
            \left(\frac{\iota'}{\iota}\right)^2 .
\]
In the present cylinder \(\iota'/\iota=-2\beta r/(W^2B_z)\). The exact pressure derivative is \(-2r(5\beta+v^2+\beta^2t)/(\mu_0 W^2)\). Thus at every interior \(r>0\),
\[
   \frac{\mu_0 W^2}{r}\mathcal D
       =-2(5\beta+v^2)-\frac32\beta^2 t<0.
\]
Both signs of \(v\) give the same result. Since \(\beta\ne0,\ v\ne0\), the pitch is strictly monotone away from the axis. Every open radial interval contains a rational surface for the periodic cylinder. Negative Suydam discriminant there permits a localized ideal perturbation with negative potential energy. The test concerns displacements supported inside the plasma and applies for a fixed conducting wall as well. Increasing \(W\) preserves the sign. This excludes ideal energy stability of this filled cylinder under the project's static ideal-fluid model. A finite amplification threshold over a stated pulse would also require an instability growth rate. [Suydam's original stability analysis](https://www.princeton.edu/~vnd/Suydam.pdf) · [Newcomb's diffuse-pinch energy principle](https://doi.org/10.1016/0003-4916(60)90023-3) · [Repository Suydam convention and local model](../../PlasmaLean/Theory/Equilibrium/ScrewPinch.lean)

The constructions use translational or rotational symmetry. A three-dimensional shaped device would require an invariant or distribution consistent with that wall, its own stability analysis, and a common reacting, finite-pulse transport history. [Lean statements and hypotheses](../../PlasmaLean/Design/AffineThermalCurrent.lean)
