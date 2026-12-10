# What the pressure inside a spherical billiard determines at its wall

| Field | Value |
|---|---|
| ID | N-364 |
| Kind | An auxiliary inverse problem, finite-time core-penetration bound and stationary counterexample |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-288 core pressure floor, N-292 and N-345 wall incidence laws, N-350 neutral cold reservoirs, N-356 angular pressure budget |
| Produces | For stationary free streaming in a ball, a constant scalar pressure throughout the volume determines the entire reversal-even, energy-integrated angular trace at almost every point. A constant scalar on an open wall collar alone admits smooth, charge-neutral, low-power examples. A finite-gate chord calculation bounds the mean core pressure without stationarity. |
| Requires | A Euclidean ball, free straight chords, stationary specular material, nonnegative phase densities and finite moments with the indicated traces. The pointwise inverse result uses phase densities absolutely continuous with respect to phase volume. |
| Status | Complete for the auxiliary billiard. Rotational symmetry and a straight field-free chord are essential in the inverse theorem. |
| Lean evidence | PlasmaLean.Design.SphericalBilliardRigidity proves the affine two-endpoint Abel kernel, continuous recovery from its second integral, chord and core penetration bounds, and wall, radius and collar thresholds. The rotation and Funk decomposition, Fubini reduction and smooth example are proved below. |
| Last updated | 11 December 2026 |

In a field-free specular ball, spatially constant scalar pressure throughout the gas forces the even part of the stationary, energy-integrated angular pressure distribution to be isotropic. At almost every material point this gives \(P_{nn}=p\). At a pressure of \(429000\) Pa or more the N-292 material laws then require more than \(104\ {\rm MW\,m^{-2}}\) of gross charged incidence. Without stationarity, a finite chord-residence bound still applies. A high pressure constant on only a thin collar allows a different outcome: the example below is an exactly stationary, charge-neutral Vlasov–Maxwell population in a ball with a wall reading of \(480652.9902\) Pa and incidence below \(600\ {\rm W\,m^{-2}}\). Its pressure falls in the interior. [N-292 pressure and power inequality](shaped-wall-harmonic-pulse-wall-exclusion.md) · [N-345 distinct scalar and normal pressures](shaped-wall-kinetic-wall-impulse.md)

## Abel inversion after rotational averaging

Take a radius \(R\), momentum magnitude \(P>0\), direction \(\omega\) and species inertia \(D_s=\gamma_s m_s\). Free relativistic streaming follows straight chords at speed \(V=P/D_s\). Core and material scalar readings use the raw material-frame stress trace divided by three. Average the phase law under simultaneous rotations of position and momentum, using Haar probability on \({\rm SO}(3)\). This commutes with the flow, reflection and the scalar-pressure readout. At the wall the resulting law depends only on \(P\) and \(t=|\omega\cdot n|\), with the reflected signs identified. Write it as \(F_s(P,t)\) and put
\[
 A(t)=\frac{4\pi}{3}\sum_s\int_0^\infty \frac{P^4}{D_s}F_s(P,t)\,dP .
\]
No factorization of pitch, energy or species is assumed. The wall-area means of scalar and normal pressure are respectively \(\int_0^1 A(t)dt\) and \(3\int_0^1 t^2A(t)dt\). Along each stationary ray the area-averaged law retains its boundary value. For \(s_0=r/R\), \(u=|\omega\cdot e_r|\), its material pitch is \(t=\sqrt{1-s_0^2+s_0^2u^2}\) by angular momentum conservation. Set \(z=1-s_0^2\), let \(p(z)\) be the spherical mean of the local scalar pressure at that radius, and put \(a(y)=A(\sqrt y)\). Integration in \(u\) gives
\[
 G(z)=2\sqrt{1-z}\,p(z)=\int_z^1\frac{a(y)}{\sqrt{y-z}}\,dy,\qquad
 \int_x^1\frac{G(z)}{\sqrt{z-x}}\,dz=\pi\int_x^1a(y)\,dy .                \tag{1}
\]
The inner integral after exchanging \(y,z\) in the second identity is \(\int_x^y[(z-x)(y-z)]^{-1/2}dz=\pi\), as the affine change to \([-1,1]\) shows. Nonnegative integrands permit Tonelli directly. Finite wall trace makes \(a\) integrable. Comparing (1) to \(a\equiv p_0\) and differentiating the absolutely continuous cumulative function proves that \(p(z)=p_0\) for almost every radius implies \(A(t)=p_0\) almost everywhere. This first result needs only the **spherical mean** of the scalar pressure. [Classical Abel inversion in radial integral geometry](https://www2.math.upenn.edu/~ccroke/chap3.pdf)

There is a stable statement without differentiating data. If \(|p(z)-p_0|\le e\) almost everywhere, the positive kernel in the second integral has mass \(\int_x^1 2\sqrt{1-z}/(\pi\sqrt{z-x})\,dz=1-x\), obtained by applying (1) to the constant density. Consequently
\[
 \left|\int_h^1 2t[A(t)-p_0]\,dt\right|\le e(1-h^2)\qquad(0\le h\le1).
\]
Thus the pressure profile controls every cumulative incident angular trace weighted by one power of the normal cosine, including bins with grazing particles.

## Pointwise spatial pressure determines the even orientation profile

Retain the angular momentum orientation \(k=(x\times\omega)/|x\times\omega|\) and impact parameter \(\beta=|x\times\omega|/R\). They are preserved both on flights and at reflection. The exceptional sets \(\beta=0,1\) have zero phase volume. At fixed \(P,\beta,k\) successive reflection points move on the oriented circle in \(k^\perp\) by angle \(2\arccos\beta\). Except at a countable set of \(\beta\) the rotation divided by \(2\pi\) is irrational. An invariant integrable function on this circle is constant almost everywhere: its \(m\)-th Fourier coefficient is multiplied by \(e^{2im\arccos\beta}\) at each bounce. All indices \(m\ne0\) therefore vanish. Stationarity also gives constancy along each flight. Disintegration using the smooth wall flux coordinates away from grazing makes these statements valid for almost every \(P,\beta,k\). They cover general stationary characteristic phase densities; a singular measure supported on a resonant orbit is a separate case. [Circular billiards and invariant curves](https://num.math.uni-goettingen.de/~summer/tabachnikov_billiardsbook.pdf)

Define \(H(\beta,k)\) as the energy and species integral of these laws with the same \(4\pi P^4/(3D_s)\) weighting. At \(x=s_0R e\), varying the azimuth of \(\omega\) at fixed \(u=|\omega\cdot e|\) sends \(k\) uniformly around \(k\perp e\). Denote normalized integration around this great circle by \(\mathcal F\), the Funk transform. With \(v=s_0^2\), the local scalar is
\[
  2\sqrt v\,p(\sqrt v R e)
   =\int_0^v \frac{\big(\mathcal F H(\sqrt y,\cdot)\big)(e)}{\sqrt{v-y}}\,dy .       \tag{2}
\]
If \(p(x)=p_0\) almost everywhere in the ball, the left-ended version of (1) gives \(\mathcal F H(\beta,e)=p_0\) for almost every \(\beta,e\). This transform determines the even part of \(H\). Indeed its multiplier on the degree \(l\) spherical harmonics is \(P_l(0)\) in the normalization \(\mathcal F1=1\), and \(P_{2j}(0)=(-1)^j\binom{2j}{j}/4^j\ne0\). The multiplier argument also works for integrable profiles: test against smooth harmonics, use the rotation-invariant symmetry interchanging \(k\) and \(e\), then use density of spherical polynomials in continuous functions. We obtain
\[
  \frac{H(\beta,k)+H(\beta,-k)}2=p_0
\]
almost everywhere. Together with the nonsingular chord coordinates, this forces the **local reversal-even trace-weighted angular density** to be constant at almost every wall and bulk point. All even angular pressure observables, including the actual normal stress, equal those of the locally isotropic trace. The conclusion combines energy bins and species. Odd circulating parts can survive, for example by adding a sufficiently small odd multiple of \((x\times\omega)\cdot e/R\) to a positive radial law. Two energy bands can also offset each other's contribution to the trace. [Funk inversion](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/abs/funk-transform-as-a-penrose-transform/3EF8104699F1971BA8B7ECA5394EFE1D) · [Funk–Hecke multipliers](https://doi.org/10.1007/s11854-024-0348-x)

## Core penetration, including a finite gate

For \(0<\sigma\le1\), the stationary occupancy of the radius-\(\sigma R\) core satisfies
\[
 \sigma^3\bar p_{\rm core}=
  3\int_0^1 A(t)t\sqrt{(t^2+\sigma^2-1)_+}\,dt
  \ \le \sigma\,\overline{P_{nn}}_{\rm wall}.                               \tag{3}
\]
This follows also by integrating the first equation of (1) over the core volume. The half-chord in the core has length \(R\sqrt{(t^2+\sigma^2-1)_+}\le R\sigma t\). At \(\sigma=1\), (3) is an equality, the spherical virial. If \(p\ge p_w\) on a concentric collar of relative thickness \(d\) and is nonnegative elsewhere, then \(\overline{P_{nn}}\ge p_w[1-(1-d)^3]\). Under the N-345 cap \(\overline{P_{nn}}<0.000323p_w\) a collar is limited to \(d<0.00010768\). At a wall reading \(p_w\le480653\) Pa with \(\bar Q\le600\ {\rm W\,m^{-2}}\), the more direct \(18\ {\rm m/s}\) inertia trial gives wall \(\overline{P_{nn}}<142\) Pa. Thus stationary core-mean pressure at \(\sigma=0.60\) is below **395 Pa**, irrespective of angular smoothness or any wall symmetry. [Specular inertia and pressure trials](shaped-wall-kinetic-wall-impulse.md)

The time-dependent form uses the actual flights. Let \(N\) count hits on a trajectory during an observation of length \(T\). Position-space time spent in the core is at most \((N+1)2R\sqrt{(t^2+\sigma^2-1)_+}/V\), since every complete chord and each endpoint piece have the same \(\beta,t\). This gives \(V T_{\rm core}\le2R\sigma(Nt+1)\). Integrate over initial phase measure with the raw pressure weight \(PV f_0/3\). The initial-to-impact flux Jacobian is \(|v\cdot n|dt\,dA\,d^3\mathbf p\); each hit contributes \(2Pt\) to the integral of normal stress over wall and time. Dividing by full volume and time, using \(V_{\rm ball}=A_{\rm wall}R/3\), yields
\[
 \boxed{\displaystyle
 \sigma^2\langle p\rangle_{\rm core,time}
 \le\langle P_{nn}\rangle_{\rm wall,time}
 +\frac{2R}{3T}
    \left\langle\sum_s\int |\mathbf p|\, f_{s,0}\,d^3\mathbf p\right\rangle_{\rm full\ volume}.}       \tag{4}
\]
Initial arbitrary angular dependence and interrupted endpoint chords are included. Collisions or external forces changing the flights would require a separate error account. Cauchy–Schwarz bounds the final inventory on the right by \(\sqrt{3\bar p_0\bar M_0}\) with \(M_0=\sum_s\int \gamma_s m_s f_{s,0}\,d^3\mathbf p\). If the N-345 occupation and inertia assumptions also hold initially *throughout the volume*, and \(\bar p_0\le480653\) Pa, this momentum inventory is below \(840\ {\rm kg\,m^{-2}s^{-1}}\). A gate of \(1.5\) s with \(\langle p\rangle_{\rm core,time}\ge429000\) Pa, \(\sigma=0.60\) and wall \(\langle P_{nn}\rangle<142\) Pa then needs \(R>413\) m. Equation (4) also applies directly when the initial momentum is separately measured.

## The difference between a constant interior and a constant collar

There is one continuation result for a collar. Suppose the rotationally averaged, energy-integrated wall trace has a grazing plateau \(A(t)=A_0\) for \(0<t<g\), \(g>0\). If \(p=p_c\) on any open interval in \(0<z<g^2\), (1) gives
\[
 (p_c-A_0)\sqrt{1-z}
    =\int_g^1 (A(t)-A_0)(1-z/t^2)^{-1/2}\,dt .
\]
Both sides are real analytic on \((-\infty,g^2)\) and coincide there. As \(z\to-\infty\), the integral tends to zero, while \(\sqrt{1-z}\) diverges, so \(p_c=A_0\). At \(z=0\) all Taylor coefficients give \(\int_g^1(A-A_0)t^{-2j}dt=0\), \(j=0,1,\ldots\). Polynomials in \(t^{-2}\) are dense in \(C[g,1]\) since the coordinate is a homeomorphism to a compact interval. Therefore \(A=A_0\) almost everywhere. A grazing gap is the special case \(A_0=0\). This continuation concerns the averaged trace; the full angular conclusion of (2) used the scalar throughout the ball.

**Smooth traces can instead realize an exactly constant high-pressure collar at low power.** Choose \(0<d<1\) and a smooth nonnegative nonincreasing cutoff \(p_b(z)\), equal to one for \(0\le z\le d/3\) and zero near and beyond \(d\). Let \(G_b(z)=2\sqrt{1-z}\,p_b(z)\) and prescribe the invariant angular factor
\[
 a_b(y)=-\frac1\pi\int_y^1\frac{G_b'(z)}{\sqrt{z-y}}\,dz\quad(0\le y\le1).
\]
It is nonnegative, vanishes for \(y\ge d\), and is smooth up to the endpoints. For smoothness write the integral using \(z=y+h\) and extend \(G_b'\) smoothly beyond the domain with zero near its upper end; the integrable \(h^{-1/2}\) factor is fixed when differentiating. Applying the beta integral once more gives \(\int_z^1 a_b(y)/\sqrt{y-z}\,dy=G_b(z)\). In particular \(\int_0^1 a_b(t^2)dt=1\). The phase function \(a_b(1-|x\times\omega|^2/R^2)\) is an exact invariant under flight and material reflection, even under momentum reversal, and all its wall directions satisfy \(t\le\sqrt d\). This construction has no constant grazing plateau.

For a physical wall example use one common smooth cold radial momentum law for electrons at density \(1.505\times10^{22}\ {\rm m^{-3}}\) and give each fuel species one half of that number law. The smoothed, nearly filled N-350/357 Fermi ball retains strict occupation margin, contribution below \(595\ {\rm W\,m^{-2}}\) for all species together, and combined scalar pressure below \(0.5\) Pa. Add a smooth radial, large-momentum shell multiplied by the same invariant factor \(a_b\), with the same number normalization at the wall before mixing. Use a common convex mixture and choose its coefficient to make the resulting wall scalar exactly \(p_w=480652.9902\) Pa; the shell's unmixed pressure tends to infinity, so the mixing coefficient tends to zero. Its energy and angular variables separate. Its scalar pressure at any radius equals its wall pressure times \(p_b(z)\). For fixed \(d\), \(a_b\) is bounded; distributing the shell over \([L,2L]\) and increasing \(L\) leaves the total below the occupation cap, since its number profile scales as \(L^{-3}\). For all three masses \(P^2/D_s\sim cP\) on that shell. As in N-357, each full-number species pressure can therefore be placed within \(1\) Pa of \(p_w/2\), with the fuel half-weights applied afterwards. All wall pressure temperatures are strictly between \(0.099\) and \(0.1\) keV.

The shell contributes one-way incidence at most \(\tfrac32 c\sqrt d\,p_w\), using \(K/P\le c\) and specularity. Take, for example, \(\sqrt d=10^{-14}\); its contribution is below \(2.17\ {\rm W\,m^{-2}}\). Every species is even in momentum; its current vanishes identically. The common momentum laws with the stated half-weights cancel charge pointwise throughout the sphere. Thus \(E=B=0\) and these distributions solve the stationary collisionless Vlasov–Maxwell system with the specular conductor. Their scalar pressure is exactly \(p_w\) on the nonempty collar \(0\le z\le d/3\); it drops to the cold ball pressure away from the collar. Its extraordinary thinness and large tail energy are allowed by the mathematical model. The construction gives no fusion core. [Common-momentum neutral reservoirs](shaped-wall-transverse-wall-population.md) · [Gross incidence and angular weights](shaped-wall-angular-budget.md)

## Transfer to the shaped vessel

The spherical proof requires conservation of the full angular momentum vector, straight flight, complete great circles of orbital plane normals and a known chord length. The toroidal material and magnetic Lorentz force of N-220 change these ingredients. Static momentum balance still gives an ordinary virial when the net particle force vanishes, but \(x\cdot n\) is variable and the spherical identity \(\bar P_{nn}=\bar p_{\rm volume}\) no longer follows. In particular the millimetre-minor-radius prescribed-guide construction retains a hot core and a cold wall for a finite interval using meridional magnetic angular momentum. The ball supplies a test for proposals that try to deduce constant-volume pressure from a curved, exactly isobaric collar, and identifies the role of grazing structure; it does not exclude that toroidal branch. [Characteristic aperture on the original shaped vessel](shaped-wall-characteristic-aperture.md)
