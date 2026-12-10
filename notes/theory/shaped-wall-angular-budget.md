# Wall power bounds the thermal pressure and angular entropy

| Field | Value |
|---|---|
| ID | N-356 |
| Kind | A geometry-independent exclusion for angular wall distributions |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-288 operating pressure, N-290 and N-293 wall power and inertia laws, N-345 averaged normal-pressure bound, N-350 cold-wall example |
| Produces | At a qualifying readout any isotropic angular marginal carries less than 0.017887% of wall trace pressure; shell-isotropic thermal populations carry less than 0.017036%. Over 99.9318% of the trace lies within \(3.59^\circ\) of the tangent plane. The angular law has total variation distance greater than 0.99435 and relative entropy greater than 12.53 nats from conditional isotropy. A complete pressure cohort undergoing free angular diffusion has integrated exposure below \(5.57\times10^{-12}\). |
| Status | Analytic necessary conditions. Additional Maxwell–Jüttner and angular-diffusion implications state their separate distributional assumptions. |
| Lean evidence | PlasmaLean.Design.AngularWallBudget verifies the normalized moment, aperture inequality, sharp cubic variation bound, Gibbs inequality for exponential tilts, additive component and thermal flux bounds, and finite cohort diffusion budget. |
| Last updated | 11 December 2026 |

The original frozen harmonic field makes the scalar equilibrium pressure uniform. At an operating readout that pressure must be at least \(429000\) Pa. **Even a small isotropic thermal population at the wall can then exclude the candidate**, independently of the remaining species, their angular spectra and the wall shape. With whole-wall mean gross power at most \(600\ {\rm W\,m^{-2}}\), a population isotropic on each energy shell can carry less than \(0.00017036\) of the wall's scalar pressure. At the \(429000\) Pa floor this permits less than \(73.09\) Pa. A Maxwell–Jüttner component at an identified temperature has a considerably smaller per-species pressure allowance. [Scalar pressure floor](shaped-wall-burn-equilibrium-distance.md) · [Normal wall stress bound](shaped-wall-kinetic-wall-impulse.md)

## The wall trace as an angular probability

Let \(d\beta\) be a probability on wall points, or on points and times in the gate. For each species write \(\chi_s=\mathbf p\cdot v_s\ge0\), \(\omega=\mathbf p/|\mathbf p|\) off zero and \(t=|\omega\cdot n|\) relative to the local material normal \(n\). Set \(p=\sum_s\int\chi_s f_s\,d^3\mathbf p/3\), \(P_{nn}=\sum_s\int t^2\chi_s f_s\,d^3\mathbf p\), and \(\bar p=\int p\,d\beta>0\). The joint trace-weighted law is
\[
  dP=\frac{\chi_s f_s\,d^3\mathbf p\,d\beta}{3\bar p},\qquad
  M=\mathbb E_P t^2=\frac{\overline{P_{nn}}}{3\bar p}.
\]
The velocity at zero momentum has zero trace weight. Use finite measurable gas-side traces, the specular one-way gross power law, local neutrality, the spin-two electron phase ceiling and the N-345 mass-per-electron bound for a D/T/e/fully stripped helium mixture or another mixture with that same bound. N-345 then gives \(\overline{P_{nn}}/\bar p<r=0.000323\) whenever \(\bar Q\le600\ {\rm W\,m^{-2}}\) and \(\bar p\ge429000\) Pa. This input implies \(M<r/3\). The argument below uses neither spatial derivatives nor a time derivative, a kinetic evolution equation, gyrotropy or a fixed shape. In particular it applies to the pressure-weighted wall-time law when only the gate-mean power is capped. An instantaneous whole-wall mean cap gives the same result at that instant. [Wall inequalities and mixture assumptions](shaped-wall-kinetic-wall-impulse.md)

Condition on the wall point, time, species and momentum magnitude, jointly denoted \(y\). Use the actual marginal \(P_Y(dy)\), and replace the conditional angular law by uniform area on the direction sphere to obtain the reference \(U\). Under every isotropic conditional law \(t\) is uniform on \([0,1]\). For every \(b>0\), \(P(t>b)\le M/b^2\). At \(b=1/16\),
\[
  P(t\le1/16)>1-256r/3>0.97243,\qquad
  U(t\le1/16)=1/16 .
\]
Thus over \(97.243\%\) of the material-frame stress trace lies within \(\arcsin(1/16)<3.59^\circ\) of the tangent plane. The more conservative \(r=0.00035\) alone gives \(>97.013\%\). These weights include both incoming and outgoing velocities. They are different from particle counts, which can be dominated by cold, almost pressureless particles. [A cold-wall example with sparse pressure-bearing beams](shaped-wall-gyrotropic-isobaric-slab.md)

## Sharp total variation and entropy costs

Define \(\delta=\sup_E|P(E)-U(E)|\). For each aperture \(u\), \(P(t>u)\ge1-u-\delta\). Integrating the layer-cake identity gives
\[
 M=\int_0^1 2u\,P(t>u)\,du
 \ \ge\int_0^{1-\delta}2u(1-\delta-u)\,du=(1-\delta)^3/3.
\]
Hence \(\delta\ge1-(3M)^{1/3}>0.93138\). The bound is sharp for the angular moment problem. Given \(a\in[0,1]\), retain the full isotropic reference density on \(t\le a\) and place the remaining mass \(1-a\) uniformly on the tangent great circle at each \(y\). Then \(\delta=1-a\) and \(M=a^3/3\). Smooth densities can approximate the concentrated mass by a thinner band approaching the equator and approach both values. This sharpness applies to the moment constraint by itself, without imposing the other occupation or power conditions on its extremizers.

For the angular Kullback–Leibler divergence \(D(P\|U)\) in nats, define
\[
 Z(\lambda)=\int_0^1 e^{-\lambda u^2}\,du,\qquad
 \frac{dU_\lambda}{dU}=\frac{e^{-\lambda t^2}}{Z(\lambda)}.
\]
Each tilted conditional law is normalized, so the marginal of \(y\) is preserved. For \(P\ll U\), expansion of the logarithms gives \(D(P\|U)=D(P\|U_\lambda)-\lambda M-\log Z(\lambda)\); singular laws have infinite divergence. Gibbs' inequality follows from \(x\log(x/y)-x+y\ge0\) for \(x\ge0,\ y>0\). The **exact minimum** for a constraint \(M\le m<1/3\), \(m>0\), is
\[
 \sup_{\lambda\ge0}\{-\lambda m-\log Z(\lambda)\}.
\]
Indeed \(-(\log Z)'=\mathbb E_{U_\lambda}t^2\) falls strictly from \(1/3\) to zero since its derivative is \(-\operatorname{Var}_{U_\lambda}(t^2)<0\). The limit follows by rescaling \(v=\sqrt{\lambda}t\). The unique positive \(\lambda\) with moment \(m\) gives equality, with the same conditional angular tilt for each radial, species and wall bin. Equivalently \(m=[1-e^{-\lambda}/Z(\lambda)]/(2\lambda)\) by integration by parts. Choosing \(\lambda=1/(2m)\) and bounding \(Z<\sqrt{\pi}/(2\sqrt{\lambda})\) gives \(D>\frac12\log[2/(\pi e m)]>3.8424\) at \(m=r/3\). The divergence is a property of the normalized stress-weighted law. Converting it to a thermodynamic entropy production rate would require collision and residence data. [Csiszár, information projection and relative entropy](https://doi.org/10.1214/aop/1176996454)

These costs also constrain conditional subsets. Write \(m_y=\mathbb E[t^2\mid y]\). For any \(\eta>0\) the fraction of baseline trace weight with \(3m_y>\eta\) is at most \(3M/\eta\). The bins outside this set have conditional variation distance at least \(1-\eta^{1/3}\). Taking \(\eta=0.00323\), at least \(90\%\) of baseline trace weight has conditional variation distance above \(0.852\). Partial tracking has the same accounting. If \(w\) is the scalar-pressure fraction of a tracked component and \(b\) its smallest normal-stress to scalar-pressure ratio, then \(bw<r\) by addition and nonnegativity. In particular, if an untracked fraction \(u\) has arbitrary positive semidefinite stress and a fraction \(a\) of the remaining pressure is isotropic, \((1-u)a<r\). If a separately admitted high-energy tail carries at most \(s\) of total scalar pressure, an isotropic remainder would require \(1-s<r\). When an untracked carrier changes the charge or inertia law that justified N-345, the full-measure premise \(\overline{P_{nn}}<r\bar p\) must be established for that enlarged mixture. The direct thermal power test below uses only the incidence of the identified species.

## A stronger angular budget from gross power itself

Specularity identifies the incoming energy flux with half the integral of absolute normal energy flux on the whole sphere. If \(V=|v|\), then
\[
 \frac{2\bar Q}{3\bar p}=\mathbb E_P\left[\frac K{|\mathbf p|}t\right],\qquad
 \frac K{|\mathbf p|}=\frac{\gamma}{1+\gamma}V\ge V/2,\qquad
 \mathbb E_P[V^{-2}]\le\frac{\bar M_{\rm in}}{3\bar p}.
\]
Here \(M_{\rm in}=\sum_s\int\gamma m_s f_s\,d^3\mathbf p\) is kinetic inertia; zero-speed atoms contribute no trace. N-345 gives \(\bar M_{\rm in}\le0.197+6.07\times10^{-7}\bar p\) in SI units. Hölder's inequality gives a fractional angular moment bound,
\[
 J=\mathbb E_P[t^{2/3}]
 \le(\mathbb E_P[Vt])^{2/3}(\mathbb E_P[V^{-2}])^{1/3}
 \le\left[\left(\frac{4\bar Q}{3\bar p}\right)^2
                \frac{\bar M_{\rm in}}{3\bar p}\right]^{1/3}
 <j_*=0.00010732 .
\]
One can certify the constant without cube roots. For trial speed \(u=17.4\ {\rm m/s}\), take \(A=Vt/u,\ B=u^2/V^2\); \(2A+B\ge3(A^2B)^{1/3}=3t^{2/3}\). Averaging gives \(9u\bar pJ\le8\bar Q+u^3\bar M_{\rm in}\). Thus \(P(t>1/16)\le16^{2/3}J<0.000682\), an angular statement about all charged trace carriers.

More generally, for \(a>0\), the tail argument gives \(\mathbb E_P[t^a]\ge (1-\delta)^{a+1}/(a+1)\), with the same sharp belt and ring example. At \(a=2/3\), \(\delta\ge1-(5J/3)^{3/5}>0.99435\). The sharp entropy argument also applies with \(t^a\) in place of \(t^2\). Its exact optimizer is the normalized \(e^{-\lambda t^a}\) tilt at the prescribed moment, by the same variance argument. For \(a=2/3\), \(Z_a(\lambda)<\Gamma(5/2)\lambda^{-3/2}\) by extending the angular integral to infinity. At \(\lambda=3/(2j_*)\) this gives
\[
 D(P\|U)>\tfrac32\log\!\left(\frac{3}{2j_*}\right)-\log(3\sqrt{\pi}/4)-\tfrac32
 >12.53\ {\rm nats}.
\]
The exact tilt gives the optimizer for each individual angular moment budget. Other wall constraints can additionally restrict its realization. Even a component with only an isotropic angular marginal after integrating over energy uses \(3/5\) of a fractional moment per unit trace weight; its trace fraction is less than \(5j_*/3<0.00017887\).

The gross-power identity also constrains each anisotropic high-energy subset without any total inertia premise. If it carries trace fraction \(w\) and \(K/|\mathbf p|\ge v_0>0\) throughout, its conditional angular mean satisfies \(w\mathbb E[t\mid\mathrm{subset}]\le2\bar Q/(3\bar p v_0)\). The \(a=1\) variation inequality therefore requires a conditional angular variation distance at least \(1-\sqrt{4\bar Q/(3w\bar p v_0)}\) from isotropy for that subset. Use the reference with the subset's own wall, species and radial marginals.

## How much thermal plasma could be present at the wall?

Let the pressure tensors of an identified thermal component and an unrestricted remainder add, with nonnegative distributions. For material-frame isotropic thermal particles \(P_{nn,\mathrm{th}}=p_{\mathrm{th}}\), so \(\overline{p_{\mathrm{th}}}<r\bar p\). This allowance is for **all** isotropic pressure combined. For a uniform Maxwellian bulk, \(\overline{p_{\mathrm{th}}}=\sum_s \overline{n_s k_B T_s}\), with each species using its own local density and temperature. The same normal-pressure bound covers the sum of **proper** thermal pressures of locally drifted perfect gases, since \(T_s^{nn}=p_{s,\mathrm{proper}}+(e_{s,\mathrm{proper}}+p_{s,\mathrm{proper}})\gamma_{\rm bulk}^2 v_{s,n}^2/c^2\ge p_{s,\mathrm{proper}}\). A shifted population's lab-frame scalar pressure includes drift. [Stress-energy tensor for a Maxwell–Jüttner gas](https://academic.oup.com/book/56195/chapter/443489689)

A stronger species test uses the positive one-way flux of a material-frame isotropic component. If its number density is \(n_s\), and \(\langle\cdot\rangle_s\) denotes its radial number expectation,
\[
 Q_s=\frac{n_s}{4}\langle K v\rangle_s,\qquad
 p_s=\frac{n_s}{3}\langle |\mathbf p|v\rangle_s,\qquad
 \frac{K}{|\mathbf p|}=c\sqrt{\frac{K}{K+2m_sc^2}} .
\]
For a combined subpopulation isotropic on each species' energy shells, let \(d\sigma=\gamma m_s f_{s,\mathrm{iso}}\,d^3\mathbf p\,d\beta\), summed over species. Then \(3\bar p_{\mathrm{iso}}=\int V^2d\sigma\) and \(8\bar Q\ge8\bar Q_{\mathrm{iso}}\ge\int V^3d\sigma\) since \(K\ge\gamma m_s V^2/2\). Integrate \((V-u)^2(2V+u)\ge0\) with \(u=21.9\ {\rm m/s}\) to obtain
\[
 9u\bar p_{\mathrm{iso}}\le16\bar Q+u^3\bar M_{\rm in},\qquad
 \bar p_{\mathrm{iso}}<0.00017036\bar p .
\]
Here odd signs or extra power carried by the unrestricted remainder cannot cancel a positive incident flux. The untracked-fraction inequality improves to \((1-u_{\rm miss})a<0.00017036\) for a shell-isotropic fraction \(a\) of the remaining pressure and untracked trace fraction \(u_{\rm miss}\). This stronger bound specifically uses shell isotropy in the material frame. The earlier \(0.000323\) limit for the proper pressures of drifted gases uses only their normal stress.

The factor \(1/4\) is the hemisphere mean of the incoming cosine with respect to the full sphere. Thus an isotropic pressure-bearing subcomponent confined to \(K\ge K_0>0\) consumes at least \(\frac34 c\sqrt{K_0/(K_0+2m_sc^2)}\,p_s\) of gross power. For an unshifted Maxwell–Jüttner population write \(\vartheta=k_BT/(m_sc^2)\), \(y=K/(m_sc^2)\); its radial number law is proportional to \((1+y)\sqrt{y(y+2)}e^{-y/\vartheta}\,dy\). Radial integration by parts gives \(p_s=n_sk_BT\), and
\[
 \frac{Q_s}{p_s}
  =\frac c4\frac{6\vartheta^3+4\vartheta^2}
      {\int_0^\infty(1+y)\sqrt{y(y+2)}e^{-y/\vartheta}\,dy}
  \ \ge v_*(\vartheta)=c\sqrt{\frac{2\vartheta}{\pi}}\,
   \frac{1+3\vartheta/2}{1+15\vartheta/8+15\vartheta^2/16}.
\]
The numerator before dividing by temperature is \(\int_0^\infty(y^3+2y^2)e^{-y/\vartheta}dy\). The denominator bound uses \(\sqrt{2+y}\le\sqrt2(1+y/4)\) and the first three half-integer gamma integrals. The exact expression and bound hold for any positive temperature. Hence \(\sum_s\overline{n_s k_BT_s v_*(\vartheta_s)}\le600\) is necessary even with unrestricted extra species contributing nonnegative power. A wall **upper** temperature limit alone supplies no positive lower speed \(v_*\).

As an example use the N-350 wall temperature \(0.09966777\) keV. Each row grants the entire \(600\ {\rm W\,m^{-2}}\) cap to that species, and the three contributions must additionally meet the joint sum bound. Numbers are rounded outwards using the electron, deuteron and triton rest energies. [CODATA recommended constants](https://doi.org/10.1063/5.0279860)

| Isotropic species | \(v_*\) exceeds (m/s) | Maximum mean \(p_s\) (Pa) | Maximum mean \(n_s\) (\({\rm m}^{-3}\)) |
|---|---:|---:|---:|
| Electron | \(3.3403\times10^6\) | \(1.797\times10^{-4}\) | \(1.13\times10^{13}\) |
| Deuteron | 55139 | 0.01089 | \(6.82\times10^{14}\) |
| Triton | 45057 | 0.01332 | \(8.35\times10^{14}\) |

N-350 uses an electron density \(1.505\times10^{22}\ {\rm m^{-3}}\); fewer than \(7.51\times10^{-10}\) of those electrons could belong to a Maxwell–Jüttner component at the quoted temperature. The same allowance is about \(9.1\times10^{-8}\) of its deuterons and \(1.11\times10^{-7}\) of its tritons, with each fuel density half the electron density. Most of the particles in the N-350 cold ball can be isotropic because that ball carries only about \(0.214\) Pa of pressure, has a degenerate energy spectrum and has a much lower pressure per ball particle. Rare tangential particles supply the high trace reading of the complete mixture. [N-350 cold wall reservoirs](shaped-wall-gyrotropic-isobaric-slab.md)

## A finite residence-time implication

Suppose a specified energy-preserving cohort undergoes \(\partial_\tau f=D(\tau)\Delta_{S^2} f\) with \(D\ge0\), fixed material normal, and no replenishment, direction-dependent selection, angular forcing or uncompensated streaming during the stated residence. At specular reflection \(t^2\) is invariant. The function \(3(\omega\cdot n)^2-1\) has spherical Laplace eigenvalue \(-6\). Writing \(h=3\mathbb E_{\rm cohort}t^2\), \(d=\int D(\tau)d\tau\), this yields \(h_{\rm out}=1+(h_{\rm in}-1)e^{-6d}\ge1-e^{-6d}\). A cohort of final trace fraction \(w\) therefore needs \(w(1-e^{-6d})<r\). For a family of disjoint cohorts the sum or integral of these lower bounds must fit the same budget. With \(w=1\) and a common lower exposure \(d\), one must have \(d<-\log(1-r)/6<5.385\times10^{-5}\). In a moment equation with extra forcing \(h'=-6D(h-1)+S\), add its signed contribution \(\int e^{-6\int_\tau^T D}S(\tau)d\tau\) before making the comparison. A pulse duration alone specifies neither residence exposure nor a value of \(w\). [Lorentz angular scattering and its normalization](https://www.sciencedirect.com/science/article/pii/S0021999121006628)

The fractional angular budget sharpens the permitted exposure. For the spherical heat kernel started at any deterministic direction, set \(M_k(d)=\mathbb E[t^k]\). The zonal Laplacian is \((1-z^2)\partial_{zz}-2z\partial_z\), \(z=\omega\cdot n\), so \(M_2'=2-6M_2\), \(M_4'=12M_2-20M_4\) with respect to \(d\). For \(L=3M_2^2-M_4\), \(L'+20L=24M_2^2\) and \(L(0)=2M_2(0)^2\ge0\). Thus \(M_4\le3M_2^2\) for each such heat kernel. Hölder gives \(M_2\le M_{2/3}^{3/5} M_4^{2/5}\), hence \(M_{2/3}^3\ge M_2/9\ge(1-e^{-6d})/27\); at \(M_2=0\) the inequality holds directly. This lower bound is uniform over initial directions. Averaging the kernels therefore covers **arbitrary initial angular mixtures**, even though those mixtures need not satisfy the stated kurtosis estimate themselves.

Consequently a cohort of final trace fraction \(w\) with at least exposure \(d\) must satisfy
\[
  \frac{w}{3}(1-e^{-6d})^{1/3}<j_* .
\]
For disjoint cohorts with different exposures sum the left sides using their final trace weights. In particular, if \(w=1\), the integrated angular diffusion must satisfy
\[
 d<-\tfrac16\log(1-27j_*^3)<5.57\times10^{-12}.
\]
This last estimate assumes the unforced angular heat kernels throughout each counted residence. Measuring the common pulse duration without angular collision rates and trajectory residence times cannot establish this exclusion.
