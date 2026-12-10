# How much tritium can cross its initial support boundary during the burn?

| Field | Value |
|---|---|
| ID | N-283 |
| Kind | Finite-speed, cumulative particle-number bound on a fixed physical torus |
| Addresses | G-2, G-7, G-8, G-10, Q-39 |
| Depends on | N-275 and N-279 for the two launches, finite gate, geometry and species laws; N-282 for strictly positive net transport at the initial tritium support edge |
| Dependency requirement | A nonnegative phase distribution with speeds bounded by \(c\), local species continuity with nonnegative removal, and regular traces on the moving cuts. The benchmark uses the original dimensionless taper and a sufficiently large admissible physical dilation. |
| Status | Shrinking-strip particle budget and SI reduction derived below. Lean verifies the chain rule for the moving cut, the two-sided real time integral, the round collar integral, the Taylor estimate and the one-percent bound. |
| Last updated | 10 December 2026 |

For every positive time up to four-percent core burn, **more than zero and less than one percent of the initial tritium load crosses its original support boundary on net** on the N-275 or N-279 launch, provided the physical minor scale \(\ell\ge5.7\times10^{11}\,\mathrm m\) also clears the kinetic existence threshold. For any smaller prescribed fraction, a sufficiently large admissible dilation works simultaneously for every prefix of the same burn. This measures transport across one fixed Euclidean torus. [Actual strict crossing](shaped-wall-even-fuel-transport.md) · [Dilute-edge pulse](shaped-wall-causal-burn.md) · [Isobaric pulse](shaped-wall-isobaric-causal-burn.md) · [Lean verification](../../PlasmaLean/Design/FiniteFuelLeakage.lean)

## A signed number budget on two shrinking strips

Let \(d(x)\) be Euclidean distance to the device's central circle. Choose a physical radius \(r\) and elapsed time \(T\) so that \(r-cT>0\), the levels from \(r-cT\) to \(r+cT\) are smooth, and the swept strips lie strictly inside the vessel. The signed outward flux density of a species is \(\Gamma=\int v f\,d^3p\); its particle density is \(n=\int f\,d^3p\). With \(n\ge0\) and \(|v|\le c\), one has \(|\Gamma|\le cn\), independent of collisions or deflection along a characteristic. Assume \(\partial_t n+\operatorname{div}\Gamma=-s\) with \(s\ge0\). Define the instantaneous number flux and surface count by

\[
 j(t,u)=\int_{d=u}\Gamma\cdot\nabla d\,dA,\qquad
 \sigma(t,u)=\int_{d=u}n\,dA,\qquad F_r(T)=\int_0^T j(t,r)\,dt .
\]

Here \(|\nabla d|=1\), \(j\) is particles/s, \(\sigma\) is particles/m and \(F_r\) is a particle count. In particular \(-c\sigma\le j\le c\sigma\). With \(N(t,u)=\int_{d<u}n\), \(S(t,u)=\int_{d<u}s\), the two derivatives of this cumulative stock are \(\partial_tN=-j-S\) and \(\partial_uN=\sigma\). Coarea, divergence and the chain rule below suffice, for instance for the smooth densities and level sets of the two launches.

For \(0\le t\le T\) take moving radii \(l(t)=r-c(T-t)\) and \(b(t)=r+c(T-t)\). The number in the inner strip \(l(t)<d<r\) has derivative

\[
 j(t,l)-c\sigma(t,l)-j(t,r)-\{S(t,r)-S(t,l)\}\ \le -j(t,r).
\]

The outer strip \(r<d<b(t)\) has derivative

\[
 j(t,r)-j(t,b)-c\sigma(t,b)-\{S(t,b)-S(t,r)\}\ \le j(t,r).
\]

Both strips are empty at the terminal time. Integrating gives

\[
 \boxed{\displaystyle
 -\int_{r<d<r+cT}\!\!n(0,x)\,dx\ \le F_r(T)\ \le
 \int_{r-cT<d<r}\!\!n(0,x)\,dx .}
\]

This proof uses only the moving strips. Counting the entire exterior in a closed vessel gives the same cancellation: any nonzero initial stock already outside the cut appears on both sides of the subtraction. For a specular wall,
\[
 F_r(T)=N_{\rm out}(T)-N_{\rm out}(0)
          +\int_0^T\int_{d>r}s\,dx\,dt .
\]
Number-preserving local BGK contributes zero. Deuterons and tritons each have the nonnegative fusion sink; electrons have zero number source. Each therefore satisfies the two-sided bound with its own initial stock, including the populated cold deuterium and electron edge. An alpha species with positive fusion production requires its source in the strip budget. The local proof also works for any smooth interior cut with nonsingular signed-distance collars of the required width.

## A uniform bound at the tritium edge

For either launch, \(n_T(0,x)=n_0 w(d/\ell)\), \(0\le w\le1\), \(w=1\) through \(0.70\), \(w=0\) from \(0.75\). Let \(a=\sup\{z\ge0:w(z)>0\}\), and keep the cut \(r=a\ell\) fixed in physical space from the start. The argument allows a nonmonotone taper. Write \(R\) for the major radius, \(V_1=2\pi^2R\ell^2\) and \(h=cT/\ell\). The exact volume inside \(d<u\ell\) is \(u^2V_1\) for each enclosed round tube under consideration. In particular \(N_{T,0}\ge0.49n_0V_1\), and the upper collar stock is exactly

\[
 n_0V_1\int_0^h 2(a-u)w(a-u)\,du
 \ \le\ n_0V_1(2ah-h^2).
\]

When \(0<h\le0.05\) these strips are interior. Their outer initial tritium stock is zero. In addition N-282 proves strictly positive exterior tritium on every positive prefix by the full support of the hot Jüttner momentum law and bounded forces and multiplicative losses along the selected characteristic. With zero material tritium flux the exterior identity gives strict positivity of \(F_r(T)\). In particular the **sum** of surviving tritium outside \(r\) and tritons consumed there already obeys the same upper bound. It follows that

\[
 0<\frac{F_r(T)}{N_{T,0}}
 \le \frac{2ah-h^2}{0.49}
 \le \frac{1.5h}{0.49}.
\]

Use \(c=299792458\,\mathrm{m/s}\) and the N-275/N-279 stopping time \(T_4<6.2\,\mathrm s\). At \(\ell\ge5.7\times10^{11}\,\mathrm m\) the uniform value of \(h\) is at most \(0.003260901\), and even the last upper bound is below \(0.009983\) on **every** \(0<T\le T_4\). At \(T=0\) the cumulative count is zero. More generally, for a specified tolerance \(\eta>0\), take an admissible \(\ell\) with \(c(6.2\,\mathrm s)/\ell<0.05\) and \(\ell>1.5c(6.2\,\mathrm s)/(0.49\eta)\). The separate kinetic continuation threshold in N-275 remains unevaluated. These are sufficient physical scales for this fixed finite burn, with the cutoff and reaction model held fixed. No such scale is claimed necessary.

## A smooth taper suppresses the initial accessible inventory

If \(w\) extends smoothly by zero beyond its support edge, all of its jets there vanish. Let \(M_k\) bound the absolute \(k\)-th derivative with respect to **dimensionless radius** in \([a-h,a]\), and take \(M_0=1\) if \(k=0\). Taylor's theorem gives \(0\le w(a-u)\le M_k u^k/k!\). Hence

\[
 \frac{F_r(T)}{n_0V_1}
 \le \int_0^h 2(a-u)\frac{M_k u^k}{k!}\,du
 \le \frac{2a M_k}{(k+1)!}h^{k+1}.
\]

For a fixed smooth cutoff the constants for each fixed \(k\) can be taken on \([a-0.05,a]\), uniformly over all prefixes and subsequent dilations. This gives decay faster than any prescribed fixed power as \(\ell\to\infty\) over the fixed pulse. The estimate supplies neither an exponential rate nor a positive lower fraction.

The result is a finite-time **net tritium inventory** bound. Repeated outward and inward passages enter with opposite signs, so it gives no bound on gross circulation, heat carried by a small fast population, or transport across another marked magnetic surface. Its cause is the limited distance that particles can travel over a fixed burn in a very large geometry; it uses no magnetic trapping assumption. This establishes a particle-count test relevant to C2 while leaving its full thermal-transport and longer-time requirements open. [Finite-pulse formulation](shaped-wall-causal-burn.md) · [Actual outward transport and its location](shaped-wall-even-fuel-transport.md)
