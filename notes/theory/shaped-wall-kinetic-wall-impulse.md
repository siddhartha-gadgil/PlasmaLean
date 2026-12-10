# The vertical momentum a cold wall cannot return

| Field | Value |
|---|---|
| ID | N-345 |
| Kind | Stationary and finite-pulse obstructions from the full kinetic momentum balance in the original shaped vessel |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-220 fixed harmonic guide, N-263 and N-266 kinetic momentum tests, N-265 physical wall certificate, N-285 operating interval, N-288 core floor, N-290 electron occupation and specular incidence, N-292 and N-293 static pressure and inertia bounds |
| Dependency requirement | The filled original vessel, a frozen harmonic field and zero electric field, common scalar equilibrium and actual trace pressure, specular particle reflection, local neutral mixture and semiclassical electron occupation at the material. All tracked kinetic momentum sources sum to zero locally or have zero integrated vertical moment. |
| Produces | Stationary exclusion with arbitrary angular spectra and anisotropic wall stress. A 1.5 s isotropic-core gate requires minor scale above 135,500 m under the stated endpoint gas inertia, or above 137 m using only the endpoint neutral-mixture occupation envelope. Equal signed endpoint moments exclude a gate at every scale. |
| Status | Complete mathematical proof under the stated trace and momentum laws. Lean checks the wall estimates including whole-wall averages, geometric factors, sign, time integral, endpoint Cauchy–Schwarz and necessary lengths. |
| Lean evidence | In `PlasmaLean.Design.KineticWallImpulse`, `normal_fraction` uses the inertia and specular support bounds, `average_normal_fraction` proves their integral consequence, and `vertical_graph_weight` and `geometric_constants` bound the physical wall. `gate_impulse` integrates the supplied signed balance, `moment_mass` proves the endpoint moment inequality, and `pulse_sizes` checks the two stated thresholds. |
| Last updated | 11 December 2026 |

On the original harmonic guide, a stationary thermal core with isotropic pressure exceeds the vertical momentum that an anisotropic cold wall can return under the 600 W/m² gross-incidence cap. In fact, **0.3% of scalar pressure in the vertical direction throughout the core already excludes stationarity**, even if only the whole-wall mean gross power is capped. A pointwise cap lowers the requisite fraction to **0.1%**. During a finite pulse the difference has to accumulate as signed vertical particle momentum. A 1.5 s gate with an isotropic core and the stated endpoint pressure and inertia requires a physical minor scale exceeding **135.5 km**. These conclusions use the raw kinetic tensor everywhere, with no angular distribution ansatz and no equality assumption between normal and scalar pressure at the material. [Earlier pressure-matched wall result](shaped-wall-harmonic-pulse-wall-exclusion.md) · [Operating point](shaped-wall-protected-pulse-performance.md)

## Pressure and momentum that enter the test

Use a connected filled N-220 vessel in the N-265 certified geometry \(0<\epsilon\le2^{-41}\), in minor-length units \(\ell\). Set \(B=H\), the time-independent harmonic guide, and \(E=0\) throughout. Static scalar force balance C4 with the kinetic scalar readout \(p={\rm tr}\Pi/3\) gives \(\nabla p=0\) at each operating time because \(\nabla\times H=0\). Thus \(p=p(t)\); the core floor gives \(p(t)\ge429000\) Pa at the specified times. Ampère's law gives zero total current in the bore. Assume there is no impressed volume current cancelling a particle current. Consequently the total electromagnetic force density on the particles is zero. Species can have different flows and different temperatures. [Frozen-field pressure rigidity](shaped-wall-harmonic-pulse-wall-exclusion.md) · [Core pressure from D/T/e density and temperature](shaped-wall-burn-equilibrium-distance.md)

For each species write \(v=p_{\rm mom}/(\gamma m)\), with \(p_{\rm mom}\) its mechanical momentum. In SI units define
\[
 d\mu=\sum_s \gamma_s m_s f_s\,d^3p_{\rm mom},\quad
 M=\int d\mu,\quad g=\int v\,d\mu,\quad \Pi=\int v\otimes v\,d\mu .
\]
The integrals run over the disjoint union of species' momentum spaces. The tensor is positive semidefinite. It includes flow in the material frame. Work with solutions having finite moments, a well-defined specular gas-side trace, and the weak local momentum equation \(\partial_t g+\operatorname{div}\Pi=S\). For locally momentum-conserving collisions or reactions among all tracked species, \(S=0\). The slightly weaker sufficient condition is \(\int_\Omega Z S_z\,dV=0\) at each time, or zero after time integration for a gate-only statement. A total vector source integral of zero does not by itself guarantee this moment vanishes. A source giving a nonnegative such moment also preserves the lower bounds. [Kinetic moment accounting with sources](shaped-wall-sheath-traction.md)

## Wall-normal stress from arbitrary angular spectra

At the gas-side wall let \(P=\Pi_{nn}\) and let \(Q\) be the gross one-way kinetic power per area in the incident half-space. Specularity gives \( \Pi n=P n\), since every tangential-normal integrand changes sign under reflected normal momentum. Arbitrarily strong tangential stresses are allowed. The actual trace pressure at the wall is \(p(t)\) by the common trace readout and its gas-side limit.

Use local neutrality, D/T/e/fully stripped helium or the same bound on total rest mass per electron, and the positive semiclassical electron phase-density ceiling \(2/h_{\rm P}^3\). The 165 km/s electron momentum trial of N-293 uses only the scalar pressure to give \(M\le0.197+6.07\times10^{-7}p\) kg/m³. Specular return and the relativistic mass shell separately give N-290's normal-stress inequalities
\[
 P^3\le16Q^2M,\qquad 3uP-u^3M\le8Q\quad(u\ge0).
\]
For example, the latter follows by integrating \((|v_n|-u)^2(2|v_n|+u)\ge0\), using \(\int |v_n|^3d\mu\le4Q\). These are distinct uses of the scalar and normal stress. The electron ceiling is a semiclassical model assumption at this trace. [Occupation and specular moment inequalities](shaped-wall-fermion-wall-pressure.md) · [Numerical inertia coefficients](shaped-wall-wall-pressure-field-budget.md) · [Semiclassical phase-space background](https://arxiv.org/abs/1510.01124)

The single choice \(u=18\) m/s gives
\[
 54P\le8Q+5832(0.197+6.07\times10^{-7}p).
\]
At \(Q\le600\) W/m² and \(p=429000\) Pa, this gives \(P<138.29\) Pa. Dividing by \(p\), the right-hand side is nonincreasing above this floor, so \(P<0.000323p<0.00035p\) at any pressure in the operating range. Because the support bound is affine in \(P,p,Q\), the same fraction holds for their averages over any common probability measure with mean \(Q\le600\) and mean \(p\ge429000\). This covers normalized wall area and also normalized wall area and time averaged together.

## A direction with a controlled wall lever

Let \(Z\) denote height above the vessel's midplane, \(A=|\partial\Omega|\), \(V=|\Omega|\) and \(C=\{r\le0.60\ell\}\). In section polar coordinates the wall is \(r=w(\theta,s)\), \(Z=r\sin\theta\), and \(h=1+r\cos\theta/R\) for major radius \(R=N\ell\). N-265 and N-293 give
\[
 .99966\ell\le w\le1.00034\ell,\quad |w_\theta|\le.00136\ell,\quad
 |w_s|\le .01768,\quad .9999999\le h\le1.0000001 .
\]
The volume density is \(hr\,dr\,d\theta\,ds\) and the wall area density is \(wh\sqrt{1+(w_\theta/w)^2+(w_s/h)^2}\). The square root is below 1.0002, giving
\[
    V_C/V>0.359,\qquad Z_*=\max|Z|\le1.00034\ell,\qquad Z_*A/V<2.02.
\]
For the first inequality, bound \(V_C\) below by the integral of \(0.9999999r\) in the round core and \(V\) above by the integral of \(1.0000001r\) up to \(1.00034\ell\). The last quotient is bounded by \(2(1.00034)^2(1.0000001)(1.0002)/[(.99966)^2(.9999999)]\). The major radius cancels. [Certified shape and modal bounds](shaped-wall-electrostatic-sheath.md) · [Exact area element](shaped-wall-wall-pressure-field-budget.md)

Test the true tensor equation with \(X=Z e_z\). For the signed moment \(J(t)=\int_\Omega Zg_z(t,x)\,dV\), integration by parts gives
\[
   J'(t)=\int_\Omega\Pi_{zz}\,dV-\int_{\partial\Omega} Zn_zP\,dA .
\]
The source hypothesis above has been used. The only volume stress in this identity is \(\Pi_{zz}\). Assume \(\Pi_{zz}\ge\eta p(t)\) on \(C\), for fixed \(\eta\ge0\), and use \(\Pi_{zz}\ge0\) elsewhere. The whole-wall mean cap and the coarse numerical margins give
\[
          \frac{J'(t)}{V}\ge (0.359\eta-0.000707)\,p(t).                 \tag{1}
\]
Indeed the outward moment is at most \(Z_* A\overline P\), and \(2.02(0.00035)=0.000707\). A mean cap imposed only on the *entire* space-time gate gives the integrated version of (1), using the time-averaged uniform \(p(t)\) and the same area ratio. It does not give an instantaneous derivative estimate. At \(\eta=0.003\) the coefficient in (1) is \(0.000370>0\). Thus a stationary state is excluded. Over any interval of positive duration with this bound, \(J(T)>J(0)\). Equal endpoint moments, including a pair of globally zero-flow preparations, are impossible at every physical scale.

Under a **pointwise** cap there is a sharper surface estimate. The outward oriented area vector gives
\[
  Zn_z\,dA=h w^2[\sin^2\theta-(w_\theta/w)\sin\theta\cos\theta]\,d\theta\,ds.
\]
For \(a=w_\theta/w\) the bracket is at least \(-a^2/4\) by completing a square. The divergence theorem gives \(\int Zn_z\,dA=V\), and the uniform bounds above give \(\int h w^2d\theta\,ds/V < 2(1.00034)^2(1.0000001)/[(.99966)^2(.9999999)]\). Hence \(\int (Zn_z)_+dA/V<1.000001\). The wall term is at most \(1.000001(0.000323)pV\). Already \(\eta=0.001\) gives \(0.359\eta>1.000001(0.000323)\). This sharper sign uses the actual vertical normal of the shaped wall.

## A finite clock and two endpoint inventories

A static laboratory-isotropic core, including a rest-frame Maxwell–Jüttner mixture in that frame, gives \(\Pi_{zz}=p\) on \(C\). The same conclusion holds at each time for an evolving core whose full raw tensor remains isotropic there. In a 1.5 s gate (1) requires
\[
      [J(1.5)-J(0)]/V \ \ge\
       (0.359-0.000707)(429000)(1.5)>230561\ {\rm Pa\,s}.
\]
To bound what can be stored, apply Cauchy–Schwarz on the positive spatial and kinetic inertia measure to \(Zv_z\) and \(1\). At either endpoint with \(\bar M=V^{-1}\int_\Omega M\,dV\),
\[
  |J|/V\le Z_* \sqrt{\bar M\,V^{-1}\!\int_\Omega \Pi_{zz}\,dV}
         \le1.001\ell\sqrt{3\bar M p}.
\]
Only endpoint values of \(p,\bar M\) occur in this upper bound. For \(p\le481000\) Pa there, the alternatives give

| Interior gas assumptions at both endpoints | Bound on \(|J|/V\) per endpoint | Necessary \(\ell\) at 1.5 s |
|---|---:|---:|
| \(\bar M\le5\times10^{-7}\) kg/m³ | \(<0.8503\ell\) Pa s | \(>135500\) m |
| Local neutral mixture and electron occupation throughout the gas at both endpoints, hence \(\bar M\le0.488967\) kg/m³ | \(<840.83\ell\) Pa s | \(>137\) m |

The tighter inventory is a separate measured or modeled assumption. The occupation-only alternative is much less restrictive on density. Both use the sum of the two endpoint bounds, allowing opposite signed momenta of maximal permitted magnitudes. The global gas occupation bound is needed only at the endpoints for this second inventory. The stationary and equal-impulse exclusions need it only at the wall. A large enough vessel passes these necessary length tests but would still have to produce the required expanding momentum history.

The test applies to a common witness keeping \(H,E=0\), its actual trace pressure in C4 and the specified core, wall and source laws. A fully thermal, driftless Jüttner core satisfies the directional-stress hypothesis there with \(\eta=1\). Core density and scalar temperature measurements by themselves leave \(\eta\) undetermined for an arbitrarily anisotropic distribution. If there are omitted neutral daughters, recoil, volumetric drive or wall emissions, their momentum transfer enters the balance or the boundary traction. Tracking neutrals as another species also requires their actual wall law and a revised mass budget. Counting gross power means counting the incident energy of each reflected particle, even at zero net deposition. N-263 and N-266 use different momentum and particle-stock hypotheses to accommodate sheaths or partial absorption. A re-engineered field and liner such as N-333 do not have the frozen-field and original-wall identities used here. [Earlier sheath traction test](shaped-wall-sheath-traction.md) · [Finite-stock test](shaped-wall-compact-wall-load.md) · [Changed-field pulse](shaped-wall-evolving-thermal-pedestal.md) · [Lean statements and hypotheses](../../PlasmaLean/Design/KineticWallImpulse.lean)
