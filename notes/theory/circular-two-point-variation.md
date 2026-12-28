# Two-point variation at a released planar sheet

Alternative method in [N-474](circular-momentum-tail.md).

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-473` |
| Title | Two-point variation at a released planar sheet |
| Kind | proof |
| Addresses | `G-2`, `G-7`, `G-8`, `Q-26`, `Q-28`, `Q-43` |
| Depends on | [N-471](circular-maxwell-continuation.md) §§1, 3, 5, 6, 12 and [N-472](circular-relativistic-pulse.md) §§2, 6 |
| Dependency requirement | A supplied bounded planar weak solution with a fixed momentum cap, Lipschitz driven fields, two exterior radial profiles and the local source bounds below. Neither (M9) nor uniqueness of this solution is an input. |
| Produces | A direct proof of the mixed-rate version of (M9) on the line with the time error equal to zero, and estimates for translated probes |
| Difficulty | Research. The drift jumps on two moving lines. The diffusion coefficient can diverge at zero momentum. |
| Status | Partial Lean proof. The integrated estimates used for the physical inverse-cube law are proved. See N-474. |
| Lean evidence | `Mild.Column.Change.absorb` in [EntropyYoung](../../PlasmaLean/Design/CircularMovingGraphRelColumnEntropyYoung.lean) covers the scalar absorption step of §7. [Rotation](../../PlasmaLean/Design/CircularMovingGraphRelColumnRotation.lean) proves the radial convolution identities and [TimeMoment](../../PlasmaLean/Design/CircularMovingGraphRelColumnTimeMoment.lean) gives a Lipschitz representative for each tested moment. The [adjoint calculation](../../PlasmaLean/Design/CircularMovingGraphRelColumnAdjointLine.lean) covers (10) for inverse-cube coefficients with the indicated field bounds. [WeightIntegral](../../PlasmaLean/Design/CircularMovingGraphRelColumnWeightIntegral.lean) gives the logarithmic radial cost. [`Multiplier.interfaces`](../../PlasmaLean/Design/CircularMovingGraphRelColumnMultiplierInterfaces.lean) gives the interface estimates and [`SheetRun.PressureStep.translations`](../../PlasmaLean/Design/CircularMovingGraphRelDiscrepancySheetSeeds.lean) uses them on the physical sheet. |
| Audit evidence | not audited |
| Last updated | 2026-12-28. Lean evidence and alternative method |
| Alternatives | [N-474](circular-momentum-tail.md) |

## Purpose and scope

The comparison in [N-471 §6](circular-maxwell-continuation.md) needs momentum variation of its **planar** reference even if this reference is obtained only by weak convergence. We estimate that very solution. Two momenta undergo the same infinitesimal rotation. This preserves their separation and leaves a single error from the different scattering rates. A positive floor in a smoothed absolute value allows the angular energy of the original density to pay for this error.

Work in light-speed-one units on $0<t<S<\infty$, with normal coordinate $z\in\mathbb R$ and momentum $p\in\mathbb R^3$. Fix units of time and momentum once and for all, as in N-472 with energies in keV. All unit cutoffs below refer to these coordinates. The proof is local in momentum but uses the whole normal line with integrable weight $\beta(z)=\exp(-\sqrt{1+z^2})$. There is no periodic identification of distant cuts.

## Dependencies

### Input equation and traces

Write $y=(z,p)$, $r=|p|$, $\omega=p/r$ for $r>0$. Use finitely many species and suppress the species index $i$ when clear. Assume bounded nonnegative densities $F_i$ supported in $r\le L$ on every time slice up to null sets. The weak equation including the launch is
$$
 (\partial_t+b\cdot\nabla_y)F=\nu(r)\Delta_\omega F+Q,\qquad
 b=(V_3,e+V\times B_*),\quad e=q_i E,\quad B_*=q_i B.
 \tag{1}
$$
Here $Q_i=Q_i(F(t,z,\cdot))$ is the signed local source. The velocity is a smooth radial energy gradient, for example $p/\sqrt{m_i^2+r^2}$ with positive rest energy $m_i$. We use only bounded first derivatives, $V\parallel p$, symmetry of $D_pV$ and $|V_3|\le v_*<1$ on a fixed enlarged ball containing all supports with room to spare. Thus $\operatorname{div}_y b=0$ even across the jumps. The bounded fields are sums of Lipschitz functions of $(t,z)$ and constant multiples of the two step functions $1_{t-\sigma z>0}$, $\sigma=\pm1$, up to null sets. This is the line solution for one tangential magnetic step plus the driven fields.

Set $R_j=(A_j p)\cdot\nabla_p$ for the three coordinate generators of rotations at unit angular speed. Then $\Delta_\omega=\sum_j R_j^2$, negative on nonconstant spherical harmonics. There is **no** factor $r^{-2}$ here. For each slot take either $\nu=0$ identically or a positive $C^1$ rate away from zero with
$$
 c r^{-2}\le \nu(r)\le C r^{-3},\qquad |r\,\partial_r\nu|\le C\nu
 \tag{2}
$$
on the enlarged punctured ball. Constants can depend on that ball. This includes positive multiples of inverse cubed momentum or inverse cubed relativistic speed. Values at zero are immaterial. The upper bound makes the angular action on a smooth test integrable since $R_j^2 f=O(r)$ there. A mere upper bound on the rate does not suffice for this proof.

For every prefix ending strictly before $S$, assume (1) against smooth compact momentum tests in one slot times compact $C^1$ spacetime tests vanishing at the final time. Thus the integral of $F(\partial_t+b\cdot\nabla_y+\nu\Delta_\omega)\phi+Q\phi$ plus the initial pairing vanishes. The launch is given by two compact $C^1$ momentum profiles on $(-Z,0)$ and $(0,Z)$ and zero elsewhere, where $Z>2S$. Assume for each sign a radial profile $F_\sigma(t,p)$ with bounded first derivatives and common compact momentum support such that
$$
 F(t,z,p)=F_\sigma(t,p)\quad\text{a.e. on }\quad t<\sigma z<Z-t .
 \tag{3}
$$
It suffices to have this equality in a fixed exterior collar of each front. We use no equation for the profiles. No exterior agreement is imposed at $z=\pm Z$.

### Relation to the current Lean inputs

These are source-level interfaces in the on-demand design modules, without a build claim for the argument below. Paths are relative to `PlasmaLean/Design/` with prefix `CircularMovingGraph`.

* `PlanarTested.lean` gives `Planar.Kinetic.Tested` and `Bounds`. Use the cells `cellsOf L g`, hence extend their densities by zero outside the cap. `PlanarProbe.lean` defines `Probe` and `action`. `AngleTestStep.lean` defines `Bath.AngleTest.lap` by second derivatives along the three unit-speed rotations.
* `RelColumnSolution.lean` supplies the fields and prefix laws in `Mild.Column.Solution` through `bounds`, `tested`, `lipschitz`, `identify` and `controlled`. `Realization` supplies the magnetic step and measurability. Its `sing` alone does not give (2), and its `pz` alone does not give $Z>2S$.
* `RelColumnProjectTestLaunch.lean` defines `lineLaunch`. In `RelColumnUntouched.lean`, `Realization.untouched` requires a reference path and equality of its initial cell to the chosen seed. Taking $a=\sigma Z/2$ gives (3) because $|z-a|+t<Z/2$ is precisely the stated sector. The $C^1$ profiles and the two reference hypotheses must be supplied for the chosen seeds.
* The model source is `Transfer.rawLaw` in `RelGateRaw.lean`. We spell out the estimates used from its law below. They apply to the fixed calibrated smooth windows and physical reaction with `Parameters.hc` and `Parameters.hq` in `RelReactionInput.lean`. A generic locally Lipschitz map of unweighted densities would not suffice.

## Sources and prior work

This is an alternative to the auxiliary regularized evolution in N-471 §5. It uses the first spherical harmonic cancellation of (M12) and the adjoint correction of (M22). The calculation below includes the commutator and chain-rule arguments needed for the discontinuous drift and the singular diffusion. No renormalization or trace theorem for these coefficients is assumed.

## Theory development

### 1. Statement in probes

Run the proof twice. In the first run set $w_i=1$ and $\Lambda=1$. In the second take $0<\epsilon\le1$, $\Lambda=1+\log(1/\epsilon)$, and
$$
 w_i(p)=(\epsilon^2+r^2)^{-1}\ \text{in (2)},\qquad w_i=1\ \text{if }\nu_i=0.
$$
Use $\epsilon=1$ as the scale restriction in the first run. On any fixed ball, $w_i$ has a uniform positive lower bound and
$\int w_i\,dp\le C$, $\int (w_i/r)\,dp\le C\Lambda$ by radial integration. A shift of length at most $\epsilon$ changes either $\beta w_i$ by at most a fixed factor, since $|(\log\beta)'|\le1$ and $|\nabla\log w_i|\le1/\epsilon$.

**Theorem.** Under (1)–(3) and the source conditions in §4, for almost every $t$ and every $|u|\le\epsilon$ in $\mathbb R^4$,
$$
 \sum_i\int \beta(z)w_i(p)|F_i(t,y+u)-F_i(t,y)|\,dy
 \le C\Lambda |u|.
 \tag{4}
$$
The constant depends on $S$, the cap and enlarged ball, field and source bounds, the strict velocity gap, rate constants, profile bounds and the positive front clearance. It is uniform for $Z-2S$ bounded away from zero with those bounds fixed. One exceptional set works for both runs and all dyadic $\epsilon$. This implies (M9) with $a(t)=0$ on the stated finite $z$ interval, with unit weight on the zero-rate slots as in N-471 §12.

### 2. Weak calculus on annuli

Here and below take compact normal intervals and compact annuli away from zero before removing cutoffs. Convolve $F$ in $y$ with a product of smooth unit-mass nonnegative mollifiers of radii $a\delta$ in $z$ and $\delta$ in $p$, the latter radial, $0<a\le1$. Denote the result by $F^\delta$. Testing at each translated center with these kernels and a scalar time test gives an absolutely continuous time representative with the convolved launch. Indeed every distributional time derivative so obtained is an integral of bounded functions against derivatives of fixed kernels on the enlarged annulus. Fubini and the time primitive give a jointly usable representative, smooth in the spatial variables for fixed scales. Thus only the stated separated tests are needed.

The mollified equation has right side $Q^\delta+E^\delta+\sum_j R_j C_j^\delta$ in addition to $\nu\Delta_\omega F^\delta$, with
$$
 E^\delta=b\cdot\nabla F^\delta-(b\cdot\nabla F)^\delta,\qquad
 C_j^\delta=R_j((\nu F)^\delta-\nu F^\delta).
$$
This follows from rotation equivariance of the radial convolution and $R_j\nu=0$. In $E^\delta$ the integrand is the coefficient difference dotted with the differentiated kernel times the input. For Lipschitz coefficients this is bounded on local $L^1$ by $C(1+a^{-1})$ at fixed $a$ and tends to zero by approximation by smooth inputs, using divergence freedom. For a step part split the momentum coefficient difference first at fixed $z$, then change $z$. The first integral tends to zero by the same density argument using only momentum divergence freedom at fixed $z$ (the step factor at the output is bounded). The second uses only momentum derivatives of the kernel, costing $C/\delta$, on strips of width $2a\delta$ at the two fronts. Its local spacetime $L^1$ cost is at most $Ca$ by boundedness of $F$. Take $\delta\downarrow0$ at fixed $a$, then $a\downarrow0$, or use a diagonal sequence. Setting the two mollifier widths equal would leave a nonvanishing error estimate.

On compact annuli $C_j^\delta\to0$ in spacetime $L^2$. The difference of rates contributes $O(\delta)$ against a kernel derivative of $L^1$ norm $O(1/\delta)$, giving a uniform local $L^2$ bound. On smooth inputs commute the rotation through each convolution and use $R_j\nu=0$ to get convergence. In the zero-rate case the error vanishes identically.

Test first with $F^\delta$ times a nonnegative smooth spatial cutoff radial in momentum, equal to one on a smaller region. Integration by parts in $R_j$ and Young's inequality absorb the angular errors because $\nu$ has a positive lower bound on the annulus in (2). The launch, transport of the cutoff, source and drift error are bounded. Hence $R_jF\in L^2_{\rm loc}$ there for scattering slots, by weak compactness and distributional identification. Now $R_jF^\delta\to R_j F$ strongly on smaller regions by convolution. This justifies the square identity and smooth convex chain rules there. For pairs of points use the same mollification in each copy. At fixed pair scale and fixed compact annuli all derivatives of the regularized scalar entropy used below are bounded on the input range. Pair angular error terms vanish after one integration by parts by the local $L^2$ estimates and Fubini. Drift errors vanish in $L^1$. No spatial derivatives of the original density enter this passage. Time integration from the launch to almost every endpoint follows by convergence of the spatial integrals along a subsequence, on a countable exhaustion of prefixes. Lipschitz test coefficients are admissible by smoothing with uniformly bounded first derivatives and almost everywhere convergence of those derivatives.

### 3. Two one-point estimates

For a scattering slot write $W=w/r$. The square identity gives
$$
 \int_0^S\!\int \beta W\nu\sum_j |R_j F|^2\,dy\,dt \le C\Lambda .
 \tag{5}
$$
Use $\beta W$ with a smooth inner radial cutoff zero through $r=h$, one from $2h$, derivative bounded by $C/h$, and an outer cutoff beyond all supports. Normal cutoffs tending to one with bounded derivatives may always be inserted thanks to integrability of $\beta$. The inner drift cost is $O(\epsilon^{-2}h)$ since $W\le\epsilon^{-2}/r$. Launch and source cost $C\Lambda$. The delicate term is $W'(r)(e\cdot\omega)F^2$. On each sphere use $\Delta_\omega(e\cdot\omega)=-2e\cdot\omega$ and integrate once by parts. Since $|W'|\le3W/r$, Young's inequality bounds this by a small fraction of the dissipation plus $CW F^2/(r^2\nu)\le CW F^2$. Radial cutoffs commute with rotations. Let $h$ decrease to zero at fixed $\epsilon$ using Fatou.

For each fixed $k>0$, $s=t-\sigma z$ and sufficiently small $\eta\le c_0\epsilon$,
$$
 \int_0^S\!\int_{|s|\le k\eta}\beta w |F-F_\sigma|\,dy\,dt\le C_k\eta^2 .
 \tag{6}
$$
The difference has bounded compactly supported forcing $Q-(\partial_t+b\cdot\nabla_y)F_\sigma$ since the radial profile is annihilated by rotations. On annuli the convex approximation $\sqrt{x^2+\lambda^2}-\lambda$ and §2 give the absolute-value inequality with this forcing in modulus and nonpositive angular defect. Test with $\beta w$ times a nonnegative function of $s$ equal for $s\ge0$ to $e^{-s/\eta}\chi(s/\eta)$, where $\chi$ is smooth nonincreasing, one through $k$, zero from $k+1$. Extend smoothly by the same formula times a lower cutoff zero through $-\eta$, one from $-\eta/2$. On the negative strip the discrepancy vanishes by (3) when $\max(1,k)\eta<Z-2S$, including the part outside the lower cutoff for $k>1$. On $s\ge0$ the derivative along transport is at most $-(1-v_*)/\eta$ times this function. This absorbs the derivative of $\beta w$ of relative size $C(1+\epsilon^{-1})$. Initial data and integrated forcing cost $O_k(\eta)$ by the width and $\int w\le C$. The inner cutoff costs $O(\epsilon^{-2}h^2)$ and the angular test term vanishes. Drop the nonnegative terminal term to obtain (6). This calculation works separately for each sign even when the strips overlap.

### 4. Difference scale and source terms

Take a radial smooth nonnegative unit-mass kernel $K$ in $\mathbb R^4$ supported in the unit ball and bounded below by a positive constant on the ball of radius $3/4$. Put $K_\eta(u)=\eta^{-4}K(u/\eta)$ and
$$
 A_\eta(t)=\sum_i\iint \beta(z)w_i(p) K_\eta(y'-y)
             |F_i(t,y')-F_i(t,y)|/\eta\,dy\,dy'.
$$
For every $|u|\le\eta\le\epsilon$, the left side of (4) is bounded by $C\eta A_\eta(t)$. Insert $F_i(t,y+h)$ between the two values and average $h$ on the ball of radius $\eta/4$ around $u/2$. Both increments have length at most $3\eta/4$ and the second base weight is comparable after translation. This controls pure momentum or pure normal translations. In upper estimates one may replace $K_\eta$ in the definition of $A_\eta$ by the normalized indicator of its ball or by $\eta|\nabla K_\eta|$ at cost $C$.

We require a uniformly bounded source of common compact momentum support and
$$
 \sum_i\iint \beta w_i K_\eta(y'-y)|Q_i(t,y')-Q_i(t,y)|/\eta\,dy\,dy'
 \le C(1+A_\eta(t)).
 \tag{7}
$$
Here is a verification for the physical law. Write $U=F(t,z,\cdot)$ and use the sum of momentum $L^1$ norms on the slots. All bounds are on the fixed phase box.

**Scalar factors.** After multiplication by the gate the coefficients are bounded and Lipschitz in this norm. Counts and compact-ball moments have this property. Event scores are integrals of bounded kernels against the product of the two fuels, so use the difference of products and their bounded masses. In the active region the electron count exceeds $0.6$ and its mean energy exceeds the low replacement energy by more than $1$ and is below the high energy by more than $0.3$. The denominators in `rawLaw` are separated from zero and the square root in the radiation is Lipschitz there. Smooth transitions and the cooling function are Lipschitz on bounded arguments. For one inactive input, if its electron count is at most $0.6$, bound the active gate by the difference of the count factors. Otherwise both means are Lipschitz in the moments for this pair and the active gate is bounded by the gate difference. Multiply by the bounded active coefficient. Two inactive inputs contribute zero.

**Losses and fixed profiles.** The replacement profiles and intrinsic alpha window are bounded $C^1$ on the working ball. The fuel loss is the fuel itself times an integral of the accepted rate against the other fuel, with bounded value and bounded momentum derivative by the compact $C^1$ acceptance law. Its change with the other fuel costs that fuel's unweighted $L^1$ change. Thus the translated own-slot density always uses its own weight. For a coefficient change multiplying a bounded density or a smooth profile translation use $\int w_i\le C$ on the ball. At displacement $u=(u_z,u_p)$ first change the cell from $z$ to $z+u_z$ at fixed momentum and then translate momentum in the latter cell. The unweighted spatial changes integrated against $\beta$ cost $C\eta A_\eta$ by the directional bound and lower bounds on the weights. Shifting the normal integration variable costs at most $e^\eta$.

**Daughter gains.** Write $G(f,g)$ for either ungated gain from fuel densities $f,g$. The chart density is the pushforward of the accepted product and direction law. Testing against functions bounded by one gives
$$
 \|G(f,g)-G(\tilde f,\tilde g)\|_1
 \le C(\|f-\tilde f\|_1+\|g-\tilde g\|_1)
$$
on the mass box. The output ceiling follows by integrating the bounded incident density in the smooth product charts over the fixed compact remaining coordinates with bounded Jacobian factors. The active output stays in a fixed annulus, even for mollified fuels, because the incident acceptance window is unchanged. Thus its weight and small translates of the weight are uniformly bounded there. This proves the spatial estimate and handles changes of the scalar gate.

For the remaining translation mollify **each fuel only in momentum** at radius $\eta$. The directional bound and zero integral of the derivative of the mollifier give
$$
 \int\beta(z)\left(\|f-f_\eta\|_1+\eta\|\nabla f_\eta\|_1\right)\,dz
 \le C\eta A_\eta
$$
and likewise for $g$. The chart estimate is
$$
 \|\nabla G(f_\eta,g_\eta)\|_1
 \le C(1+\|\nabla f_\eta\|_1+\|\nabla g_\eta\|_1).
$$
Indeed differentiating the chart integral differentiates a smooth compact kernel or one incident factor. Change variables back to the incident pair and direction with bounded chart coefficients. The derivative contributions integrate separately against the undifferentiated bounded factor. There is no product of derivative norms. Translate the mollified output by $u_p$ using the fundamental theorem of calculus, then remove both input mollifications by the pushforward estimate at both points. This costs $C\eta(1+A_\eta)$ after normal integration. The bounded output weight applies whenever either value is nonzero. Averaging these directional estimates proves (7).

The relevant source interfaces are `Reaction.physical` in `RelReactionExact.lean`, `ProductChart.source_eq` in `RelDaughterSource.lean` (channel, nonnegative integrable measurable inputs, $52000\le c\le52002$, $q\ge0$), `ProductChart.source_variation` and `source_gradient` in `RelDaughterVariation.lean` ($C^1$ incident factors, with a fuel-box ceiling for the latter), and `birth_annulus` in `RelReactionShell.lean` for the product densities. One can choose measurable representatives and use the chart pushforward directly for mollified inputs.

### 5. The two-point calculation

Use primes for evaluation at $y'$ at the same time, never for differentiation of the rate. Write $\mathcal R_j=R_j+R'_j$ and $\mathcal D=\sum_j\mathcal R_j^2$. Each $\mathcal R_j$ has zero divergence and annihilates $K_\eta(y'-y)$, both radii and both rates. This uses simultaneous rotation, since $(p'-p)\cdot A_j(p'-p)=0$. Let
$$
 D=\partial_t+b\cdot\nabla_y+b'\cdot\nabla_{y'},\qquad
 d=(F'-F)/\eta,\qquad
 (D-\nu\mathcal D)d=(Q'-Q)/\eta+\frac{\nu'-\nu}{\eta}\mathcal D F' .
 \tag{8}
$$
In fact $\mathcal D F'=\Delta_{\omega'} F'$ and likewise for $F$. There is only one time derivative. We integrate on $r>2\eta$ so that $r'\ge r/2$ on the pair support, and (2) implies
$$
 \nu'\asymp\nu,\qquad |\nu'-\nu|/\eta\le C\nu/r
$$
by integrating the logarithmic derivative. The zero-rate case needs neither comparison.

For scattering slots set
$$
 \Phi=\sqrt{d^2+r^{-2}},\quad n=d/\Phi,\quad m=1/(r\Phi),\quad
 H=\partial_d n=r^{-2}/\Phi^3.
$$
Then $|n|,|m|\le1$, $0<H\le r$, and
$(\partial_d m)^2/H=d^2/\Phi^3\le r$. Since $Dr=e\cdot\omega$, we get
$$
 (D-\nu\mathcal D)\Phi
 = n(D-\nu\mathcal D)d-\nu H|\mathcal R d|^2
    -m(e\cdot\omega)/r^2.
 \tag{9}
$$
Here $|\mathcal R d|^2$ denotes the sum of the three squares. For a zero-rate slot take $\Phi=\sqrt{1+d^2}$, $n=d/\Phi$ and omit the angular and last terms. A floor independent of $r$ on the scattering slots would lose the small factor $H\le r$.

### 6. Adjoint weight at the fronts

Write $I_\eta=\sum_{\sigma=\pm1}1_{|t-\sigma z|\le\eta}$. Replace the two free electric steps by smooth steps across those strips and leave the Lipschitz part intact. Thus $|e-e_\eta|\le C I_\eta$ and $|\partial_{t,z} e_\eta|\le C(1+\eta^{-1} I_\eta)$ almost everywhere. In the weighted run for a scattering slot put
$$
 g=-\chi_0(r)\frac{w\, e_\eta\cdot p}{\nu(r)},\qquad \zeta=w(1+g),
$$
where $\chi_0=1$ near zero and is cut off smoothly at a fixed small radius. In every other case take $g=0$. We have
$$
 |g|\le C/(r\nu)\le Cr,\qquad |R g|\le C/(r\nu),\qquad
 |\nabla_p g|\le C/(r^2\nu).
$$
These inequalities use $w\le r^{-2}$ and (2), with the fixed transition annulus included in the constants. Choose the support small enough that $|g|\le1/4$. The adjoint expression satisfies
$$
 |(D+\nu\mathcal D)(\beta\zeta)|
 \le C\beta w (1+\eta^{-1} I_\eta).
 \tag{10}
$$
Indeed $Dw=-2w^2 e\cdot p$ and $\nu\mathcal D g=2\chi_0 w e_\eta\cdot p$. In their sum after the product rule the unmatched step costs $Cw I_\eta/\epsilon$, the outer annulus costs $Cw$, and $|g Dw|\le Cw/(r^2\nu)$. The remaining derivatives of $g$ obey (10) by the displayed bounds. This is where the force jumps themselves, as opposed to jumps of the initial density, enter the test.

### 7. Paying for unequal rates and the floor

Integrate (9) against $\beta\zeta K_\eta$ and an inner radial cutoff $\xi$ zero through $2\eta$ and one from $3\eta$ with derivative bounded by $C/\eta$. Also cut off $r$ beyond the common supports plus one. A compact cutoff in the primed variables equal to one on the relevant support can be inserted before integrating. All angular integrations below leave the radial and kernel factors unchanged. At fixed $\eta$ these calculations follow from §2, including (8) with angular errors from both copies. Write $X=|\mathcal R d|$, $Y=|\mathcal R F'|$. Suppress common nonnegative factors $\beta K_\eta$ and cutoffs in the estimates.

Integrate the last term of (8) multiplied by $\zeta n$ once by parts in $\mathcal R$. Differentiating $n$ costs
$$
 Cw(\nu/r) H X Y
 \le \tfrac14\zeta\nu H X^2 + C(w/r)\nu Y^2.
$$
Differentiating $g$ costs
$$
 CwY/r^2\le C(w/r)\nu Y^2+C w/(r^3\nu).
$$
The first remainder integrates to $C\Lambda$ by (5) at the primed point, since $\beta,w,r,\nu$ are comparable at the pair and the kernel has mass one in either variable. The second costs $C\Lambda$ by (2) and $\int w/r\le C\Lambda$.

The part of the last term of (9) multiplied by $g$ is bounded by $Cw/(r^3\nu)$. For the part with weight $w$ use $\mathcal D(e\cdot\omega)=-2 e\cdot\omega$. One angular integration by parts costs
$$
 Cw r^{-2}|\partial_d m| X
 \le \tfrac14\zeta\nu H X^2+Cw/(r^3\nu).
$$
Both quarters are absorbed by (9). This avoids the nonuniform integral of $w/r^2$. In particular, the only logarithm comes from the radial integral of $w/r$.

### 8. Closing the integral inequality

All integrals in this step include the two base points. The source term costs $C(1+A_\eta(t))$ per unit time by (7). Differentiating the kernel in transport gives $(b'-b)\cdot\nabla K_\eta(y'-y)$, with
$$
 |b'-b|\le C\eta+CI_\eta .
$$
The smooth part costs $C(A_\eta(t)+\Lambda)$ by §4, since $\Phi\le |d|+1/r$ for scattering slots and the analogous floor is one otherwise. The same estimate applies to the regular part of (10).

For both strip errors it suffices, writing $J_\eta$ for the normalized indicator of the pair ball, to bound
$$
 \int_0^S\!\iint \beta w\,\eta^{-1}I_\eta J_\eta(y'-y)\Phi\,dy'\,dy\,dt
 \le C\Lambda
 \tag{11}
$$
with the outer cutoff understood. The floor contributes $C\Lambda$ because the normal width at each time is $O(\eta)$. For each sign on its own strip use
$$
 |F'-F|\le |F'-F_\sigma(t,p')|+
 |F_\sigma(t,p')-F_\sigma(t,p)|+|F_\sigma(t,p)-F|.
$$
The middle term is $O(\eta)$ on width $O(\eta)$. For the primed term transfer the weight to the primed point, enlarge the strip to width parameter $2\eta$ and integrate the kernel in the unprimed variable. Both remaining terms cost $O(\eta^2)$ by (6), exactly compensating the two inverse powers from the strip derivative and $d$. We have used the same radial comparator on both sides of each front.

The derivative of the inner cutoff costs $C\epsilon^{-2}\eta$ integrated in time since on $2\eta<r<3\eta$ we have $\Phi\le C/\eta$ and the momentum volume is $O(\eta^3)$. At the outer cutoff only the floor remains, costing a bounded amount. Spatial infinity gives no boundary term by dominated convergence at fixed scales, using boundedness and $\beta\in L^1$. This also explains why no decay assumption on the phase or on the Lipschitz part of the field is necessary.

Initially $A_\eta(0)\le C$. A normal translation crosses at most three interfaces in a union of intervals of total length at most $3\eta$, including the two remote cuts. Use boundedness there and bounded momentum derivatives elsewhere with $\int w\le C$. Thus the initial entropy costs $C\Lambda$. There are no moving jumps of the **prescribed drift** from the remote cuts under the field hypothesis. Any new such jumps would require their own estimate in place of (6). The lost part of $A_\eta$ at the terminal inner cutoff is at most $C\epsilon^{-2}\eta^2$ by the box. Since $\zeta\ge3w/4$, integration up to almost every time $t<S$ now gives
$$
 A_\eta(t)\le C\Lambda+C\epsilon^{-2}\eta+C\int_0^t A_\eta(\tau)\,d\tau.
$$
For fixed scales $A_\eta$ is measurable and bounded by the phase box times $C/\eta$. Gronwall yields $A_\eta(t)\le C_S(\Lambda+\epsilon^{-2}\eta)$. Take a common full-measure set of times for a countable sequence $\eta\downarrow0$ at **fixed** $\epsilon$. For any $0<|u|\le\epsilon$, chain $n=\lceil |u|/\eta\rceil$ steps of length $|u|/n$. Every intermediate base weight is comparable to the original one. The directional estimate in §4 gives a bound by $C n\eta A_\eta(t)$ and $n\eta\le |u|+\eta$. Passing to the limit proves (4) simultaneously for all such $u$. Use a countable intersection for the dyadic weights. There is no estimate here obtained by setting $\eta=\epsilon$ in the cutoff errors.

### 9. Probe and slice forms

On the same set of times, for every compact $C^1$ vector probe $\psi_i(y)$ with $|\psi_i|\le\beta w_i$,
$$
 \left|\sum_i\int F_i(t,y)\operatorname{div}_y\psi_i(y)\,dy\right|\le C\Lambda .
 \tag{12}
$$
Use (4) in the coordinate directions and move each difference quotient to the test by translation. The same reasoning works for momentum divergence with bounded measurable dependence on $z$, smooth compact momentum dependence and bounded derivatives. A particularly useful formulation uses a smooth compact unit-mass momentum mollifier $\rho_h$ supported in a ball of radius $h\le\epsilon$. Since $\int \nabla\rho_h=0$,
$$
 \sum_i\int\beta w_i|\nabla_p(\rho_h *_p F_i)(t,z,p)|\,dz\,dp
 \le C\Lambda\int |u|\,|\nabla\rho_h(u)|\,du\le C_\rho\Lambda .
 \tag{13}
$$
The last constant uses fixed-shape dilation. One can pair (13) directly with any multiplier bounded by $a(t)\beta(z)w_i(p)$ in magnitude and integrate in time for $a\in L^1$. This requires no disintegration. If an application has only an averaged field discrepancy it must still prove the corresponding multiplier bound or use the sliced form.

For the exact notation of (M9), take $h\downarrow0$ in (13). For almost every $z$ the mollifications converge in momentum $L^1$ by boundedness and compact support. The weighted variation of the slice is the supremum of pairings with the divergences of $w_i$ times smooth compact vector probes of norm at most one. One may use a countable dense family in $C^1$ on an exhaustion of balls, normalizing by the maximum of one and the sup norm. This gives measurability and lower semicontinuity directly by taking the supremum after passage to the limit for each test. Fatou yields the sliced estimate with $\beta$, hence on $|z|<2S+1$ since $\beta$ has a positive minimum there. This argument also supplies joint measurability in $(t,z)$ for the sliced quantity.

## Claims and evidence

* **Compiled Lean theorem.** For $r,\nu>0$ and $|\delta|\le C\nu/r$, `Mild.Column.Change.absorb` (on demand) bounds $|HXY\delta|+|\partial_d m\, XE/r^2|$ by $\nu H X^2/2+C^2\nu Y^2/r+E^2/(r^3\nu)$ for real $X,Y,E,d$. This is the scalar absorption used in §7.
* **Complete mathematical proof, conditional on the stated inputs.** Equations (4), (12), (13) and the mixed-rate sliced (M9) follow from (1)–(3), the phase and field hypotheses and the source bounds of §4.
* **Complete mathematical proof under the physical chart and window hypotheses.** The translation estimate (7) follows from the fixed smooth acceptance, product pushforward and chart derivative bounds, annular birth support and the gated scalar formulas in §4.

## Difficulty, barriers and readiness

The delicate scales are the independent convolution aspect ratio in §2, the two-point separation in §§4–8, and the final weight scale. The joint rotation preserves the separation exactly. Independent angular integration at the two points would differentiate the narrow kernel. The positive-rate proof uses both inequalities on the rate in (2). It does not give an inverse-square weighted estimate for arbitrary zero-rate slots, nor does it treat rates with an uncontrolled logarithmic derivative. It also requires Lipschitz driven fields and (3), rather than merely a weak initial trace.

The directional kernel estimate can be formalized independently of the scalar entropy calculation. The largest remaining formalization step is the annular weak calculus including the time trace and the two distinct convolution widths. A proof using (13) may bypass construction of the sliced variation measure.

## Outputs and next dependencies

This supplies a method for the variation input in N-471 §§5–7 on a line with the N-472 local law and the specified radial exterior sectors. It gives no existence theorem for the prescribed planar inputs, no new momentum stop for the spatial solution and no claim of a completed Maxwell or stellarator theorem. The goal and question statuses therefore remain unchanged.
