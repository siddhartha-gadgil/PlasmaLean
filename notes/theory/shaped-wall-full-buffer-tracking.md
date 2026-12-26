# A fuel-free buffer tracks the actual nominal burn for the whole pulse

| Field | Value |
| --- | --- |
| ID | N-404 |
| Kind | Finite-time constructive kinetic control, relativistic pair comparison and certified reaction-rate enclosure |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-256 accepted microscopic response, N-258 homogeneous kinetic model, N-275 momentum- and energy-matched BGK law, N-285 operating point, N-297 core launch energy, N-386 inverse buffer control and N-395 finite burn window |
| Requires | The original radial 15 keV homogeneous reacting core with unit common relaxation, the selected D–T kernel with isotropic conditional CM emission, and the prepared homogeneous neutral D/e interior buffer of N-386. Both separated protected interiors use the prescribed harmonic guide and zero electric field. |
| Produces | A strictly increasing core pressure below 955137 Pa, finite nonnegative full-gate control of the unaltered interior buffer, and an upper bound on integrated relaxation exposure |
| Status | The kinetic and microscopic reductions are manuscript proofs, with a reproducible outward-rational age and energy enclosure. Lean verifies the relativistic comparisons, mixture-order lemma, positive slope and pressure reserve, and an inverse-control theorem with the actual time integral of the rate. |
| Last updated | 11 December 2026 |

**The N-386 fuel-free buffer can follow the actual reacting core for the entire 1.5-second operating interval.** The nominal core pressure increases throughout the gate and stays below **955137 Pa**. The unchanged buffer's thermal target exceeds **959000 Pa**, so even at the end it has more than **3863 Pa** of headroom. Its required total scattering exposure is below 4.83. This constructs two synchronized kinetic trajectories in separated homogeneous protected interiors. Their spatial transition, the measured material region and a whole-device equilibrium remain to be realized on the same solution. [Original buffer preparation and exact kinetic law](shaped-wall-synchronized-buffer.md) · [Lean control and bounds](../../PlasmaLean/Design/FullBufferTracking.lean)

## The actual pressure increases throughout the nominal gate

Use energy units of keV per original hot D–T pair, and write \(U\) for charged kinetic energy, \(D\) for the actual mass-shell defect \(K-p\cdot v/2\) summed over the four species, and \(D_M\) for the same defect evaluated in the common matched distributions. The pressure is \(p=(2/3)n_0 e_{\rm keV}(U-D)\), with \(n_0=5\times10^{19}\ {\rm m^{-3}}\). The unit BGK rate conserves energy and contributes \(D-D_M\) to the derivative of \(U-D\). N-258 gives mean net charged energy addition at least 3020 keV per birth. The newborn alpha's defect is at most 6.1 keV, and both removed parents have nonnegative defect. Hence
\[
 (U-D)'\ge (3020-6.1)b'+D-D_M.
\]
The earlier independent finite-time bound \(b<0.045\) ensures that every prior temperature is below 44 keV. At most two electrons each have matched defect below 7.62 keV, and each ion has matched defect below 0.005 keV. Thus \(D_M<15.4\). At unit rate this term has the numerical coefficient one per second in the displayed evolution. [Homogeneous energy and defect ledger](shaped-wall-coupled-collisional-burn.md) · [Prior finite burn window](shaped-wall-core-pressure-window.md)

Let \(g_s(t)\) be the probability mixture of the initial and all earlier thermal laws with BGK weights \(e^{-t}\) and \(e^{-(t-v)}\,dv\). N-258 proves \(f_s\le g_s\) for the actual normalized parent measure. There is also a lower comparison. At each parent momentum the instantaneous fusion loss frequency is at most \(0.09\ {\rm s^{-1}}\), by the N-380 microscopic ceiling and the other parent's count at most \(n_0\). The gain population at every prior time is at least \(1-b(t)\) times the full thermal population. Keeping the free survivors in the positive Duhamel integral gives \(f_s(t)\ge(1-b(t))e^{-0.09t}g_s(t)\). Independent incoming draws and the N-258 certified two-temperature clipped expectation give
\[
 b'\ge0.005(1.749)\big[0.955 e^{-0.135}\big]^2>0.0059\ {\rm s^{-1}} .
\]
Using \(e^{-0.135}\ge1-0.135\) already suffices. Consequently \(p'>12000\ {\rm Pa/s}\) everywhere on the nominal gate. This argument compares the actual pressure derivative, including relaxation of the newborn ash. [Positive microscopic response over distinct temperatures](shaped-wall-coupled-collisional-burn.md) · [Microscopic ceiling](shaped-wall-reacting-weak-wall-refill.md)

## Sharper energy deposited per birth and thermal feedback

In the two-body formulas put \(c=1\), \(M=m_D+m_T\), and \(W\) for the true total invariant energy. N-395's boost cancellation bounds the mean charged energy increment at a fixed incident pair by \(K_\alpha^*(W)-(W-M)\). The CM kinetic energy is
\[
 K_\alpha^*(W)=\frac{(W-m_\alpha)^2-m_n^2}{2W}.
\]
Subtracting its value at \(M\) gives \((W-M)[1-(m_\alpha^2-m_n^2)/(WM)]/2\le (W-M)/2\). Therefore the net deposition is bounded by \(K_\alpha^*(M)\), in particular by **3562 keV**. For the arithmetic in MeV use \(4684.53<M<4684.535,\ m_\alpha>3727.379,\ m_n>939.565\). The new bound uses the neutron's share of the energy of the selected parents. [CM cancellation](shaped-wall-core-pressure-window.md) · [CODATA masses](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48)

Write \(u_s(\theta)\) for the Jüttner mean kinetic energy. Its slope is at least \(3/2\). One proof writes \(u_s(\theta)/\theta\) as the mean of the dimensionless kinetic energy \(x\) with density proportional to \(x^{1/2}e^{-x}(1+yx)\sqrt{1+yx/2}\), \(y=\theta/m_s\). The logarithmic derivative in \(y\) is increasing in \(x\), so the derivative of the mean is a nonnegative covariance. Also \(u_s/\theta\ge3/2\) by the virial identity. Subtract the thermal energy ledger at the actual launch temperature; the count change adds at most \(b[u_D(15)+u_T(15)-u_\alpha(15)]<22.502b\) keV. This uses the heavy-ion thermal defect bound and \(u_\alpha(15)\ge22.5\). Since \(b<0.045\) and \(\theta\ge15\),
\[
 1.5(4-b)(\theta-15)\le(3562+22.502)b,\qquad \theta\le15+605b .
\]
For the terminal pressure we can also keep the original electron defect. Each actual electron distribution is a positive probability mixture of thermal draws at temperatures at least 15 keV. The thermal mean of its increasing defect \(K^2/[2(K+m_e)]\) is nondecreasing with temperature by covariance with \(K\). The two initial heavy-ion defects together are below 0.001 keV, and the exact initial half trace is 90 keV. Thus at every time
\[
 U-D\le90.001+3562 b .
\]

## A direct comparison for the entire microscopic response

The accepted cut limits each parent's quadratic momentum energy to 200 keV and restricts the true CM excess \(E_{\rm cm}=W-M\) to \((8,90)\) keV. With proper velocities \(\boldsymbol u_s=\boldsymbol p_s/m_s\) in units of \(c\), let \(\gamma_s=\sqrt{1+|\boldsymbol u_s|^2}\) and put \(E=\mu |\boldsymbol u_D-\boldsymbol u_T|^2/2\), \(\mu=m_Dm_T/M\). The exact identity
\[
 2(\gamma_D\gamma_T-1-\boldsymbol u_D\cdot\boldsymbol u_T)
 =|\boldsymbol u_D-\boldsymbol u_T|^2-(\gamma_D-\gamma_T)^2
\]
gives \(W^2-M^2=2ME(1-\eta)\), where \(0\le\eta\le0.015^2\) on the accepted support. Indeed the gradient of \(\sqrt{1+|u|^2}\) has norm at most 0.015 throughout the convex proper-velocity ball containing the accepted draws. The factorization by \(W+M\) now gives
\[
 0.99976E\le E_{\rm cm}\le E,\qquad
 \frac{1-0.015^2}{1+90/(2\cdot 4680000)}>0.99976 .
\]
Here the upper 90 keV bound is that of the **accepted CM excess**. Independently \(v_{\rm M}\le|\boldsymbol v_D-\boldsymbol v_T|\le|\boldsymbol u_D-\boldsymbol u_T|\) in units of \(c\). The final map \(u\mapsto u/\sqrt{1+|u|^2}\) has both radial and transverse differential eigenvalues at most one. Hence we may bound the complete microscopic response by panels on \(8\le E\le90/0.99976\), using the positive N-256 Bosch–Hale numerator, signed denominator, and untruncated upper response. [Microscopic cross section](https://inis.iaea.org/records/4crxt-2ed10) · [Selected channel and rational fit implementation](shaped-wall-collisional-thermal-burn.md)

As in N-395, each normalized Jüttner parent at \(\theta\ge15\) is bounded on the accepted support by 1.001 times its Gaussian in momentum at the same temperature. The product of independent Gaussians makes \(E\) exactly Maxwell-distributed at \(T=(m_T\theta_D+m_D\theta_T)/M\). For source labels \(i,j\ge15\) giving upper temperatures in keV, the effective temperature satisfies \(15\le T\le15+0.601(i-15)+0.401(j-15)\). There is no assumption of equal temperatures of the two parents. The checker uses a nondecreasing upper table for the integrated response on this interval. Energies and temperatures have width \(1/32\) keV. On an energy panel \([a,h]\) and a temperature cell \([L,H]\), the Maxwell density is bounded by \(1.1284\sqrt{h/L}\exp(-a/H)/L\), since \(2/\sqrt\pi<1.1284\). The table takes the running maximum over temperature cells, including the point \(T=15\). All numerical steps below round upward.

## A validated thermal-age comparison

Divide the gate into 640 steps of width \(\Delta=1.5/640\) s. At a step start with certified upper burned fraction \(B\), **every** new thermal draw in that step has temperature at most \(15+605(B+0.0341\Delta)\). The extra term uses N-395's unconditional same-gate rate ceiling \(b'\le0.005(6.82)=0.0341\ {\rm s^{-1}}\). Round the new temperature upward to the next grid value \(H\). The upper labels are nondecreasing.

The actual full parent envelope \(g_s\) at elapsed time \(v\) of this step keeps probability \(e^{-v}\) on the previous history and puts the remainder on thermal draws from the current step. An ordered coupling replaces any current draw by \(H\), and replaces the old-history retention by the smaller \(1-\Delta\le e^{-v}\). The extra replacements remove a label no greater than \(H\) and increase every increasing function of the pair of labels, with independent replacement coins for D and T. Induction yields a discrete probability law of upper labels, common to the two parent marginals. This comparison uses monotonicity of the **upper table** by its construction; the physical Bosch–Hale reactivity may have a maximum. Dropping depletion through \(f_s\le g_s\) is conservative.

Writing \(q=1-\Delta\), \(w_i\) for the older label probabilities, \(R(i,j)\) for the increasing table and \(S\) for the previous integrated pair upper bound, the next pair bound is
\[
 q^2 S+q\Delta\sum_i w_i\big[R(i,H)+R(H,i)\big]+\Delta^2R(H,H).
\]
The new weights are \(q w_i\) and \(\Delta\). This upper bounds the full rate at **every** time in the step. Multiplication by \(0.005\Delta\) bounds its burn increment by integration. The checker rounds all stored weights, pair bounds and increments upward by integer arithmetic at scale \(10^{12}\). The rounded weights need no renormalization; every occurrence is in a sum with nonnegative coefficients. No kinetic differential equation is inferred from sampled time values. The printed bound at the end is
\[
 b(1.5)\le0.024942126161,\qquad
 p(t)\le(2/3)n_0 e_{\rm keV}[90.001+3562(0.024942126161)]<955137\ {\rm Pa}.
\]

## A finite rate throughout the actual gate

Let \(p_*=480652.9902\) Pa, \(h(t)\) the nominal hot-core pressure and \(P>959000\) Pa the fixed thermal target of the unaltered N-386 D/e buffer. Use the time-dependent common buffer relaxation
\[
 \nu_{\rm buf}(t)=\frac{h'(t)}{P-h(t)},\qquad
 \int_0^t\nu_{\rm buf}(s)\,ds=\log\!\frac{P-p_*}{P-h(t)} .
\]
The positive pressure derivative and uniform pressure reserve make this a finite nonnegative continuous rate. At the nominal unit core rate the homogeneous kinetic ODE with its bounded, smoothly accepted binary source has continuous moment derivatives. Its pressure curve may be extended with endpoint tangents when taking two-sided scalar derivatives in Lean. Substituting the integral in the exact buffer Duhamel solution gives \(p_{\rm buf}(t)=h(t)\) throughout the closed gate. Because the exposure bound is decreasing in \(P\) and increasing in \(h(t)\), it is less than \(\log[(959000-p_*)/(959000-955137)]<4.83\). There is no external collision heat in the homogeneous buffer. Each species in both protected radial interiors has zero signed particle and thermal-energy flux through interior control surfaces, since its velocity and its energy-weighted velocity are odd in momentum. Both interiors also have zero total charge current. If the controlled D/e buffer reaches the measured material at its unchanged counts, the core pressure above 637000 Pa near the end of the gate forces at least one of its two raw pressure temperatures above 132 eV; the two 100 eV maxima sum to only 482255.17 Pa. The spatial transition and a physically transported material population must therefore accommodate the matched pressure with different local readouts. [Inverse kinetic control and material distinction](shaped-wall-synchronized-buffer.md) · [Full-gate theorem with an integrated rate](../../PlasmaLean/Design/FullBufferTracking.lean)

## Reproducing the exact enclosure

Run from the project root. Integer square roots, a truncated positive exponential series, a rational upper base for the thermal exponential, and upward integer division suffice. The accumulated upper bound on the last step's source temperature is \(964/32\) keV.

```python
from fractions import Fraction as F
from math import isqrt
import sys
sys.path.insert(0, "notes/reasoning/2026-12-10-shaped-wall-equilibrium/computations")
from collisional_thermal_burn import exp_minus_upper, floor_at
from narrow_burn_clock import KEV, BG, sqrt_floor

S, grid, steps = 10**12, 32, 640
def up(n, d):
    return (n+d-1)//d
def fixed(x):
    return up(x.numerator*S, x.denominator)
panels = []
for j in range(8*grid, (90*grid*100000 + 99976-1)//99976):
    lo, hi = F(j,grid), F(j+1,grid)
    a, b = F(".99976")*lo, hi
    num = 69270 + 745400000*b + 2050000*b*b + 52002*b**3
    den = 1 + F("63.8")*a - F(".995")*b*b + F(".00006981")*a**3 + F(".0001728")*a**4
    assert den > 0
    root = sqrt_floor(b, 10**6) + F(1,10**6)
    barn = num*exp_minus_upper(floor_at(BG/root,10**6))/(1000*a*den)
    speed = (sqrt_floor(2*KEV*b/F("2.001e-27"),10**3)+F(".001"))/10**6
    panels.append(fixed(F("1.001")**2*F("1.1284")*barn*speed/grid))

# Table index is the maximum source temperature in units of 1/grid keV.
rates = {}
for H in range(15*grid, 32*grid+1):
    L = max(15*grid,H-1)
    x = F(1,H)
    decay = fixed(1/(1+x+x*x/2+x**3/6))
    power = S
    for j in range(8*grid):
        power = up(power*decay,S)
    total = 0
    for j,k in enumerate(panels,8*grid):
        root = 1+isqrt((S*S*(j+1))//L)
        total += up(k*root*power*grid, S*S*L)
        power = up(power*decay,S)
    rates[H] = max(total,rates.get(H-1,0))

den, fresh = 2*steps, 3
old = den-fresh
temps, weights = [15*grid], [S]
burn, pair = 0, rates[15*grid]
def rate(i,j):
    # Deviations from launch allow simultaneous upper mass fractions.
    key = 15*grid + up(601*(i-15*grid)+401*(j-15*grid),1000)
    return rates[key]
for step in range(steps):
    trial = F(burn,S)+F(fresh,den)*F(".0341")
    new = 15*grid + up(605*grid*trial.numerator,trial.denominator)
    mixed = sum(w*(rate(i,new)+rate(new,i)) for i,w in zip(temps,weights))
    pair = up(old*old*pair*S+old*fresh*mixed+fresh*fresh*rate(new,new)*S,den*den*S)
    burn += up(fresh*pair,200*den)
    weights = [up(old*w,den) for w in weights]+[up(fresh*S,den)]
    temps.append(new)
print("burn numerator",burn,"over",S,"last upper temperature",new,"over",grid)
assert burn == 24942126161 and new == 964
assert (F("90.001")+3562*F(burn,S))*F(2,3)*5*10**19*KEV < 955137

```
