# Antipodal fuel symmetry and outward tritium transport on every burn prefix

| Field | Value |
|---|---|
| ID | N-282 |
| Kind | Relativistic kinetic symmetry obstruction and signed particle-transport result |
| Addresses | G-2, G-4, G-8, Q-39 |
| Depends on | N-220, N-258, N-275, N-279 |
| Dependency requirement | Smooth finite-pulse Vlasov evolution, the stated Jüttner launch with full momentum tails, bounded Lorentz force on the interior corridor, and local tritium balance |
| Produces | Quantitative frozen-field parity obstruction, exact outer tritium support radius on the two causal launches, strictly positive time-integrated outward tritium flux and a first-order launch diagnostic |
| Status | Manuscript support propagation and application to the shaped vessel. Lean verifies the parity differential, both characteristic estimates, signed residual, attenuation, launch slope and cumulative flux identities. |
| Last updated | 10 December 2026 |

On either the dilute-edge or isobaric launch, **every positive burn prefix transports a strictly positive net tritium inventory outward through the outer boundary of its initial spatial support**. The supremum of occupied minor radii advances by exactly \(ct\) in the ideal continuum model, although every individual massive triton travels below \(c\). The edge stays tritium-free, and signed kinetic flux in the protected homogeneous core stays zero. The result gives no prescribed minimum transported fraction. A second obstruction shows why a sustained antipodally even momentum distribution with an even source cannot connect positive hot fuel to an empty cold region in this vessel. [Causal kinetic construction](shaped-wall-causal-burn.md) · [Pressure-matched launch](shaped-wall-isobaric-causal-burn.md) · [Compiled transport estimates](../../PlasmaLean/Theory/Kinetic/EvenFuelTransport.lean)

## Actual particles and the extent of the fuel

Use the N-275 physical clock and its sufficiently large accepted dilation. Write \(d(x)\) for distance to the central circle and \(r_* = \ell\sup\{r:w(r)>0\}\) for the initial outer tritium radius in metres. The cutoff equals one through 0.70 and zero from 0.75 onwards. It need not be monotone in between. The beginning and end of each interval below satisfy \(0\le t_1<t_2\le6.2\,\mathrm s\) and \(ct_2<0.05\ell\). Define the number density, number flux and local reaction sink by
\[
 n_T=\int f_T\,d^3p,\qquad \Gamma_T=\int v(p)f_T\,d^3p,\qquad
 \partial_t n_T+\nabla\cdot\Gamma_T=-R_{DT}\le0.
\]
The tritium BGK term preserves local species number. On a real relativistic characteristic the source is a nonnegative gain minus a bounded nonnegative coefficient times \(f_T\). Thus positive initial density survives to any stated finite time on that characteristic. This uses neither antipodal symmetry nor creation of fuel by a collision. The Jüttner launch is positive at every finite momentum wherever \(w>0\). The 200 keV cutoff applies only to selected **reaction events**. [Burn law and acceptance](shaped-wall-coupled-collisional-burn.md)

Here is the characteristic estimate, used twice below. Let \(a=mc\), \(D(p)=\sqrt{a^2+|p|^2}\) and \(v(p)=cp/D(p)\). The reverse triangle inequality in augmented momentum gives \(|D(p)-D(p_0)|\le|p-p_0|\). Multiplying the velocity difference by \(D(p_0)\), adding and subtracting \(cp\), and using \(|p|/D(p)\le1\) gives
\[
 |v(p)-v(p_0)|\le \frac{2c}{D(p_0)}|p-p_0|.
\]
On any segment \(\dot X=v(P),\ |\dot P|\le F\) one therefore has
\[
 |X(s)-X(0)-s v(P(0))|\le cFs^2/D(P(0)).
\]
The coefficient includes integration of the linear impulse bound \(|P(s)-P(0)|\le Fs\). For initial momentum \(P(0)=P_0e\), \(P_0>0\), \(|e|=1\), the distance to \(X(0)+cse\) is at most \(cs(Fs+mc)/P_0\), since \(0\le D(P_0e)-P_0\le mc\). On true characteristics one can take \(F=|q|\sup(|E|+c|B|)\) over the compact spacetime corridor. For backward shooting at a terminal physical time \(t\), use \(X(s)=X_{\rm phys}(t-s)\), \(P(s)=-P_{\rm phys}(t-s)\). This gives the same velocity and force-norm estimates with the shooting direction reversed. [Relativistic Vlasov–Maxwell equations and physical characteristic convention, Luk and Strain, equations (1)–(6)](https://arxiv.org/pdf/1406.0169#page=2)

The number balance bounds the occupied region from outside. On the moving domain \(d>r_*+ct\), the derivative of total tritium stock is bounded above by the surface integral of \(\Gamma_T\cdot\nabla d-cn_T\) at its inner face. The reaction contributes a loss, the stationary wall has zero tritium flux, and \(|\Gamma_T|\le cn_T\). The initially empty exterior thus stays empty. The distance tubes in this calculation are smooth, lie below \(0.80\ell\), and are disjoint from the vessel wall.

To prove the reverse bound, choose an occupied radius \(r<r_*\) arbitrarily close to \(r_*\), on a vertical meridian, and a point \(x_r\) at that radius above the central circle. There is an open ball about \(x_r\) on which \(w>0\). At fixed \(t>0\) shoot backward from \(x_r+ct e_z\) with terminal physical momentum \(P_0 e_z\). The preceding estimate puts the time-zero position within \(ct(Ft+mc)/P_0\) of \(x_r\). Choose the finite \(P_0\) so that this error fits inside its initial occupied ball. Local existence holds up to the first possible exit of a fixed closed tube about the chord. The uniform prefix estimate rules out that exit with a strictly smaller error, and bounded momentum change prevents finite-time ODE blowup. Positive kinetic density at the time-zero foot therefore gives positive kinetic density at the terminal point. Smoothness gives an open set in terminal position and momentum with positive density. The same conclusion follows from an open set of forward trajectories by continuous dependence and uniqueness of the flow. In particular
\[
 \sup\{d(x):n_T(t,x)>0\}=r_*+ct .
\]
This is a statement about exact support. Input positions approach \(r_*\) from within their open support, and a sequence of finite momenta approaches the limiting speed. No particle crosses the outer light front.

For each \(t_1<t_2\) fix the **stationary** torus \(d=b\), with \(b=r_*+ct_1\), and define \(M_b(t)=\int_{d>b} n_T(t,x)dx\), \(J_b(t)=\int_{d=b}\Gamma_T\cdot\nabla d\,dA\). The wall contributes zero and the normal points toward increasing minor radius. Stock is initially zero on this exterior at \(t_1\), and strictly positive at \(t_2\) by the open terminal set. Integrating continuity gives
\[
 \int_{t_1}^{t_2} J_b(t)dt
 =M_b(t_2)+\int_{t_1}^{t_2}\!\int_{d>b}R_{DT}\,dx\,dt>0 .
\]
Setting \(t_1=0\) gives the stated result across the initial support boundary on **every** prefix. Taking other \(t_1\) rules out identically zero tritium number flux or an everywhere even tritium law over any open burn interval, independent of the other species' parity. Somewhere in the advancing transition the local density also increases between the two times despite the nonpositive local reaction source.

For a specified lower bound one must supply a populated block of initial position and momentum, a force bound, and a loss bound. For example choose a small spatial ball \(U\) with \(w\ge w_{\min}>0\) just inside \(r_*\) and a finite high outward momentum cone \(C\) whose complete flight estimates place \(U\times C\) beyond \(r_*\) at \(t\). If its multiplicative loss is at most \(\Lambda\), its surviving exterior number is at least \(e^{-\Lambda t}n_0w_{\min}|U|\int_C M_{T,15}(p)\,d^3p\). The Lorentz flow preserves phase volume since \(v=\nabla_p K\) and \(\mathrm{div}_p(v\times B)=0\). An arbitrarily flat cutoff and a very small thermal tail can make this certificate negligible. Finite momentum support changes the propagation question. A finite particle ensemble need not populate the selected tail.

## What sustained evenness alone would require

There is also an obstruction for a general smooth source with a specified odd part. Write \(f_e(t,x,p)=[f(t,x,p)+f(t,x,-p)]/2\) and \(f_o=f-f_e\), and use the same convention for \(S_o\). In the laboratory kinetic equation set
\[
 D_E=v\cdot\nabla_x+qE\cdot\nabla_p,\qquad L_B=q(v\times B)\cdot\nabla_p .
\]
The operator \(D_E\) interchanges even and odd functions. The operator \(L_B\) preserves their parity, since both \(v\) and the momentum derivative reverse sign. Subtract the conjugate kinetic equation to get the exact identity
\[
 D_E f_e=S_o-\partial_t f_o-L_Bf_o .
\]
If \(f\) and \(S\) are even throughout an interval, its spatial phase density is constant along \(X'=v(P),\ P'=qE(t_0,X)\) at each interior physical time \(t_0\). The time is held fixed for the entire auxiliary curve. The electric field can have nonzero curl, and this argument never assumes electrostatic potential conservation. The physical magnetic field has canceled in the odd projection. Evenness at just one instant permits an odd time derivative there.

Let a straight hot-to-cold chord have length \(L\), unit direction \(e\), an interior tube of radius \(\rho\), and an empty open ball of radius \(\rho\) at its cold endpoint. Suppose the hot end has a positive even density at \(P_0 e'\) for some \(P_0>0\) with \(|e'-e|\le\delta\). Put \(D_0=\sqrt{(mc)^2+P_0^2}\) and \(S=L D_0/(cP_0)\), the actual unaccelerated relativistic travel parameter. If \(|qE(t_0,x)|\le F\) on the tube and
\[
 L\delta+\frac{F L^2 D_0}{cP_0^2}<\rho ,
\]
the auxiliary curve stays in the tube by the prefix estimate and reaches the empty endpoint ball. Use a local Lipschitz field, or the smooth field available here, for existence and continuation. Along that curve there is an interior parameter value at which
\[
 (S_o-\partial_t f_o-L_B f_o)(t_0,X,P)=-f_e(t_0,X(0),P(0))/S<0 .
\]
This is the one-dimensional mean-value theorem with orientation from hot to cold. The estimate is signed and uses the value at one launch momentum. For bounded momentum support the same test works if a populated cone passes the displayed threshold. At \(E=0\) any positive momentum aimed down the chord works. Neither a finite cutoff below threshold nor an unbounded force yields an exclusion by this argument.

For N-275/N-279 take \(d=0.60\ell\) and \(0.85\ell\) on the same outward vertical meridian, \(L=0.25\ell\), \(\rho=0.04\ell=0.16L\). The corridor fits inside the actual shaped wall. The hot tritium Jüttner contribution survives at arbitrarily large momentum and the target ball is tritium-free. Taking \(P_0\ge mc\), \(20 F L\le cP_0\) and \(\delta\le0.08\) suffices, since \(D_0<1.5P_0\). In the hot and cold protected regions themselves \(D_E f_e=0\), so the signed residual is attained between them. Joint evenness of the charged populations gives zero matched drift in the common BGK target. Even deuterons and tritons give an even tritium loss by simultaneous reversal of the two incident momenta. Hence joint sustained evenness is impossible. Tritium evenness alone does not imply its source is even for arbitrary partners. The real-trajectory inventory argument above also covers that case.

## The first nonzero current at passive launch

At either actual launch \(E=0\) and \(f_T=n_0w(d/\ell)M_{T,15}(p)\). The magnetic term vanishes on this radial momentum law and the initial tritium source is even. The physical odd time derivative is exactly
\[
 \partial_t f_{T,o}(0,x,p)=-n_0 M_{T,15}(p)\,v(p)\cdot\nabla_x w(d/\ell).
\]
On a straight outward meridian the taper falls from one to zero over \(0.05\ell\), so there is a single intermediate position at which its outward derivative is \(-20/\ell\). For every outward radial momentum there, the odd time derivative is positive and equals \(20 n_0 M_{T,15}(p)|v(p)|/\ell\). Integrating over directions gives the signed number-current derivative
\[
 \partial_t\Gamma_T(0,x)=-\frac{n_0}{3}\langle |v|^2\rangle_{T,15}\,\nabla_x w(d/\ell).
\]
Thermal tails and the finite source bounds justify differentiation under the integral. This diagnoses an initially vanishing signed current that immediately points outward in part of the transition. It leaves the exact protected-core flux, cold wall trace and measured closed-pulse gain of the original constructions intact. A pulse requirement with a strictly positive allowed particle-loss budget needs a magnitude comparison on the specified surface. These support and sign results alone settle only the zero-transport version of that test. [Operational finite-pulse contract](../formalization/00-model-contracts.md)
