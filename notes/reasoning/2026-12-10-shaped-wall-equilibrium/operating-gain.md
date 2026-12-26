# How short can a close-wall absorbed-gain pulse be?

At a common temperature of \(10\ {\rm keV}\) and pressure at most \(320.4353268\ {\rm kPa}\), a flat top with absorbed scientific gain ten needs **more than 5.94 seconds** if its startup account includes the stored thermal energy of the initial plasma. A 1 m close-wall core obeying a 4 MA total toroidal current cap instead needs **more than 29.91 seconds**, even if its density can be reduced to meet the cap. The bounds favor the device by allowing zero external sustaining power. [Checked gain bounds](../../../PlasmaLean/Design/ShapedWallPulse.lean)

## Combining pressure, power and pulse accounting

Take the project's spatially uniform thermal D–T mixture, electron density \(n_e>0\), volume \(V>0\), fuel fraction \(f=(n_D+n_T)/n_e\) with equal D and T densities, total ion ratio \(r=n_{\rm ions}/n_e\), and common temperature energy \(\theta=k_BT\) in joules. At the temperature supplied in keV to the empirical reactivity, write \(S=\langle\sigma v\rangle\) in \({\rm m^3\,s^{-1}}\). The checked model gives
\[
 p=n_e(1+r)\theta,\qquad W=\tfrac32pV,\qquad
 P_f=\tfrac14 E_{\rm DT}(fn_e)^2 S V,\qquad E_{\rm DT}=17.589\ {\rm MeV}.
\]
Quasineutral composition implies \(f\le1\) and \(f\le r\), hence \(2f\le1+r\). Consequently \(16\theta^2 P_f\le E_{\rm DT}S p^2V\), with equality for pure equimolar D–T. If a pulse meets absorbed gain \(Q>0\) over duration \(\tau\), its constant fusion power times \(\tau\) pays for \(Q\) times the sum of charged startup energy and absorbed sustaining energy. Assume charged startup energy is at least \(W\), sustaining power is nonnegative, and actual fusion power is at most \(P_f\). It follows that
\[
 24\theta^2Q\le E_{\rm DT}S p\tau.
\]
There is no volume factor left. On the close-wall branch with vacuum at the edge the supplied current and pressure data give \(32\pi^2a^2p=\mu_0I^2\). Therefore this branch also requires
\[
 768\pi^2 a^2\theta^2 Q \le \mu_0 I^2 E_{\rm DT} S\tau .
\]
A strict reverse inequality rules out the stated gain. Here \(I\) includes the interface sheet, and \(a\) is the reference plasma-interface radius. The pressure used in the kinetic model must equal that branch's actual pressure. [Physical composition and fusion power](../../../PlasmaLean/Kernel/Fusion.lean) · [Flat-top absorbed-gain account](../../../PlasmaLean/Theory/Contract/PulseGain.lean) · [Branch pressure-current identity](../../../PlasmaLean/Theory/Stability/ConductingWallKink.lean)

## Numerical operating points

With \(n_D=n_T=n_e/2,\ n_e=10^{20}\ {\rm m^{-3}}\), \(T=10\ {\rm keV}\), the thermal energy density is \(0.480653\ {\rm MJ\,m^{-3}}\). The project's closed empirical \(9\text{–}10\ {\rm keV}\) Bosch–Hale window gives \(S(10)\le1.148\,10^{-22}\ {\rm m^3\,s^{-1}}\). The upper fusion-power density is then \(0.808786\ {\rm MW\,m^{-3}}\). Repaying ten times the stored energy takes at least \(5.942897\ldots\ {\rm s}\) at that upper power. This density and pressure at radius 1 m require \(8.974\ {\rm MA}\), which exceeds the illustrative 4 MA cap. [Reference plasma and current](thermal-window.md) · [Bosch–Hale fit](https://inis.iaea.org/records/4crxt-2ed10)

For the **separate** 4 MA case at the same radius and temperature, \(p\le\mu_0(4\,10^6)^2/(32\pi^2)\simeq63.662\ {\rm kPa}\). Pure fuel at that upper pressure has only \(1.99\,10^{19}\ {\rm m^{-3}}\) electrons. Using the same conservative upper reactivity gives \(29.9129\ldots\ {\rm s}\) as the gain-ten minimum at the nominal permeability. The Lean corollary rounds downward to \(29.91\ {\rm s}\), permits \(\mu_0\le1.256638\,10^{-6}\ {\rm H\,m^{-1}}\), and derives the bound directly from the period and pressure conditions. The empirical reactivity enclosure is a declared input to both numerical results. [Current-cap theorem](../../../PlasmaLean/Design/ShapedWallPulse.lean)

Neither lower duration is a predicted achievable pulse. Fuel replacement, alpha deposition and transport losses have not been used to reduce fusion power or charge sustaining energy. Positive sustaining input or startup losses can increase the required duration. A preheated pulse whose stated gain convention assigns less than \(W\) to startup falls outside these hypotheses. For an electrical export target, an integrated cycle ledger is also needed.
