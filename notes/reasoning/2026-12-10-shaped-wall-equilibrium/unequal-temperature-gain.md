# How low can a charged-start pulse pressure go with three temperatures?

A 16 s D–T pulse with a 5 T reference field and heater/converter efficiency product at most 0.20 requires **more than 1176.83 Pa and a reference beta greater than 0.011830%** to export electrical energy under the accounting below. Independent Maxwellian D and T can each have a temperature anywhere in 1–100 keV, with any composition and any nonnegative electron pressure. The common-temperature exclusion at 0.4704% has a different scope. A neutral hot-minority example below exceeds its rate ceiling by more than a factor of 22.

## Relative temperature and empirical input

Write \(x=T_D\), \(y=T_T\) in keV, and \(e_J=1.602176634\,10^{-16}\) J per keV. For independent isotropic nonrelativistic ion Maxwellians with the same bulk velocity, each Cartesian component of their relative velocity is centered Gaussian with variance \(e_J(x/m_D+y/m_T)\). With reduced mass \(m_Dm_T/(m_D+m_T)\), the rate per D–T pair is the thermal reactivity \(R(z)\) at

\[
z=wx+(1-w)y,\qquad w=\frac{m_T}{m_D+m_T}.
\]

The weight on deuterium's temperature is the triton mass fraction. Common drift cancels. A relative directed beam velocity would give a different distribution. [Bellei et al., *Physics of Plasmas* 21 (2014), Eq. (10)](https://www2.psfc.mit.edu/research/hedp/Papers/Bellei_PoP-2014.pdf#page=8)

CODATA gives \(m_D=3.3435837768(10)\) and \(m_T=5.0073567512(16)\), both in \(10^{-27}\) kg. The explicit input intervals \([3.34358377,3.34358379]\) and \([5.00735674,5.00735677]\) enclose the recommended values and their respective quoted standard uncertainties. Rational interval arithmetic gives \(0.599615\le w\le q=0.599616\). The proof below assumes this outward-rounded weight bound. [CODATA 2022 recommended constants, p. 48](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf#page=48)

The project supplies 61 empirical upper and lower envelopes for \(R\), in m³/s, on the closed intervals \([1,2],\ldots,[59,60],[60,80],[80,100]\). Lean checks all subsequent comparisons against those rational values. The two high-temperature enclosures in the source table use sampled extrema plus margins. Their validity across each window is an input through the existing Bosch–Hale hypothesis. [Project reactivity windows](../../../PlasmaLean/Kernel/Fusion.lean) · [Bosch and Hale, *Nuclear Fusion* 32 (1992)](https://inis.iaea.org/records/4crxt-2ed10)

## Exact optimization using the windows

For \(1\le x,y\le100\) and \(1/2\le w\le q\), the smallest possible product \(xy\) at fixed \(z\), uniformly over this weight range, is

\[
M_q(z)=\max\left\{1+\frac{z-1}{q},\ \frac{100(z-100q)}{1-q}\right\}.
\]

For the first lower bound, \(z-1\le q[(x-1)+(y-1)]\le q(xy-1)\). For the second, expand
\[
100w+(1-w)xy/100-z=(100-x)(w-(1-w)y/100)\ge0.
\]
The left upper bound on \(z\) increases with \(w\). Both estimates are sharp at \(w=q\). For \(z\le1+99q\) take \(y=1,\ x=1+(z-1)/q\). Above the switch take \(x=100,\ y=(z-100q)/(1-q)\). Both choices are inside the temperature rectangle.

For a window \([a,b]\) with upper value \(U\), its contribution to the conservative supremum of \(R(z)/(xy)\) is \(U/M_q(a)\). The largest contribution comes from \([24,25]\), where \(U=5.712\,10^{-22}\). In fact the first lower bound on \(xy\) suffices to establish **all 61** upper comparisons. Lean checks \(qU\le K(a-1+q)\) for every row using the exact rational number

\[
K=\frac{5.712\,10^{-22}\,q}{23+q}
  =1.45129759399475\ldots\,10^{-23}
    \mathrm{m^3\,s^{-1}\,keV^{-2}}.
\]

Take \(z\) just above 24 keV, \(w=q\), \(y=1\) and \(x\) just above \(39.35788238\) keV to approach the optimizing ratio for this rectangular upper envelope. At the shared endpoint \(z=24\) the preceding window also applies. The coefficient describes the supremum allowed by these window upper bounds and the declared weight range. A tighter enclosure of the physical reactivity or a lower bound on electron pressure can improve it.

## From pointwise pressure to a pulse exclusion

Let \(d,r\) denote local number densities of D and T. The thermal pressure satisfies \(p\ge e_J(dx+ry)\) because all extra species pressures are nonnegative. AM–GM on the two ion pressure contributions gives
\[
4e_J^2 dr\,R(z) \le K e_J^2(2\sqrt{dx\,ry})^2
                 \le Kp^2 .
\]
The composition bound is sharp when \(dx=ry\) with negligible electron pressure. For a burn volume \(V\), duration \(\tau\), and total pressure bounded by \(p\) throughout this spacetime region, \(4e_J^2 E_{\rm fus}\le E_{\rm DT}V\tau Kp^2\), with \(E_{\rm DT}=17589 e_J\) per reaction. This counts the entire D–T fusion yield. The inequality applies to integrable profiles that vary over space and time provided the ion temperatures remain within the specified window.

At startup, charge \(3pV/2\) at the absorbed-energy level. For a uniform-pressure monatomic plasma this is the sum of the three thermal stocks even if the temperatures differ. For other histories the bound on energy charged at startup is a separate assumption. If \(\eta_h\,{\rm draw}\ge3pV/2\) and \({\rm gross}\le\eta_e E_{\rm fus}\), strictly positive net export requires
\[
6e_J^2 < \eta_h\eta_e E_{\rm DT}\tau Kp.
\]
This forces \(p>235.36\) Pa even with ideal conversion at \(\tau=16\) s. For \(\eta_h\eta_e\le0.20\) it forces \(p>1176.83\) Pa. At 5 T, \(25\beta=2\mu_0p\) and \(\mu_0\ge1.25663\,10^{-6}\) H/m give \(\beta>0.00011830\). On the N-238 marked core \(p\) can be its actual pressure plateau and \(V\) its operating volume if these assumptions hold. Any proposed credit from fusion outside the bounded spacetime region requires its own rate and energy budget.

## Counterexample to carrying over the common-temperature factor

Take independent, neutral, co-moving Maxwellians with temperatures \((T_D,T_T,T_e)=(41,1,0.5)\) keV and densities \((1,41,42)n_0\), \(n_0>0\). Then \(p=103e_J n_0\), \(z=1+40w\simeq24.9846\) keV, and the project's **lower** enclosure is \(R(z)\ge5.360\,10^{-22}\) m³/s. Dividing the actual normalized local production by the old ceiling gives
\[
\frac{16e_J^2\,41n_0^2R(z)}{1.46\,10^{-24}p^2}
\ge\frac{16\cdot41\cdot5.360\,10^{-22}}{1.46\,10^{-24}\cdot103^2}>22.70 .
\]

All three temperatures are positive and the densities are finite. This is an instantaneous Maxwellian rate comparison. Maintaining the large temperature separation through a pulse would require a model for collisional equilibration, energy supply and losses. Positive export remains a separate operating requirement.

The new module proves the mass and window bounds, the pressure inequality, the hot-minority counterexample, and the direct electrical-contract rejection. Its local coefficient supplies the existing spacetime integral theorem with its edge term set to zero. [Unequal-temperature Lean proof](../../../PlasmaLean/Design/UnequalTemperatureGain.lean) · [Pulse integration and charged-start lemmas](../../../PlasmaLean/Design/TiltedPulseGain.lean)
