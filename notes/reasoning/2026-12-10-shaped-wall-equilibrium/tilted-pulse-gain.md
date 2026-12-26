# A finite-pressure threshold for net output on the N-238 core

For the N-238 5 T reference guide, **a 16 s pulse with \(\beta_{\rm ref}\le 0.4704\%\) cannot deliver positive net electricity** in the following thermal model. All burning D–T is charged to the same core, its local common Maxwellian ion/electron temperature can vary between 1 and 100 keV, startup is charged at least the full initial thermal stock, and the product of heating and electrical-conversion efficiencies is at most \(0.20\). Fueling and transport may vary throughout the pulse. Even at unit efficiency the dimensional pressure must exceed \(9.35853\) kPa. These necessary conditions hold for either stable or unstable magnetic branches on this core. [Verified inequalities](../../../PlasmaLean/Design/TiltedPulseGain.lean)

The geometry fixes the core inside the outer marked torus and a uniform equilibrium pressure \(p\) there, with zero exterior pressure. The small-jump theorem supplies all sufficiently small prescribed \(p>0\) at fixed seed, along with ideal stability for its chosen tilt and close liner. The threshold up to which that theorem holds has no numerical lower bound. Its overlap with an operating pressure large enough for electric gain is open. The 16 s collisionless launch result motivates the common time and geometry; retention alone supplies neither a reacting Maxwellian history nor its pressure. The following deductions require scalar pressure to remain at most \(p\) during burn, and an initial thermal stock of at least \(3pV/2\), where \(V\) is this same plasma volume. [N-238 construction and launch ensemble](../../theory/shaped-wall-tilted-sheet.md)

## A space-time fusion ceiling

Let \(d=n_D\), \(r=n_T\), and \(T\) denote the numerical temperature in keV. Write \(e=1.602176634\times10^{-16}\ {\rm J/keV}\), \(E_f=17589e\ {\rm J}\), \(n=d+r\). Quasineutrality with a thermal electron population and singly charged fuel gives \(2neT\le p\), allowing impurities. Also \(4dr\le n^2\). The project's 61 Bosch–Hale windows cover the entire closed interval \([1,100]\). On each window \([a,b]\) the supplied upper reactivity \(u\) satisfies \(u\le CT^2\) because \(u\le Ca^2\), with \(C=1.46\times10^{-24}\ {\rm m^3\,s^{-1}\,keV^{-2}}\). Lean checks all 61 rational comparisons, their coverage and the \(100\) keV endpoint. The empirical enclosures themselves remain supplied data. This allows the local reactivity and the fuel densities to vary through the entire duration. [Bosch and Hale, measured-data parametrization](https://inis.iaea.org/records/4crxt-2ed10) · [Project fit data](../../../PlasmaLean/Kernel/Fusion.lean)

A finite cold-edge density cap can also be used. Supply
\[
   \langle\sigma v\rangle(T,x,s)\le C T^2+L(x,s)T,\qquad
   n(x,s)\le N(x,s),\qquad L\ge0,\qquad
   W\ge \frac{1}{V\tau}\int L N\,dV\,ds .
\]
On the covered band \(L=0\). Elsewhere \(L\) must come from a separate validated rate envelope or stated model assumption. If the cold fuel occupies fraction at most \(f\) of the space-time volume, \(L\le L_c\) and \(N\le N_c\) there, \(W=fL_cN_c\) is valid. These inputs give the pointwise inequality and its physical space-time integral
\[
 \begin{split}
  16e^2dr\langle\sigma v\rangle&\le Cp^2+2epLN,\\
  16e^2 E_{\rm fusion}&\le E_f V\tau\big(Cp^2+2epW\big).
 \end{split}
\]
For the cold term use \(4e^2 n^2 L T=(2enT)(2e n L)\le 2epNL\). A numerical density cap by itself gives no bound on the low-temperature reactivity-to-temperature ratio. The covered-band result includes an empty edge without any temperature prescription there, since its local reaction rate is zero. Separate species temperatures, hot tails and beam-target reactions need separate rate and pressure bounds. [Local and integrated comparisons](../../../PlasmaLean/Design/TiltedPulseGain.lean)

## Which operating claims fail

Let gross electricity credit at most \(\eta_e E_{\rm fusion}\) and cycle electricity drawn be at least \(3pV/(2\eta_h)\). Thus the accounting does not credit externally supplied heat as generated output. The convention can include auxiliary electricity, heating losses, blanket and conversion losses through the effective coefficients; extra nuclear blanket multiplication would require a suitably enlarged credit coefficient. With \(\eta_h>0\), positive export requires
\[
  24e^2 < \eta_h\eta_e E_f\tau(Cp+2eW).
\]
Likewise an absorbed-plasma gain target \(Q\), with actual startup and nonnegative sustaining energy billed, requires \(24e^2Q\le E_f\tau(Cp+2eW)\). The physical core volume cancels exactly. A criterion confined to production in one area may be applied to a global cycle only when it covers all credited production, including ramps. A pulse returning pre-existing unbilled thermal inventory uses a different startup ledger. [Gain and electric accounting definitions](https://arxiv.org/abs/2105.10954) · [Project pulse objectives](../../../PlasmaLean/Theory/Contract/PulseGain.lean)

At \(W=0\), \(\tau=16\ {\rm s}\), and \(\eta_h\eta_e\le0.20\), positive export gives \(p>46.79265\) kPa. With \(B_{\rm ref}=5\,{\rm T}\) and \(\mu_0\ge1.25663\times10^{-6}\ {\rm H/m}\) this implies \(\beta_{\rm ref}=2\mu_0p/B_{\rm ref}^2>0.004704\). The result allows the local temperature to optimize reactivity anywhere in the declared band. If every burning zone instead stays at exactly 10 keV, the smaller bound \(C=1.148\times10^{-24}\) gives \(p>59.50\) kPa at the same efficiencies and duration. That last value is a rescaling of the existing uniform-temperature analysis. The space-time result and cold-edge allowance address its profile restriction. For an illustration conditional on a supplied sub-keV rate bound, five percent of space-time volume with \(L_c=7\times10^{-27}\ {\rm m^3\,s^{-1}\,keV^{-1}}\) and \(N_c=10^{21}\ {\rm m^{-3}}\) reduces the stated pressure floor by at most \(2eW/C=76.82\) Pa. [Previous 10 keV flat-top bound](operating-gain.md)

There is a further same-candidate consequence **if ideal stability is also required**. In the small-shaping, small-pressure regime where the marked-interface current cone applies, stability requires \(|I_{\rm tor}|>(\ell_0/B_0)p\). At \(\ell_0=4\ {\rm m}\) and \(B_0=5\ {\rm T}\), a stable 16 s positive-export state in the covered band at efficiency product at most \(0.20\) must therefore enclose **more than \(37.43412\) kA** at the sheet's vacuum-side meridian. This is a necessary joint lower bound, distinct from the larger sufficient current range used to construct the tilted state. Neither arbitrarily many cells nor a larger heated volume evades it under the same startup and pressure assumptions. An increased drive amplitude at fixed beta changes the dimensional pressure through \(B_{\rm ref}^2\) and changes the stated 5 T operating point. [Instability cone and current convention](current-pressure-cone.md) · [Joint current-floor calculation](../../../PlasmaLean/Design/TiltedPulseGain.lean)
