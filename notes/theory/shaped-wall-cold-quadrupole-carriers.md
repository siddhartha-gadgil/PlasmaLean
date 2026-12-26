# Cold quadrupole carriers that cancel collisional current loss at ignition

| Field | Value |
|---|---|
| ID | N-310 |
| Kind | Smooth positive two-species counterexample to a first-derivative obstruction, with a fourth-order magnetic departure |
| Addresses | G-1, G-2, G-4, G-8, Q-30, Q-39 |
| Depends on | N-275 for the cold Jüttner populations and collision model, N-297 for odd carriers, N-309 for the charge-weighted velocity moment |
| Status | Manuscript construction and evaluation of relativistic angular moments. Lean checks the simultaneous moment fit, lower speed moment, nominal capacities and amplitudes, positivity and the signed fourth-order identity from the moment equations. |
| Last updated | 11 December 2026 |

In a flat periodic domain, cold deuterons and electrons at \(100\) eV and \(10^{13}\ {\rm m}^{-3}\) can carry the required current of a 5 T helical field **and cancel its initial collisional relaxation exactly**. Their total physical momentum is zero, their original radial spectra are unchanged, and their total momentum-pressure tensor is exactly isotropic at ignition. A quadrupole gives the needed *charge-weighted velocity* stress. The resulting magnetic field first departs in a tested component at fourth order in time. This explicitly tests which isotropy matters in N-309. [N-309 current obstruction](shaped-wall-cold-mantle-current.md) · [N-297 odd current carriers](shaped-wall-reactive-field-slew.md) · [Lean proofs](../../PlasmaLean/Design/ColdQuadrupoleCarriers.lean)

## A positive moment fit in a periodic helix

Take a flat three-torus, periodic in \(z\) with period \(2\pi/k\), homogeneous in the other two directions. Fix \(0<k\le2\,10^{-7}\ {\rm m}^{-1}\). Write \(b=(\cos kz,\sin kz,0)\), \(a=(-\sin kz,\cos kz,0)\), \(l=e_z\), and \(B_0=B_* b\) with \(B_*=5\) T. Then \(b'=ka,\ a'=-kb,\ \operatorname{curl}b=-kb\). Static Ampère prescribes \(J_0=-kB_*b/\mu_0\). Set \(E_0=0\) and take the N-275 neutral, common-rate two-species BGK model with \(\nu=1\ {\rm s}^{-1}\), without fuel reactions or additional sources. [Adopted kinetic law](shaped-wall-causal-burn.md)

Let \(\langle \cdot\rangle_s\) denote the momentum expectation under the normalized resting Maxwell–Jüttner distribution \(M_s\) at \(\Theta=100\) eV. Both species have number density \(n=10^{13}\ {\rm m}^{-3}\). Use the particle species masses \(m_s\), charge magnitudes \(e\), momentum magnitude \(p=|\mathbf p|\), direction \(\hat p\), and speed \(v\). With \(\eta=0.1\), put
\[
 \chi_s=\frac{p^2}{p^2+\eta^2m_s\Theta},\quad
 Q_s=2(\hat p\cdot a)(\hat p\cdot l)\chi_s,\quad
 D_s=(\hat p\cdot b)\sqrt{\chi_s}.
\]
Both angular functions extend smoothly to \(p=0\), by writing their numerators as \(2(\mathbf p\cdot a)(\mathbf p\cdot l)\) and \(\mathbf p\cdot b\), with denominators \(p^2+\eta^2m_s\Theta\) and its square root. They have absolute value \(\le1\). Choose
\[
 f_e=nM_e(1+h_e Q_e+w_eD_e),\qquad
 f_D=nM_D(1-h_D Q_D-w_DD_D), \tag{1}
\]
with four positive amplitudes. Each correction has zero angular mean. All scalar radial moments, including each species' count and energy, remain unchanged. The usual sphere averages are \(\langle \hat p_i^2\rangle_{\rm ang}=1/3\) and \(\langle\hat p_i^2\hat p_j^2\rangle_{\rm ang}=1/15\) for \(i\ne j\). The second identity follows from rotational invariance of the fourth-moment tensor and its double trace.

Define positive response coefficients
\[
 P_s=\frac{2n}{15}\langle pv\chi_s\rangle_s,\quad
 V_s=\frac{2en}{15}\langle v^2\chi_s\rangle_s,\quad
 L_s=\frac n3\langle p\sqrt{\chi_s}\rangle_s,\quad
 D_s^*=\frac{en}{3}\langle v\sqrt{\chi_s}\rangle_s .
\]
For the **total** ordinary stress \(\mathcal P=\sum_s\int \mathbf p\otimes v_s f_s\), the correction is \((h_eP_e-h_DP_D)(a\otimes l+l\otimes a)\). For \(A=\sum_s q_s\int v_s\otimes v_s f_s\), it is \(-(h_eV_e+h_DV_D)(a\otimes l+l\otimes a)\). The total momentum and charge current are \((w_eL_e-w_DL_D)b\) and \(-(w_eD_e^*+w_DD_D^*)b\). Take
\[
 \begin{split}
 h_D&=h_eP_e/P_D,& h_e&=\frac{\nu B_*/\mu_0}{V_e+(P_e/P_D)V_D},\\
 w_D&=w_e L_e/L_D,& w_e&=\frac{k B_*/\mu_0}{D_e^*+(L_e/L_D)D_D^*}.
 \end{split} \tag{2}
\]
This enforces \(\mathcal P=2n\Theta I\), zero total momentum, \(J=J_0\) and
\[
 A_{\perp z}=-\frac{\nu B_*}{\mu_0}\,a,\qquad
 (\operatorname{div}A)_\perp=+\frac{\nu k B_*}{\mu_0}\,b=-\nu J_0 . \tag{3}
\]
The notation \(\perp\) here means the horizontal \(xy\)-plane. The strength of the *required stress* in (3) is independent of pitch \(k\). The ordinary partial stress tensors have opposite anisotropies. A requirement of individually isotropic species stresses is a stronger restriction than the one tested here.

## Relativistic moment bounds and positivity

Momentum integration by parts gives \(\langle pv\rangle=3\Theta\) and \(\langle Kpv\rangle=\Theta(3\langle K\rangle+\langle pv\rangle)\le12\Theta^2\), using \(K\le pv\le2K\). Also \(pv-mv^2=(1-\gamma^{-1})pv\le(K/mc^2)pv\). Since \(v\le p/m\),
\[
 (3-\eta^2)\Theta\le\langle pv\chi\rangle\le3\Theta,\qquad
 \frac{m}{\Theta}\langle v^2\chi\rangle\ge3-\eta^2-12\Theta/(mc^2)>2.98
\]
for both masses. The smoothing loses at most \(\eta^2\Theta\) in \(pv\) and \(\eta^2\Theta/m\) in \(v^2\). With \(X=v\sqrt{\chi}/\sqrt{\Theta/m}\), \(\langle X^4\rangle\le\langle(pv)^2\rangle/\Theta^2\le24\). Integrating \(27X^2\le X^4+54X\), equivalent to \(X(X-3)^2(X+6)\ge0\), now gives \(\langle X\rangle>1\).

The momentum bound \(p^2=m pv+Kpv/c^2\) gives \(\langle p^2\rangle_s\le m_s\Theta(3+12\Theta/(m_sc^2))\). Consequently \(P_e/P_D\le3/2.99<1.004\) and
\[
 \frac{L_e}{L_D}\le\frac{\sqrt{\langle p^2\rangle_e}}{m_D\langle v\sqrt{\chi_D}\rangle_D}
 <\sqrt{(m_e/m_D)(3+12\Theta/(m_ec^2))}<0.03 .
\]
Using \(en>1.602\,10^{-6}\ {\rm C/m^3}\), \(\Theta/m_e>1.75\,10^{13}\ {\rm m^2/s^2}\), \(\sqrt{\Theta/m_e}>4.18\,10^6\ {\rm m/s}\) and \(\mu_0\ge1.2566\,10^{-6}\) SI gives \(V_e>1.11\,10^7\ {\rm C/(m\,s^2)}\) and \(D_e^*>2.23\ {\rm A/m^2}\). Equation (2) yields \(h_e,w_e<0.36\), \(h_D<0.362,\ w_D<0.011\). Both factors multiplying \(nM_s\) in (1) are uniformly positive. These are sufficient bounds. The pitch restriction gives period \(2\pi/k\ge3.14\,10^7\) m for this nominal certificate. Periodic closure is important because the off-diagonal stress in (3) would violate specularity at a slab end normal to \(z\). [CODATA reference constants](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf)

## Which derivatives actually cancel

Assume a regular classical local evolution from (1), with enough integrable derivatives to justify the momentum and time derivatives below. Such local evolution uses the smooth, weighted periodic Vlasov–Maxwell iteration and common BGK parameter matching described for N-275, now free of material boundaries and reactions. No gate-scale existence time follows from these calculations.

The data have the prescribed total energy and zero total momentum, so the common BGK targets at ignition are exactly \(nM_s\). In the current equation the Lorentz term \(\sum_s q_s^2\int(v_s\times B_0)f_s/(\gamma_s m_s)\) vanishes: the only odd part of each distribution points along \(b\). Equations (2)–(3) therefore give the **full vector** \(\partial_tJ(0)=0\). Maxwell gives \(E'(0)=B'(0)=E''(0)=B''(0)=B'''(0)=0\).

The sign can also be reversed. Multiplying both \(h_e,h_D\) by \(1+d\), say \(d=0.05\), leaves total pressure and initial current unchanged and stays within the positivity margins. It gives \(b\cdot\partial_tJ(0)=-d\,k\nu B_*/\mu_0<0\). The current initially increases in magnitude and the cubic magnetic projection has the opposite sign from the isotropic-velocity-moment preparation in the same helix.

To calculate the first surviving coefficient, let \(T_{izz}=\sum_s q_s\int v_{s,i}v_{s,z}^2f_s\). At ignition
\[
 T_{\perp zz}=\tau b,\qquad
 \tau=-\frac{en}{15}\big[w_e\langle v^3\sqrt{\chi_e}\rangle_e+
                              w_D\langle v^3\sqrt{\chi_D}\rangle_D\big]<0.
\]
Take the moment \(q_s v_{s,i}v_{s,z}\) in the kinetic equation. The magnetic terms for \(i=a,b\) are proportional, species by species, to the radially weighted integrals of \(v_z^2-v_a^2\) and \(-v_bv_a\) respectively. Both vanish by angular parity in (1). The target off-diagonal stress vanishes and \(E(0)=0\); hence
\[
 \partial_t A_{\perp z}(0)=-\partial_z(\tau b)-\nu A_{\perp z}
              =(\nu^2B_*/\mu_0-k\tau)a. \tag{4}
\]
Differentiate the current equation once. The force term proportional to \(E'\) vanishes; the derivative of the magnetic force projects to zero on \(b\) because \(B'(0)=0\). The projected BGK gain derivative vanishes: its current is \((u/\beta)\sum_s q_s n_s\), and both factors vanish at ignition. Thus
\[
 b\cdot J''(0)=k(\nu^2B_*/\mu_0-k\tau)\ \ge\ k\nu^2B_*/\mu_0>0. \tag{5}
\]
Let \(m(t)\) be the volume mean of \(b\cdot[B(t)-B_0]\). Differentiated Ampère gives \(\epsilon_0 E'''(0)=-J''(0)\), since \(B''(0)=0\). On the periodic torus Faraday and \(\operatorname{curl}b=-kb\) now yield
\[
 m^{(4)}(0)=-\frac{k^2}{\epsilon_0}(\nu^2B_*/\mu_0-k\tau)
       \le-\frac{k^2\nu^2 B_*}{\mu_0\epsilon_0}.
\]
All lower derivatives of \(m\) vanish. For all sufficiently small \(t>0\), \(-m(t)\ge k^2\nu^2 B_*t^4/(48\mu_0\epsilon_0)\) by Taylor's theorem. A specific nonasymptotic time would require a separate remainder estimate, including the fast electron gyrofrequency. The signed fourth derivative was computed for the particular angular perturbations in (1). A change to higher moments or added species requires its own test. The periodic helix supplies an exact cold kinetic *launch* counterexample to extending N-309 from velocity-moment isotropy to total pressure isotropy. It does not construct a stationary toroidal mantle or an operating pulse on the shaped wall.
