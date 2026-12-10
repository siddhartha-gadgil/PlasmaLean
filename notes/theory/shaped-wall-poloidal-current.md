# A pressure drop requires poloidal current across the full toroidal ribbon

| Field | Value |
| --- | --- |
| ID | N-252 |
| Kind | Equilibrium obstruction and formalization |
| Addresses | G-1, G-4, G-8, Q-39 |
| Depends on | The N-220 full-device marking and repeat law, N-236 and N-238 for comparison |
| Dependency requirement | Smooth nested magnetic surfaces on the whole pressure-bearing annulus, static isotropic ideal MHD, forward mean physical toroidal field |
| Produces | A signed endpoint obstruction, a finite-current bound involving the total variation of rotational transform, and an SI current requirement |
| Status | Geometric reduction proved below. Lean checks the invariant average, integral and current bounds. |
| Last updated | 2026-12-10 |

**A smooth nested repair with zero enclosed toroidal current on every surface cannot retain equal longitudinal magnetic circulations at the two ends of an outward monotone pressure drop.** This conclusion allows arbitrary surface warping, shear and field strength. With a finite toroidal-current allowance, the pressure drop instead requires a change of longitudinal circulation, a change of rotational transform, or an endpoint contribution. These statements apply to a specified equilibrium annulus. The two marked surfaces of the vacuum seed alone do not supply such an annulus.

## The signed force identity

Use SI units. In a smooth family of embedded tori write \(X(t,q^1,q^2)\), with \(a\le t\le b\) increasing outwards. The marked \(2\pi\)-periodic angles increase along the poloidal meridian and the physical full-device toroidal longitude, respectively. The map from each torus to the laboratory azimuth has the cohomology class of \(dq^2\). Let \(B\) be a smooth, nowhere-zero tangent field with \(\operatorname{div}B=0\), \(\operatorname{curl}B=\mu_0 J\), \(J\times B=\nabla p\), and \(p=p(t)\). The outward orientation of the ribbon below gives its outer longitude positive boundary direction.

Write \(B^\flat=\alpha+\beta\,dt\), where \(\alpha\) is the leafwise one-form. The identity \(dB^\flat(B,\cdot)=\mu_0\,dp\) restricted to a tangent plane implies \(d_q\alpha=0\), because a two-form on a plane with a nonzero kernel vanishes. Define in amperes

\[
 I_m=\mu_0^{-1}\oint_m\alpha,\qquad
 I_\ell=\mu_0^{-1}\oint_\ell\alpha .
\]

The first is the signed toroidal current enclosed by the meridian. A longitude need not bound a disk inside the plasma. Stokes' theorem gives \(I_\ell(b)-I_\ell(a)\) as the signed **poloidal current crossing the full ribbon** joining two homologous longitudinal loops. Currents linking both loops equally cancel. Both periods are independent of the choice of loop in the marked class on a leaf. Fixing the mean of a periodic primitive gives the smooth decomposition

\[
 \alpha=\frac{\mu_0}{2\pi}(I_m\,dq^1+I_\ell\,dq^2)+d_qu .
\]

The transverse force equation gives \(B\cdot(\partial_t\alpha-d_q\beta)=-\mu_0p'\). No orthogonality of the \(t\) coordinate is needed. Set \(w=|\det DX|\). The leaf probability \(d\nu=w\,d^2q/\int w\,d^2q\) is invariant since \(\partial_i(w B^i)=0\). Thus the derivative along \(B\) of the periodic function \(\partial_tu-\beta\) has zero \(\nu\)-mean. Write

\[
 z(t)=\langle B^2\rangle_{\nu}=\langle d\phi_{\rm lab}(B)\rangle_\nu>0,\qquad
 \iota(t)=\langle B^1\rangle_{\nu}/z(t),\qquad
 \boxed{\ I_\ell'+\iota I_m'=-2\pi p'/z.\ }
\]

Here \(B^i=dq^i(B)\) are angular components, and the equality for the laboratory azimuth follows by averaging the derivative of a periodic lift. If the field crosses each laboratory meridional section strictly forwards, \(\iota\) is the physical rotational transform in turns per full toroidal turn. Indeed the closed form \(\iota_B(w\,dq^1\wedge dq^2)\) has constant part proportional to \(-dq^1+\iota\,dq^2\). Its exact part has a bounded periodic primitive. Evaluating its integral along a lifted field line gives \(\Delta q^1-\iota\,\Delta q^2=O(1)\). The proof also works on rational surfaces. A consistent change of integer poloidal framing changes \(I_\ell\) and \(\iota\) together; the signed combination above is invariant. The marking in the numerical test is the physical full-device one.

This is the flux-surface-averaged scalar equilibrium equation. In Boozer's notation it is Eq. (62). His subsequent rational-surface compatibility condition is Eq. (63). The expression here keeps the laboratory angular speed and an arbitrary outward label, so the units of the two current functions and the full-device factor are explicit. [Boozer, *Physics of magnetically confined plasmas*, Sec. III and Eq. (62)](https://doi.org/10.1103/RevModPhys.76.1071)

## Matching both ends

Assume \(p'\le0\) and \(\Delta p=p(a)-p(b)>0\). When \(I_m\) is constant on the annulus, including the case \(I_m=0\), integration gives

\[
 I_\ell(b)-I_\ell(a)=2\pi\int_a^b\frac{-p'}{z}\,dt
                     =\frac{2\pi\,\Delta p}{z(t_*)}>0
\]

for some \(t_*\in[a,b]\), by continuity and the weighted mean-value theorem. Equal longitudinal periods at the two ends therefore exclude the equilibrium. A field that equals the same globally curl-free guide on both ends has equal longitudinal periods by Stokes' theorem. Requiring zero meridional current at *only* those ends leaves an interior term. Discontinuous pressure steps also change the hypotheses.

There is a direct constructive implication at the level of periods. Given a pressure profile \(p\), a positive clock \(z\), and smooth \(I_m,\iota\), one integration of the boxed equation specifies the entire required \(I_\ell\) up to its inner value. For a sign and units check, take a straight periodic cylinder of length \(L\), \(B=B_s(r)e_s\), \(B_s>0\). The exact radial equilibrium \(p+B_s^2/(2\mu_0)=\mathrm{constant}\) has \(I_m=0,\ I_\ell=L B_s/\mu_0,\ z=2\pi B_s/L\), and realizes the formula. Realizing independently prescribed period functions on a curved torus still requires solving the pointwise equilibrium equations.

## Quantitative bound with finite toroidal current

Suppose on the whole annulus the laboratory cylindrical radius satisfies \(R\ge R_{\min}>0\) and the measured equilibrium satisfies \(|B|\le B_{\max}\). Since \(|d\phi_{\rm lab}|=1/R\), \(z\le B_{\max}/R_{\min}\). Put \(C=2\pi R_{\min}/B_{\max}\). For \(C^1\) profiles and an all-leaf bound \(|I_m|\le I_{\max}\), integration by parts gives

\[
\begin{split}
 C\Delta p
 &\le \Delta I_\ell+[\iota I_m]_a^b-\int_a^b I_m\,\iota'\,dt\\
 &\le |\Delta I_\ell|+ I_{\max}
       \bigl(|\iota(a)|+|\iota(b)|+\operatorname{TV}_{[a,b]}\iota\bigr).
\end{split}
\]

When \(I_m(a)=I_m(b)=0\), both endpoint terms drop out. The bound allows \(I_m'\) of either sign and arbitrarily large magnitude. In particular, a rapidly oscillating, small enclosed current cannot offset the pressure demand while the transform has small total variation. A current cap on a finite list of tagged surfaces gives no such all-leaf estimate.

For \(R_{\min}\ge4.0\times10^9\,\mathrm{m}\), a \(320\,\mathrm{kPa}\) pressure drop, and \(B_{\max}\le5\,\mathrm T\), the demand is at least \(1.60849\times10^{15}\,\mathrm A\). With zero enclosed current this is the positive difference in longitudinal circulations **divided by \(\mu_0\)**. For a repeated device it sums over all cells traversed by the full ribbon. It neither assigns this rating to one coil nor provides a lower bound on the enclosed toroidal plasma current. With equal longitudinal periods and a hypothetical \(100\,\mathrm{kA}\) all-surface toroidal-current cap, the sum of the two endpoint transform magnitudes and the total variation must exceed \(1.6\times10^{10}\). With zero endpoint currents the variation alone must exceed this value. The two marks \(\sqrt2/8,\sqrt2/2\) constrain only endpoint values if a repair retains them.

The N-220 repeat law requires \(N\ge1{,}013{,}916{,}310\), with major radius \(N\ell_0\). At \(\ell_0=4\,\mathrm m\), subtracting the maximum minor radius still allows the displayed radius lower bound, since the major radius divided by the largest minor radius exceeds \(470\) million. Both the field-strength cap and the pressure drop are additional operating inputs. The geometric radius alone cannot establish this current demand. [Physical size conventions and bounds](shaped-wall-size-bound.md)

## A rational closed-orbit check

Even a correct leaf-averaged period profile can fail the pointwise equation. Let two closed lines on one rational leaf have the same forward primitive poloidal and toroidal windings \((m,n)\). Use field time \(dX/d\sigma=B\) with periods \(T_i=\oint_i dl/|B|\). For the force residual \(\mathcal R=(\partial_t\alpha-d_q\beta)(B)+\mu_0p'\), the integral around either line is \(\mu_0(mI_m'+nI_\ell'+p'T_i)\). Subtract and bound both residual integrals to obtain

\[
 \|\mathcal R\|_\infty\ \ge\
 \mu_0|p'|\,\frac{|T_1-T_2|}{T_1+T_2}.
\]

An active pressure gradient therefore requires equal field times for all such closed lines. These are periods of the magnetic field vector in metres per tesla. Their equality is independent of particle speeds and guiding-centre bounce times.

## What is tested

N-236 and N-238 use a free sheet carrying a pressure jump and independently supported windings in the annulus to restore the original vessel drive. N-238 additionally permits nonzero toroidal edge current and adds a close perfect conductor for its ideal stability result. Their torus marks are retained on the plasma side. Neither construction supplies smooth force balance through the entire ribbon required above. An everywhere vacuum guide has constant periods and constant pressure, as the signed identity predicts. A warped, distributed-current repair may change its outer circulation or its current and shear budget. The tests give necessary conditions for specified field and pressure profiles; they do not decide transport, stability or the full five-criterion device contract. [N-236 pressure step](shaped-wall-invariant-sheet.md) · [N-238 supported branch](shaped-wall-tilted-sheet.md)

The accompanying Lean module verifies the averaging under a supplied probability and integrated exact-derivative cancellation, the lab-speed implication under a supplied angular upper bound, the strict endpoint rise on an arbitrary compact interval, the finite-cap inequality and the closed-line residual estimate from the two orbit integrals. The surface-coordinate reduction, orbit integral identities and cylinder construction are manuscript proofs. [Lean declarations](../../PlasmaLean/Theory/Equilibrium/FoliatedPressureCurrent.lean)
