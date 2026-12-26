# A thermal return cannot supply the required cold population at the allowed wall power

| Field | Value |
|---|---|
| ID | N-428 |
| Kind | Finite-pulse exclusion using return histories, incident power and a thermal upper density |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-392 and N-409 early/late pressure bounds, N-416 variable matched targets, N-417/N-419/N-422 wall histories, N-423 recurrent populations |
| Requires | Complete purely magnetic specular return paths for the selected population, the physical incoming mild trace, and the stated upper bound on the actual gain throughout those paths. The quantitative applications specify the rates, wall measurements and observation depths used. |
| Produces | An 80 µm shaped-wall exclusion for prescribed spectra at any BGK rate, a 4 ms test of gate-integrated heat, and planar energy-stock bounds for general D/e wall spectra with 10 m or 29 m return coverage. |
| Status | The radial thermal envelope, angular integration, physical phase pairing and transfer to the shaped limit are manuscript proofs. Lean checks the pointwise and integrated aperture estimate, relativistic correction, pressure windows and numerical margins. |
| Last updated | 11 December 2026 |

For the N-417, N-419 and N-422 pressure histories, the late material needs more than **239,000 J/m³** of electron \(K/\gamma\) produced since its earlier encounters. At the measured density and gross power it can receive **less than 566 J/m³** from the specified thermal relaxation, however large or localized its rate. This excludes these histories under the stated gas-side target bounds on complete returns in an 80 µm layer of the sufficiently dilated shaped vessel. A separate pair of 4 ms windows excludes them even when the 600 W/m² allowance is enforced only over the whole 1.5 s gate. [Required return gain](shaped-wall-return-averaging.md) · [Measured thermal targets](shaped-wall-variable-target-refill.md)

## A bound at the physical incoming encounter

Let \(f_\ell(y,t,p)\) be the actual late **incoming** material trace. For each of its selected cold phase points and each paired earlier contact \(j\) use the N-423 decomposition along the actual intervening path,
\[
 f_\ell=e^{-A_j}f_j+g_j,\qquad
 g_j=\int_{t_j}^{t} e^{-\int_s^t\nu}\,\nu(s) M_s(p(s))\,ds .
\]
Here \(M_s\) denotes the local BGK target evaluated at path time \(s\), \(\nu\) is a nonnegative path-integrable relaxation rate, and there is no additional electron gain. Further nonnegative absorption only decreases the surviving contribution from this gain. Magnetic motion and elastic specular reflection preserve \(r=|p|\), \(K\), \(\gamma\) and speed \(v\) throughout. If the actual gain targets satisfy \(M_s(p(s))\le M^{\rm up}(r)\) along the path, then \(0\le g_j\le(1-e^{-A_j})M^{\rm up}(r)\le M^{\rm up}(r)\). Nonnegativity also gives \(g_j\le f_\ell\). This applies independently of any correlation of collision rate with pitch or path position.

Use the arithmetic mean \(g\) of the \(g_j\) over the early encounters paired with this particular late encounter; set it to zero at uncounted late momenta. Thus \(g\le f_\ell,M^{\rm up}\) at the late incoming momentum. Different late particles can have entirely different lists of earlier contacts. For a full wall moment duplicate this same gain across specular reflection at the *late* event. No independent gain is attributed to the outgoing half. The doubled incoming \(d^3p\) integral equals the convention for the N-423 return stock. In following paths or constructing exceptional sets one may use crossing measure \(|v_n|\,d^3p\,dt\,dA\); away from the grazing set its null sets agree with those of the density measure. The terminal stock itself uses \(d^3p\). [Return-window pairing and shaped transport](shaped-wall-return-averaging.md)

Write \(w=K/\gamma\), \(u=|v\cdot n|/v\) and \(Q=\int_{\rm in}Kvu f_\ell\,d^3p\), the one-way incident power. At \(p=0\) set \(u=0\). Choose kinetic-energy threshold \(K_0\) in joules, aperture \(0<a<1\) and a speed lower bound \(v\ge v_0>0\) whenever \(K>K_0\). With the full late particle density \(n_\ell\) and full-sphere envelope moment \(S=\int_{\rm selected}w M^{\rm up}\,d^3p\) on a radial selection, the regenerated stock obeys
\[
 G=\int_{\rm doubled\,in}w g\,d^3p
 \ \le\ K_0 n_\ell+aS+\frac{2Q}{v_0 a}.                       \tag{1}
\]
For \(K\le K_0\) use \(wg\le K_0 f_\ell\). In the belt \(u<a\) use \(g\le M^{\rm up}\); this belt occupies fraction **\(a\)** of a full sphere at every radius. In the remaining directions \(K>K_0,\ u\ge a\), use \(wg\le Kvu f_\ell/(v_0a)\). Doubling the incoming integral gives the factor two in front of \(Q\). Each budget may be enlarged to the whole corresponding set, since all terms are nonnegative. Endpoints at \(u=a\) belong to the last angular region. For several species add the number and envelope caps and use their combined incident power. Equation (1) also holds after taking a common normalized time and area mean of all its terms. It bounds gain even if there is large inward transport of the scalar-pressure moment. [Pointwise and integrated inequality in Lean](../../PlasmaLean/Design/ThermalReturnAperture.lean)

## A radial upper density over the full relativistic energy range

For the quantitative tests require that **on the intervening paths wherever gain occurs**, the target is a zero-tilt Jüttner distribution, \(24\le\theta\le600\) eV and \(n_s\theta e_0\le P_0=955137\ {\rm Pa}\), with \(e_0=1.602176634\times10^{-19}\) J/eV. The N-416 neutral D/e gas at the indicated count, actual pressure and zero matched total momentum satisfies these bounds for each species. Alternatively, a direct measurement of the upper density suffices. The true matched temperature or count need not be constant. The material thermometer and total charge alone cannot establish a bound on a gain target throughout a many-return path.

Here is an upper bound valid for each species at **all** \(\gamma\). Write \(k=K/e_0\), \(m=m_sc^2/e_0\) in eV and \(H(k)=\sup_{24\le\theta\le600}\theta^{-5/2}e^{-k/\theta}\). Since \(K\le |p|^2/(2m_s)\), the Jüttner partition function is at least \((2\pi m_s\theta e_0)^{3/2}\). Thus the density in momentum space is bounded by \((P_0/e_0)(2\pi m_s e_0)^{-3/2}H(k)\). In changing its phase integral to true energy the radial Jacobian differs from the quadratic-energy one by \((1+k/m)\sqrt{1+k/(2m)}\). The first factor cancels \(\gamma\) in \(w\). Consequently
\[
 S_s\le \frac{2P_0}{\sqrt\pi}\int_0^\infty
             k^{3/2}\sqrt{1+k/(2m)}\,H(k)\,dk .
\]
Use \(\sqrt{1+k/(2m)}\le1+k/(4m)\). The optimizer of \(H\) is \(2k/5\) clipped to the stated temperature interval. On the outer intervals \(k\le(5/2)24\) and \(k\ge(5/2)600\), substitution \(v=k/\theta\) gives the two complementary pieces of the same gamma integral. The middle interval contributes a logarithm for the leading term. With \(C=(2/\sqrt\pi)(2.5/e)^{5/2}\) this yields
\[
 \frac{S_s}{P_0}\le \frac32+C\log25+
    \frac{(15/4)600+C(5/2)(600-24)}{4m}.
\]
In the correction integral the outer pieces have one extra factor \(\theta\), bounded by 600 on both; the middle integrand is constant. Both species have \(m>510000\) eV. The correction is below 0.0018, using \(2/\sqrt{\pi}<1.13,\ (2.5/e)^{5/2}<0.82,\ \log25<3.22\). Thus **\(S_s<4.30\times10^6\ {\rm J/m^3}\)** for either mass, with no high-energy cutoff. The older \(4.32\times10^6\) truncated electron bound suffices for the first application. [Angular-independent normalization and earlier envelope integrals](shaped-wall-return-averaging.md)

## The 80 µm electron-return test, including gate-averaged heat

Use an N-417, N-419 or N-422 smooth fixed wall prototype on one fixed weakly shaped template with \(4.9\)–\(5.1\) T tangent guide, \(E=0\), and an elastic specular material. The N-423 selection \(\gamma_e\le1.0062\) has complete returns within 78 µm in the planar limit. Require the physical kinetic model and target bounds along the selected **complete histories**, including all intervening flights between early and late windows. A complete 80 µm layer along the whole material suffices at sufficiently large finite dilation for the retained transverse family. Local measurements must cover its tangential travel over the entire gate. An inner cut reached before the requisite wall contacts removes that path from this test. This 80 µm comparison is distinct from the much thinner supply layer with independently specified inflow. [Physical reflected layer conditions](shaped-wall-return-averaging.md) · [Independent inner inflow](shaped-wall-transported-thermal-edge.md)

At the material each prototype has \(n_e=3.00\times10^{22}\ {\rm m}^{-3}\) and \(Q_e\le Q_{\rm charged}<480\ {\rm W/m^2}\). Set \(K_0=0.016e_0\), \(a=6\times10^{-5}\), \(v_0=70000\ {\rm m/s}\). Indeed \(K=m_e\gamma^2v^2/(\gamma+1)\); below this speed \(\gamma^2<1.000001\) and \(K<0.016e_0\). The three terms of (1) are bounded by 77, 259.2 and 229 J/m³, respectively, giving **\(G<566\ {\rm J/m^3}\)**. N-423's central 2 µs of the initial and final 4 µs windows require \(G>239000\ {\rm J/m^3}\) at sufficiently large fixed finite dilation. These statements use the identical terminal averaging measure. In particular the aperture estimate remains valid on the restricted terminal set used for transverse transfer, since \(g\) was extended by zero and the number and heat integrals can be enlarged. This gives an exclusion for every nonnegative local BGK rate with the stated target and meaningful mild history, including zero rate.

For a measurement **only of the gate fluence**, use the longer equal windows \([0.001,0.005]\) and \([1.495,1.499]\) s. N-409 bounds early \(h\) by \((2/3)n_0 e_{\rm keV}(90.001+3562\cdot0.0341t)\); N-392 bounds late \(h\) below by \((2/3)n_0 e_{\rm keV}(90+19.35t+0.4t^2)\). These give \(h<484000\) Pa early and \(h>639900\) Pa late. Each species receives \(h/2\). Because \(3p_e-U_e=\int(K/\gamma)f_e\), the constant electron energy and nonincreasing high complement imply a rise above \(3(639900-484000)/2=233850\ {\rm J/m^3}\) in the cold moment. The early cold moment is at most \(3(484000/2)-149.8ne_0\). The multiplicity factor over 4 ms is below 1.000004. Even allowing an additive error of 800 J/m³ for the shaped transfer still forces **\(G>233000\ {\rm J/m^3}\)**. The positive time margins at both gate ends permit the same finite-index perturbation as N-423. The early readouts used to transfer the flat pairing need only be continuous in slightly larger windows. [Early pressure bound](shaped-wall-buffer-energy-defect.md) · [Late pressure polynomial](shaped-wall-gyrophase-density.md)

Equation (1) now gives a late-window mean \(Q_e>488000\ {\rm W/m^2}\); the **4 ms fluence alone exceeds 1950 J/m²**. This contradicts a whole-gate allowance of 900 J/m² for the same area average. For the stated uniform wall prototypes, full area coverage gives the whole-wall comparison: after discarding a sufficiently small grazing neighborhood, the frozen comparison is uniform in material base point by compactness of the template, the frozen field interval, and the retained transverse momenta. The number of returns over the gate is then uniformly finite, and the N-423 finite list of actual crossing times converges to the frozen list independently of the unknown BGK rate. For a patch-only measurement, the 1950 J/m² bound refers to that patch. If heat is measured over a larger area, multiply by the tested patch's area fraction before comparing with a whole-wall allowance. The two microsecond windows alone would give no contradiction to an arbitrary 900 J/m² full-gate integral.

## General D/e spectra with a greater return depth

In the planar half-space with the full tangentially periodic wall area average, or with tangentially homogeneous trace, consider arbitrary specular D/e wall spectra. Require total late one-way \(Q\le600\) W/m² and each late number density at most \(6\times10^{22}\ {\rm m^{-3}}\), pointwise or in the same wall/window mean. Also require early mean total raw scalar pressure \(p_e\le480665\) Pa and late \(p_\ell\ge640000\) Pa in N-423's equal 4 µs windows. Here the subscripts refer to **early and late** sums over the two species. Keep the measured radial gain-target bounds for both species along *all* paths paired for the selected cutoff. Nothing requires fixed energy or a chosen angular shape.

Use \(K_0=0.1e_0,\ v_0=3000\ {\rm m/s},\ a=10^{-4}\) for both species. Even for D, \(v\le3000\) m/s implies \(m_D\gamma^2v^2/(\gamma+1)<0.1e_0\). Adding the two envelopes gives \(S<8.60\times10^6\ {\rm J/m^3}\) for any radial selection. Equation (1) bounds the two-species gain by
\[
 G < (1.2\times10^{23})(0.1e_0)+860+\frac{2(600)}{3000(10^{-4})}
       <6783\ {\rm J/m^3}.
\]
For \(\gamma\le\Gamma\) and recurrence factor \(R\le1+1/\Gamma\), N-423 lower-bounds this same retained gain by
\[
 3[p_\ell-(1+1/\Gamma)p_e]-(1+1/\Gamma)\Delta U ,
\]
where \(\Delta U\) is the total late-minus-early mean **kinetic energy density at the material**, including the omitted high-energy particles. For \(B\ge4.9\) T the following depths suffice for all counted planar D/e returns.

| Cutoff | Complete gas depth | Necessary rise of material energy density |
|---|---:|---:|
| \(\Gamma=4\) | 10 m | \(\Delta U>88570\ {\rm J/m^3}\) |
| \(\Gamma=11\) | 29 m | \(\Delta U>311750\ {\rm J/m^3}\) |

For instance the respective gain lower bounds before deduction of the energy change are 117506 and 346900 J/m³. Fixed material energy fails both tests. A positive wall-stock rise measures a density change; computing its whole-device energy or auxiliary input requires a transport and volume account. The deeper results apply to arbitrary spectra in the stated **planar averaging** geometry. An arbitrary spatially varying patch on a curved finite vessel need not reproduce the periodic area comparison. The 80 µm shaped result uses the prescribed fixed smooth prototypes and its own finite-dilation proof. [General pressure-only recurrence estimate](shaped-wall-return-averaging.md) · [Compiled aperture and energy bounds](../../PlasmaLean/Design/ThermalReturnAperture.lean)
