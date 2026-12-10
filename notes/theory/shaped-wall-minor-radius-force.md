# How large is the force on the reacting fuel's composition transition?

| Field | Value |
| --- | --- |
| ID | N-353 |
| Kind | Local force estimate on a toroidal shell, with a time-averaged form |
| Addresses | G-1, G-2, G-7, G-8, Q-39 |
| Depends on | N-275 finite-time kinetic comparison, N-285 operating point, N-330 magnetic guide, N-333 homogeneous burn, N-346 reacting trace arc |
| Dependency requirement | The same N-346 history, with enough additional dilation for two thin causal margins and a uniform magnetic-field comparison on the chosen shell |
| Produces | At 1.5 s the supremum of the thermal scalar force density times the physical minor length exceeds 62.8 kPa. Counting fast charged ash reverses the signed force and raises the bound above 7.08 MPa. |
| Status | Manuscript geometry, boundary identification and kinetic comparison. Lean verifies the Euclidean probe derivative bound, magnetic stress contraction, radial integration and force thresholds. |
| Last updated | 11 December 2026 |

In the N-346 pulse, thermal D/T/e pressure drops in the reacting fuel and retains its launch value in the nearby tritium-free D/e reservoir. The transition occupies just \(0.0082\) of the minor length between two explicit observation surfaces. At the gate some point there has a radial component of the scalar-stress divergence greater than **\(62{,}800/\ell\ {\rm N/m^3}\)**, where \(\ell\) is the physical minor length in metres. Thus \(\ell\) times the maximum force density exceeds 13% of the initial pressure \(p_e\simeq480653\) Pa. The major radius does not appear in the bound. The sign corresponds to the convention \(F=\operatorname{Div}(pI+M(B))\); the mechanical imbalance written as \(j\times B-\nabla p\) has the opposite sign for magnetostatic Ampère. [Reacting state and measurements](shaped-wall-reacting-trace-arc.md)

## A radial test for any round toroidal shell

Use standard Euclidean toroidal tube coordinates about a circle of radius \(R_0\). Let \(r\) be distance to that circle, \(\theta\) the meridional angle from the outward horizontal direction and \(\varphi\) the azimuth. Write \(Q=R_0+r\cos\theta\), \(J=rQ\), \(e_r=\nabla r\), and \(\langle\cdot\rangle=(2\pi)^{-2}\int_0^{2\pi}\int_0^{2\pi}(\cdot)\,d\theta\,d\varphi\). Take \(0<a<b<R_0\) and a smooth symmetric stress \(T\) with \(F=\operatorname{Div}T\) on this shell. The vector \(X=e_r/J\) has \(\operatorname{div}X=J^{-1}\partial_r(JX_r)=0\). Surface area on a cut is \(J\,d\theta d\varphi\), so its weighted traction is exactly the angular mean of \(T_{rr}\). Integration by parts gives
\[
 \int_a^b \langle e_r\cdot F\rangle\,dr
   =\langle T_{rr}(b)\rangle-\langle T_{rr}(a)\rangle
      -\int_a^b\langle T:A\rangle\,dr,\qquad A=J\nabla X .
 \tag{1}
\]
It also holds for integrable stresses with distributional divergence and the indicated normal traces, using weak integration by parts. Pointwise statements below use the smooth N-346 fields. Equation (1) isolates the net pressure change even if pressure varies in both angular coordinates or reverses its gradient inside the shell.

In the ordered orthonormal frame \((e_r,e_\theta,e_\varphi)\), with columns corresponding to the direction of differentiation,
\[
 A=\frac1r\begin{pmatrix}-1&0&0\\0&1&0\\0&0&0\end{pmatrix}
   +\frac1Q\begin{pmatrix}-\cos\theta&\sin\theta&0\\0&0&0\\0&0&\cos\theta\end{pmatrix}.
 \tag{2}
\]
Indeed \(\partial_\theta e_r=e_\theta\), \(\partial_\varphi e_r=\cos\theta\,e_\varphi\), and physical angular derivatives divide by \(r\) and \(Q\). Both matrices in (2) have operator norm at most one; the first sends \(v\) to \((-v_r,v_\theta,0)\), and the first output of the second is the dot product of \((v_r,v_\theta)\) with a unit vector. Thus \(\operatorname{tr}A=0\) and \(\|A\|_{\rm op}\le 1/r+1/Q\). If \(R_0\ge 2b\), then \(Q\ge r\) and the bound is \(2/r\).

Use \(M(B)=(|B|^2I/2-B\otimes B)/\mu_0\). Suppose \(H\) is curl-free and divergence-free on the shell, so \(\operatorname{Div}M(H)=0\). Apply (1) to \(T=pI+M(B)-M(H)\). Both the scalar pressure and the isotropic parts of the magnetic stresses drop out of \(T:A\). If \(B=H\) at both cuts, \(|H|\le H_{\max}\) and \(\sup|B-H|\le\delta\), the result is
\[
 \left|\int_a^b \langle e_r\cdot F\rangle\,dr
       -\big(\langle p(b)\rangle-\langle p(a)\rangle\big)\right|
 \le \frac{2(b-a)}{a}\frac{(2H_{\max}+\delta)\delta}{\mu_0}.
 \tag{3}
\]
Here \(F=\operatorname{Div}(pI+M(B))\) is the actual C4 scalar-stress divergence. To see the magnetic estimate for the nonsymmetric \(A\), expand \(B\cdot AB-H\cdot AH=(B-H)\cdot AB+H\cdot A(B-H)\). The boundary terms in (1) keep the full \(M(B)-M(H)\) if the magnetic traces differ at either cut. Formula (3) uses only field values and avoids any derivative estimate for their difference. It therefore controls rapid variations of the comparison error as well.

## Measurements on the same finite pulse

Fix \(a=0.6519\ell,\ b=0.6601\ell\) inside the observation region \(r\le0.665\ell\) of N-346. The exact initial hot D/T/e preparation extends to \(0.652\ell\); the exact homogeneous hot D/e carrier reservoir starts at \(0.660\ell\). Thus both cuts have a \(0.0001\ell\) margin to the composition transition. Choose the additional dilation so that \(c(1.5\ {\rm s})<0.0001\ell\), and retain the previously imposed separation from the engineered rotating layer and the liner. This sufficient inequality alone requires \(\ell>4{,}496{,}886{,}870{,}000\) m. The ratio \(R_0/\ell\) is already large on the weak shaped template, hence \(R_0\ge2b\).

On the full backward cone of the inner cut the homogeneous reacting solution with the actual harmonic guide \(H=H_-(x)\) is exact. Its distributions remain radial in momentum, the guide exerts no force on a radial distribution, and the current vanishes. On the outer cut the tritium-free homogeneous D/e reservoir with the identical guide has constant pressure \(p_e\). Therefore \(B=H\) at each boundary for the full pulse. Both pressures equal \(p_e\) at launch. Across the shell the comparison with the locally homogeneous composition law in N-346 gives \(\|B-H\|_\infty\le C_Tt/D\) through the gate. Increase the same finite dilation \(D\) to ensure
\[
 \delta(t)\le10^{-6}\min(1,t)\ {\rm T},\qquad 0\le t\le1.5
\]
with \(t\) measured in seconds. All earlier operating margins persist. The guide has magnitude below 6 T on this region. With \(\mu_0>1.25\times10^{-6}\ {\rm H/m}\), the error in (3) is at most \(0.25\min(1,t)\) Pa. The proof uses the same evolving field for every pressure convention and every time. [Finite-time comparison on the composition transition](shaped-wall-reacting-trace-arc.md) · [Core kinetic construction](shaped-wall-evolving-thermal-pedestal.md)

## Outward thermal and inward total-charged stress divergences

With the measured thermal D/T/e pressure the inner cut has lost at least \(320t\) Pa at every time and more than 516 Pa at the gate. The outer pressure is unchanged. Let \(F_{\rm th}=\operatorname{Div}(p_{\rm th}I+M(B))\). Equation (3) yields
\[
 \int_a^b\langle e_r\cdot F_{\rm th}\rangle\,dr\ \ge 319.75t\ {\rm Pa},
 \qquad
 \int_a^b\langle e_r\cdot F_{\rm th}(1.5)\rangle\,dr>515.75\ {\rm Pa}.
\]
Since \(b-a=0.0082\ell\), some point satisfies \(\ell\,e_r\cdot F_{\rm th}>38990t\) Pa at each positive time, and the supremum at the gate exceeds \(62800\) Pa. These statements are about the composition transition deep inside the vessel. The locally accurate planar comparisons in the rotating current layer lie farther out. They can meet their fixed-probe stress tolerances at the same time as this normalized lower bound holds in the fuel.

If fast charged alphas are included, the pressure at the inner cut increases by more than 600 keV in scalar-pressure units per event density. The external D/e cut contains no reactions. The gate count is at least \(0.0121 n_0\) with \(n_0=5\times10^{19}\ {\rm m}^{-3}\). Its signed pressure jump now points inward and exceeds \(58{,}150\) Pa in magnitude. The same magnetic error then implies
\[
         \ell\,\sup_{\rm shell}(-e_r\cdot F_{\rm ch})(1.5)> 7.08\times10^6\ {\rm Pa}.
\]
No equilibration of the retained alphas is used in this convention. Neither calculation counts neutron momentum as charged kinetic pressure. [Charged and thermal event increments](shaped-wall-reacting-trace-arc.md)

The space probe is fixed in time. For \(0\le u<v\le1.5\), applying it to the **time average of the stress** and dividing by \(v-u\) gives
\[
 \ell\sup_{\rm shell} e_r\cdot
   \operatorname{Div}\left(\frac{1}{v-u}\int_u^v
           [p_{\rm th}I+M(B)]\,dt\right)
 \ge \frac{319.75}{0.0082}\,\frac{u+v}{2}\ {\rm Pa}.
\]
Over the whole 1.5 s pulse the bound exceeds 29.2 kPa. This is a force at one point for the averaged stress, even if the instantaneous maximizing point moves. The magnetic term uses the average of \(M(B)\). The bound gives no device-independent positive floor in \({\rm N/m^3}\) when \(\ell\) grows without bound. It quantifies the failure of relative force accuracy measured in units \(p_e/\ell\) for these sufficiently dilated realizations. Finite devices outside the causal and magnetic hypotheses require their own field and pressure measurements. [Lean frame and shell estimates](../../PlasmaLean/Design/MinorRadiusForce.lean)
