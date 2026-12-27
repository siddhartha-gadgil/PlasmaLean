# One finite winding for ideal stability and the ten-second transport test

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-470` |
| Title | One finite winding for ideal stability and the ten-second transport test |
| Kind | proof |
| Addresses | `G-1`, `G-2`, `G-4`, `G-7`, `G-8`, `Q-43` |
| Depends on | [The coil proof](circular-formalization.md), [N-466](circular-planar-continuation.md), [N-467](circular-reacting-coil.md), [N-468](circular-spatial-performance.md), [N-469](circular-retained-helium.md) |
| Dependency requirement | Choose the two gaps and trace tolerances before winding selection. Freeze the normal field and the two cut fluxes at an ideal wall. |
| Produces | An all-mode linear ideal energy bound at positive beta on the same corrected configuration used for a spatial kinetic pulse |
| Difficulty | Research. Trace compactness, frozen flux through a stationary conductor and preservation of the common witness |
| Status | Informal mathematical theorem for the specified model |
| Lean evidence | [GraphMetric.coil_wall_variation_retained](../../PlasmaLean/Design/CircularMovingGraphWallVariationFamily.lean) includes the common winding, positive volume beta, energy paths, linear dynamics and retained homogeneous cells. [Scaling](../../PlasmaLean/Design/CircularMovingGraphWallScaleBurn.lean) covers the quadratic bound, beta and homogeneous counts at all positive dilations. The spatial transport and plant construction remain informal. |
| Audit evidence | An independent proof review isolated the absolute versus difference fluxes, trace Jacobian and quantifier order. Compare [the manuscript estimate](../../paper/stack-energy.tex). |
| Last updated | 2026-12-27 |

## Purpose

Can the nearby wall needed to control interface modes leave enough room for the actual reacting transport solution? We fix a small positive gap in reference space. Its physical width then grows with the size of the device, while the sign of the ideal energy is unchanged.

## 1. Result and its interpretation

**Theorem (stepped ideal MHD and prescribed-field transport).** Fix $\mu>0$ and set $n_*=10^{20}\ {\rm m}^{-3}$, $J_0=1.602176634\cdot10^{-16}$ joules per keV,
$$
 p=30J_0n_*=480652.9902\ {\rm Pa},\qquad q=0.9p.
$$
Choose a rigid, lossless, perfectly conducting wall with its initial magnetic flux frozen. Use linear compressible ideal MHD with adiabatic exponent $\gamma>1$ and the quasistatic vacuum between the plasma and this wall. Use [N-469](circular-retained-helium.md) for the separate ten-second kinetic test, including its local cooling law, the inverse-cube angular scattering of [N-466](circular-planar-continuation.md), the observations and ideal thermal isolation of [N-468](circular-spatial-performance.md), and its specified preparation.

There is a configuration with finitely many disjoint positive-thickness windings such that all sufficiently large spatial dilations satisfy the following assertions on **one** geometry and prescribed magnetic field.

* Two strictly nested embedded invariant tori in the core have zero Ampère loop current and $|\iota|\ge1/3$. There are two further, enclosing pressure faces. The net toroidal plasma current including both sheets is zero. The stresses balance weakly off the windings at pressures $p,q,0$ in outward order.
* The volume ratio $\beta=2\mu\int_O P/\int_O |X|^2$ is positive, finite and independent of dilation. For these actual fields the ideal energy is nonnegative for **all** compatible displacements, including independent tangential slips and simultaneous motion of both pressure faces. The linear energy evolution exists, controls both normal heights and has no exponentially growing ideal mode in the energy space.
* There is an electrostatic transport solution on the same device, with the exact initial scalar pressure $P$. Its history satisfies the particle and heat budgets at every positive radial cut and time, and the temperature, density and material limits of [the operating specification](../../PlasmaLean/Design/CircularMovingGraphBurnContract.lean). The absorbed gain threshold can be raised to 16. It retains the helium, with no auxiliary heat or external fuel during the pulse.

This is a version of [C1–C5](../implementation-plan.md#the-stellarator-contract-30-october-2026) with the **operational** loss test and the **fixed-conductor ideal** stability test. The tori named in C1 are the two marked core tori. We make no assertion of a smooth foliation by invariant tori. All ideal interchange, current-driven and localized ballooning trial displacements in the stated class are included. A pointwise Mercier index requiring a differentiable profile across a sheet is inapplicable. The two stability tests one might confuse here are quite different. We prove stability of the initial ideal equilibrium. The kinetic field input includes the sheet currents even though the launched radial distributions themselves carry no current. Subsequent kinetic pressure need not remain equal to $P$ locally, and stability of that evolution with magnetic feedback remains open.

The proof uses the geometry of [N-467](circular-reacting-coil.md) and the two-gap argument in [the paper](../../paper/stack-energy.tex). We specify the missing common choices and give the flux and energy argument for a wall that may cut equilibrium field lines. This avoids any need to continue a magnetic wall through the winding correction.

## 2. The boundary data

Write $A\Subset O\Subset D$ for the inner plasma, all plasma and the vessel before dilation. Denote the successive open regions by $\Omega_0=A$, $\Omega_1=O\setminus\overline A$, $\Omega_2=D\setminus\overline O$. Write $Y_i$ for the three traces and side fields of $X$, with $Y_2$ the sum of the coil field and the exterior correction. On $\Sigma_j=\partial\Omega_{j-1}\cap\partial\Omega_j$ let $n_j$ point from $j-1$ to $j$. Both side fields are tangent and independent there. At the stationary wall $W=\partial D$, prescribe $g=Y_2\cdot n_W$. The integral of $g$ is zero. It need not vanish pointwise.

A perfect conductor can start with a magnetic field in its interior. The tangential electric field vanishes and the normal magnetic flux stays fixed, as in [Brunetti, equations (6.12)–(6.13)](https://scientific-publications.ukaea.uk/wp-content/uploads/Brunetti_MHD_report_Distributed.pdf#page=82). Initialize it with the actual static vacuum field continued through its thickness. Hold the external currents fixed. The perturbation outside the conductor is zero and a tangential magnetic jump on its inner face supplies induced current. There is no transformer drive, mechanical wall work or Poynting flux through it. The kinetic test uses the same grounded wall. These ideal data require neither an initial shielding current nor a proof of how to establish the initial field.

Take lifts of the moving vacuum domain equal to the identity **pointwise** near $W$. In the reference shell the difference of the pulled-back magnetic flux two-form and its initial value is closed, with zero boundary restriction on both faces. Its flux through each of two independent annular cuts is zero. Indeed the moving Faraday law differentiates a cut flux by the negative loop integral of the electric field plus $w\times B$ for lift velocity $w$. This vanishes at the moving face by the comoving jump condition and ideal Ohm law. Tangential slip has no effect there since $B$ is tangent. At the wall $w=0$ and the tangential electric field is zero.

In product coordinates on the shell each difference cut flux is independent of the cut angle, by divergence and the zero normal difference. Pairing a difference field with an angular one-form gives $2\pi$ times the corresponding oriented flux. Every closed one-form is exact plus a combination of the two angular forms, by taking a primitive on the cover. Thus the constraint in pulled-back flux variables is the affine space $Y_2+\mathcal N$, with
$$
 \mathcal N=\left\{b\in L^2(\Omega_2)\ \middle|\
   \int_{\Omega_2}\alpha(b)=0\text{ for every closed test }\alpha\right\}.
 \tag{W1}
$$
Use $C^1$ forms on neighbourhoods of the closure, and use (W1) to define the weak condition. Absolute cut fluxes can vary with the angle when $g\ne0$. The distinction between a field and its difference is essential. These two flux constraints also differ from cancellation of the equilibrium meridional circulation.

## 3. Vacuum response and the ideal form

Use smooth paths out of the identity, and the flux pullback $u_s=J_sF_s^{-1}(B_s\circ\Phi_s)$. Let $f_j$ be the common normal displacement, with respect to $n_j$. The plasma velocities $\xi_i$ on the two sides may differ tangentially.

Write $\Phi_s$ for the vacuum lift, $F_s=D\Phi_s,\ J_s=\det F_s$. Minimize the magnetic norm in the fixed region over $Y_2+\mathcal N$ with weight $M_s=F_s^TF_s/J_s$. The initial $Y_2$ is closed as a one-form, so belongs to $\mathcal N^\perp$, even when $g\ne0$. If $P_{\mathcal N}$ is the orthogonal projection, the minimizer in pulled-back flux variables is
$$
 u_s=Y_2-(P_{\mathcal N}M_s|_{\mathcal N})^{-1}P_{\mathcal N} M_sY_2 .
$$
The inverse exists smoothly near zero by the Neumann series. The pushed-forward minimizer has the assigned divergence and boundary law by exact tests, the transported cut periods by (W1), and zero curl by testing compactly supported curls. For smooth domains and data the same description is the usual affine vacuum Neumann problem with two harmonic degrees fixed.

For every fixed closed form on a neighbourhood of the swept shell,
$$
 \int_{\Phi_s\Omega_2}\alpha(B_s)=\int_{\Omega_2}(\Phi_s^*\alpha)(Y_2).
$$
The homotopy formula gives $\Phi_s^*\alpha-\alpha=d h_s$ with $h_s$ zero on $W$, since the lift is pointwise fixed there. Consequently the pairing is constant. There is no boundary term from $\Sigma_2$ by tangency, nor from $W$ since $h_s g=0$. Both plasma pairings are constant in exactly the same way with their respective frozen lifts. The vacuum Eulerian derivative is
$$
 Q_2=(I-P_{\mathcal N})\operatorname{curl}(w\times Y_2),\qquad w=\partial_s\Phi_s|_{s=0}. \tag{W2}
$$
Indeed $u'_0=-P_{\mathcal N}M'_0Y_2$, and the difference $M'_0Y_2-\operatorname{curl}(w\times Y_2)=\nabla(w\cdot Y_2)$ is a gradient, orthogonal to $\mathcal N$ by smooth approximation. The norm of $Q_2$ is controlled by a bounded $H^1$ lifting of $f_2 n_2$ with zero trace at the wall. The projected response is independent of the lift by (W3). The lifting constant need only be finite for this one positive shell thickness.

The corrected equilibrium fields need only be $C^1$ up to each face, vacuum on their own sides. For the following strip calculation use closed extensions across each moving sheet. On a collar subtract the two periods times angular one-forms, obtaining $d a$ with a periodic $C^2$ primitive. If the original side is $r\ge0$, extend to $r<0$ by $6a(y,-r)-8a(y,-2r)+3a(y,-3r)$. Value and first two derivatives match. Reattach the angular terms. This gives the required $C^1$ closed extension, without an elliptic Cauchy continuation claim. The outer field is vacuum in a neighbourhood of the stationary wall.

The plasma Eulerian variations are $Q_i=\operatorname{curl}(\xi_i\times Y_i)$. Differentiating the constant pairings, or using Stokes’ formula and (W2), gives for every independent closed test on each region
$$
 \int_{\Omega_i}\alpha(Q_i)
   =\sum_{j:\Sigma_j\subset\partial\Omega_i}
        \sigma_{ij}\int_{\Sigma_j} f_j\alpha(Y_i),\qquad
 \sigma_{ij}=\begin{cases}+1&i=j,\\-1&i=j-1.\end{cases}
 \tag{W3}
$$
Write $P_0=p,P_1=q$, and use $\mathrm{II}_j(a,a)=a\cdot\nabla_a n_j$. Set
$$
 E=\sum_i\|Q_i\|_2^2,\quad D_j=\|f_j\|_2^2,\qquad
 k_j=\mathrm{II}_j(Y_{j-1},Y_{j-1})-\mathrm{II}_j(Y_j,Y_j).
$$
Expanding the magnetic square about the extended field, the cross pairing is constant. In plasma material coordinates, with $J_s$ now the plasma Jacobian, the adjusted internal density is $\mu P_i(J_s^{1-\gamma}/(\gamma-1)+J_s)$. Its first derivative vanishes and its second derivative at the identity is $\mu\gamma P_i(\operatorname{div}\xi_i)^2$. The remaining moving-domain integrands are $-\mu P_i-|Y_i|^2/2$, with zero pressure in vacuum. Their jumps vanish by pressure balance. Since each side field is curl-free and tangent at the face, $\partial_n(|Y|^2/2)=-\mathrm{II}(Y,Y)$ there. Integration over the signed normal strip gives the second derivative as the inner minus outer normal derivative times $f_j^2$. All acceleration, area and tangential terms multiplying the jump vanish. Thus for $\delta W$ equal to half the second variation,
$$
 2\mu\,\delta W=E+\mu\gamma\sum_{i=0}^1 P_i\|\operatorname{div}\xi_i\|_2^2
             +\sum_{j=1}^2\int_{\Sigma_j} k_j f_j^2 .
 \tag{W4}
$$
The fixed wall contributes no strip. This calculation includes the currents through both tangential jumps.

**A proof on fixed domains.** The [formal calculation](../../PlasmaLean/Design/CircularMovingGraphWallVariation.lean) avoids continuing the closed forms. Given ambient $C^2$ velocities $\xi_0,\xi_1$, cut off $V=\xi_1$ outside a neighbourhood of $\overline O$, with compact support inside $D$. First move all regions by $x\mapsto x+sV(x)$. Write $A=DV$, $d=\operatorname{tr} A$, $J=\det(I+sA)$, $B=Y_i$, $b=\mu P_i+|B|^2/2$, $Q=\operatorname{curl}(V\times B)$. The frozen energy density in units of $2\mu$ times physical energy is
$$
 \frac{|(I+sA)B|^2}{J}+\frac{2\mu P_i}{\gamma-1}J^{1-\gamma}.
$$
Its linear coefficient is twice $\operatorname{div}[(B\cdot V)B-bV]$. Its [quadratic coefficient](../../PlasmaLean/Design/CircularMovingGraphWallBulk.lean) is
$$
 \begin{aligned}
 |AB-dB|^2-b(d^2-\operatorname{tr}(A^2))+\mu\gamma P_i d^2
 &=|Q|^2+\mu\gamma P_i d^2+\operatorname{div}R,\\
 R&=(V\times B)\times(DB\,V)-b(dV-AV).
 \end{aligned}
$$
Here $DB\,V=\nabla(B\cdot V)-A^TB$ by symmetry. For $C^1$ fields interpret the divergence weakly. Smooth only the scalar $B\cdot V$ in the gradient term. Its second derivatives cancel by the curl identity and the remaining bulk and surface integrals pass by uniform $C^1$ convergence. On a face
$$
 n\cdot R=-(n\cdot V)D(|B|^2/2)V-b\,n\cdot(dV-AV).
$$
Balance cancels the first variation, the $b$ terms and the common tangential derivative. The normal derivative gives $k_j f_j^2$ with the orientation of (W4). In vacuum the [minimum](../../PlasmaLean/Design/CircularMovingGraphWallMinimum.lean) subtracts $\|P_{\mathcal N}Q\|^2$ from the frozen quadratic coefficient. This gives (W2) in the energy.

To recover $\xi_0$, precede the common map in the core by the [flow](../../PlasmaLean/Design/CircularMovingGraphWallDrift.lean) of a compactly supported extension of $Z=\xi_0-V$. Tangency preserves the core. Write $B_s$ for its flux pushforward and $n_s$ for the pushed unit mass density. Use $B_s$ and $P_0 n_s^\gamma$ in the common formula. The [two conserved integrals](../../PlasmaLean/Design/CircularMovingGraphWallAdvect.lean) are $\int B\cdot B_s$ and $\int n_s$. The initial rates are $U=\operatorname{curl}(Z\times B)$ and $h=-\operatorname{div} Z$. Conservation removes both unknown second derivatives. Since $\int U\cdot\nabla(B\cdot V)=0$, the additional quadratic coefficient is
$$
 \int_{\Omega_0}\bigl(|U|^2+2U\cdot Q+\mu\gamma P_0(h^2-2hd)\bigr).
$$
This replaces $V$ by $\xi_0$ in the two core squares. For each compatible pair the resulting physical path satisfies $2(\mathcal E(s)-\mathcal E(0))/s^2\to 2\delta W$ from both sides for every $\gamma>1$. Existence of this limit needs no general twice continuously differentiable dependence on the shape.

## 4. Choosing the two gaps

We prove the estimate on **all** square-integrable tuples satisfying (W3), even without (W2) or a material displacement. Fix any $\sigma>0$ in reference units. The two small gaps play different roles.

Start with the fixed first face of [the reference construction](../../PlasmaLean/Design/CircularMovingBaseJumpStack.lean), its two prescribed side fields, the outer one defined on a fixed collar, with independence and straight irrational positive-clock outer direction. In straight torus coordinates this direction is a positive function times a constant irrational vector. Only the **reference** outer trace of each face needs this property. The first face and fields are fixed before the neighbourhood restricting the return surface. Write $M_1=1+\|k_1\|_\infty$ and fix numbers
$$
 a_1\ge\max(1/\sigma,2M_1,1),\qquad \delta_1=1/(8a_1).
$$

First use only the core and annulus with the far face fixed, so the $\Sigma_2$ contribution in (W3) is zero. If the closure of the whole annulus lies in a sufficiently small neighbourhood of $\Sigma_1$, then
$$
             D_1\le\delta_1(\|Q_0\|_2^2+\|Q_1\|_2^2).          \tag{W5}
$$
Here are the compactness details. For exact tests $d\psi$, the scalar boundary value on the first face has an $H^1$ extension $\psi$ of norm at most $C\|\psi|_{\Sigma_1}\|_{H^{1/2}}$ on either full collar. One may first use smooth boundary data and smooth extensions, for instance a cutoff of the Fourier multiplier $e^{-|r|\langle k\rangle}$ on each side separately with a smooth continuation across the tested face for each finite polynomial. Restriction to the narrowing shell reduces the cost. There is no condition at its fixed outer boundary on the test. Hence both surface distributions $\operatorname{div}_\Sigma(fY_i)$ are bounded in $H^{-1/2}$ by $C\sqrt E$. In smooth coordinates write $J$ for area density and $U,V$ for the two tangent directions. Express each coordinate vector as $aU+bV$. Product differentiation then controls both derivatives of $Jf$ in $H^{-1/2}$ by $C(\sqrt E+\|f\|_2)$. The coefficients are $C^1$, bounded as multipliers of $H^{1/2}$. Fourier summation and $J>0$ give
$$
 \|f\|_{H^{1/2}}^2\le C(E+\|f\|_2^2).                    \tag{W6}
$$
A sequence violating (W5) normalized by $D_1=1$ has bounded energy, hence a subsequence with strongly convergent heights in $L^2$. For each fixed smooth closed test on the outward collar, the volume pairing tends to zero by Cauchy–Schwarz and vanishing volume. In straight angles $(a,u)$ the outer direction is $w(\omega,1)$, $w>0$. Exact tangential tests give $D_\omega(Jwf)=0$ distributionally. Irrationality kills every nonconstant Fourier mode. The closed azimuthal form $du$ kills the mean. It is a valid test on a two-sided collar. This contradicts unit mass. Single-valued potentials alone would miss the constant mode in this argument.

Use the neighbourhood obtained in (W5) **inside** the cancellation construction, intersecting the neighbourhood already supplied by the [inner estimate](../../PlasmaLean/Design/CircularWallInnerEstimate.lean). Now select and fix the second surface. There is no need to let its curvature bound determine the first gap. Define $M_2=1+\|k_2\|_\infty$ for this selected geometry and $a_2\ge\max(1/\sigma,2M_2,1)$. For all sufficiently close walls the reference configuration satisfies
$$
               a_1D_1+a_2D_2\le E/4 .                         \tag{W7}
$$
Otherwise normalize the left side to one on a sequence of shrinking outer vacuum shells with $E<4$. Both interfaces now have fixed, disjoint test collars for (W6). At the outer face restrict the exterior extension to the actual vacuum shell. The constant is independent of wall thickness. Strong $L^2$ compactness and the exterior clock argument give $f_2\to0$. Weak limits of $Q_0,Q_1$ on the fixed plasma regions satisfy the first problem by (W3) with $f_2=0$. Their energy is at most 4. This implies $1=a_1D_1\le4a_1\delta_1=1/2$, a contradiction. Together with (W6), (W7) gives reference half-order control. Neither proof has used tangency at the stationary wall. They used its absent variation term in (W3).

## 5. Trace perturbation before choosing the windings

Here $K$ denotes the compact region protected from coils by the [exterior construction](../../PlasmaLean/Design/CircularMovingGraphReferenceExterior.lean). Fix a parallel wall with a positive gap $b$ small enough for (W7), with closed vessel in $\operatorname{int}K$. Identify nearby reference and moved regions by a single $C^2$-small ambient diffeomorphism $\Psi$ near the identity. Use a fixed cutoff extension of the surface differences on disjoint two-sided tubular collars. Choose the collars after fixing $b$ and keep their closures away from the wall. Fix the wall at its reference position. The [ambient map](../../PlasmaLean/Design/CircularMovingGraphWallPullMotion.lean) is the identity outside the vessel, carries its interior onto itself, and moves each pressure face by the prescribed normal graph. The new vacuum region is again a product shell. The minimum gap $d$ between the new outer face and the fixed wall satisfies $d\ge b/2$ once the displacement is smaller than $b/2$. Only $d>0$ is needed later.

Pull the heights back as scalars and the volume fields as fluxes, setting
$$
 h_j=f_j^{\rm mov}\circ\Psi,\qquad
 X_i=(\det D\Psi)D\Psi^{-1}(Q_i^{\rm mov}\circ\Psi).
$$
Here $D\Psi^{-1}$ denotes the inverse matrix of $D\Psi$ at the reference point. Test by transported covectors. The new surface load on a reference face is $h_j\alpha(T_{ij})$ with
$$
 T_{ij}=J_{\Sigma_j}\Psi\,(D\Psi)^{-1}(Y_i^{\rm mov}\circ\Psi) ,
 \tag{W8}
$$
where $J_{\Sigma_j}\Psi$ is the surface Jacobian. This factor matters. Only $C^2$ graph and $C^1$ trace errors enter $T_{ij}-Y_i$, which is tangent and small in $C^1$. All squared bulk and surface norms distort by factors tending to one. The actual curvature coefficients satisfy $\|k_j^{\rm mov}\|_\infty\le M_j$. Traces alone determine them since the tangential derivative of a tangent field determines the normal derivative of its squared length by symmetric curl-free differentiation.

With the gaps now fixed, (W6) is uniform in this neighbourhood. In fact use the fixed test extensions and write the two coordinate fields in the frame of the two $T_{ij}$ on a given face. Its inverse coefficients are uniformly bounded in $C^1$ by independence. If
$$
 a_1 D_1^{\rm mov}+a_2 D_2^{\rm mov}\le E_{\rm mov}/2
 \tag{W9}
$$
failed arbitrarily near the reference, normalize the left side to one along such a sequence. The pulled fields have a weakly convergent subsequence with limiting energy at most 2. The heights converge strongly in $L^2$ along a further subsequence. Passing each fixed test using (W8) gives the reference identities (W3), contradicting (W7) since the limiting weighted mass is one. The transported test forms are legitimate on neighbourhoods by the ambient construction.

Thus for the corrected geometry $D_1+D_2\le\sigma E$, $\sum_j\|k_j\|_\infty D_j\le E/2$ and $\sum_j\|f_j\|_{H^{1/2}}^2\le C E$. In particular
$$
 2\mu\,\delta W\ \ge\ E/2+\mu\gamma\sum_{i=0}^1 P_i\|\operatorname{div}\xi_i\|_2^2 .
 \tag{W10}
$$
No norm of a field far from the pressure faces enters this perturbation test.

**Precise formal statement.** In [WallStable](../../PlasmaLean/Design/CircularMovingGraphWallIdeal.lean) take any two ambient $C^1$ displacements with common normal component on the inner interface. A cutoff of the annulus displacement gives a vacuum lift with the required normal component on the outer interface. The [minimum theorem](../../PlasmaLean/Design/CircularMovingGraphWallPhysicalMinimum.lean) supplies the unique $L^2$ field with least norm at the (W3) moments. The [closed-test identity](../../PlasmaLean/Design/CircularMovingGraphWallPhysical.lean) allows tangential slips. The inward chart convention reverses the height signs in (W3) and leaves their squares in (W4) unchanged. Lean uses twice the energy in physical units, dividing the magnetic and interface terms by $\mu$. It proves (W10) and weighted half-order control for every $\gamma\ge0$. The vanishing of the form forces both heights, total magnetic perturbation energy and weighted compression to vanish. The theorem contains no assumption on the low modes and no restriction to a finite-dimensional trial space. For the identification with the moving energy in §3 the path construction uses $C^2$ velocities.

## 6. Meaning for the evolution

Take positive constant mass densities on the two plasma regions. The displacement domain starts with smooth compatible motions, common normal velocities at the first face and the free normal velocity at the second. It is dense in the velocity mass space by interior compactly supported tests. For the strain space use $Q_i$, two pressure variations $\pi_i$ and the heights satisfying (W3) and the vacuum response (W2). Give it the quadratic norm from (W4), with $\mu\pi_i^2/(\gamma P_i)$ in place of the compression integrands. Equations (W6), (W9) and (W10) give equivalence to the product norm with half-order heights. This is a closed Hilbert space. For the response condition one uses the bounded lift in §3.

Consider $T\xi=(Q,-\gamma P_i\operatorname{div}\xi_i,f)$. If $\xi_m$ tends to zero in the mass space and $T\xi_m$ converges, the plasma variations vanish distributionally. The normal displacements vanish in $H^{-1/2}$ by integration by parts since the divergences also tend to zero. Hence the limiting heights vanish and the limiting vacuum response vanishes. This proves closability. In mass units weighting the kinetic term by $\mu$, the closed operator and its adjoint give the skew-adjoint generator
$$
 \begin{pmatrix}0&-\overline T^*\\ \overline T&0\end{pmatrix}.
$$
The unitary group supplies the linear weak evolution and the claimed bounds, as in [the graph argument](../../paper/linear-dynamics.tex). The full Lagrangian displacement may have neutral relabellings. The estimate controls the field, pressure, velocity and normal heights.

The [Lean construction](../../PlasmaLean/Design/CircularMovingGraphWallEvolutionPhysical.lean) starts with the mass space and the displacement completion for the sum of mass and form. It constructs the unique two-sided weak wave evolution, its energy conservation and estimates on the volume and surface observables. Passing to the [unshifted energy completion](../../PlasmaLean/Design/CircularMovingGraphWallEvolutionIsometry.lean) quotients out the null directions and gives a strongly continuous group of surjective linear isometries. The initial strains in this statement arise from the displacement completion. The proof concerns linear unforced ideal dynamics.

## 7. Selecting a single winding and pulse

The order of the existential choices matters. The [selection theorem](../../PlasmaLean/Design/CircularMovingGraphBurnJointFamily.lean) exposes this order. Its [ByNarrowing](../../PlasmaLean/Design/CircularMovingGraphReferenceExistence.lean) hypothesis is a condition achieved by an open collar of the first face, depending on that face and the amplitude. Its ByTracing hypothesis then uses the chosen pair and the protected compact region. The conclusion retains the same weak equilibrium family with the additional requirement. Both hypotheses are [proved in Lean](../../PlasmaLean/Design/CircularMovingGraphWallSelect.lean). The formal proof uses [closed tests and quantitative error absorption](../../PlasmaLean/Design/CircularMovingGraphWallBuffer.lean) in place of the subsequence argument in §5. It bounds the actual jump integrals and keeps a positive multiple of the squared reference heights on the left of (W10).

1. Choose a positive reference bound $\tau$ for the individual inner period divided by $\mu$. In the proof of [the cancelling jumps](../../PlasmaLean/Design/CircularMovingBaseJumpStack.lean), after fixing the amplitude and first face, impose the additional open collar restriction from (W5). The [return construction](../../PlasmaLean/Design/CircularMovingCancellation.lean) works in any such neighbourhood. Retain the chosen second face and the reference interior. This gives the stack for [the exterior construction](../../PlasmaLean/Design/CircularMovingGraphReferenceExterior.lean). Choose $b$ in §5 also less than half the tubular radius and half the distance from $\overline O$ to the complement of the protected interior at the reference.
2. Impose the open accuracy needed for (W9) **before** selecting the coil mounts. The [winding theorem](../../PlasmaLean/Design/CircularMovingGraphCoilPulse.lean) permits an arbitrary [neighbourhood of the graphs and four normalized traces](../../PlasmaLean/Design/CircularMovingGraphNearTraces.lean). After multiplication by the already fixed amplitude, the order-19 graph and order-18 trace norms control the required finite derivatives by Fourier synthesis. Intersect this neighbourhood with the trace condition in [the common-family proof](../../PlasmaLean/Design/CircularMovingGraphBurnJointFamily.lean). Keep its remaining restrictions, including those for the interior tori. Shrink the graph tolerance to retain the margin inside $K$ for the fixed wall. The small ambient map of §5 is used only in the perturbation estimate. Nothing there needs a quantitative bound on another map returned by the winding theorem.
3. Fix one sufficiently small **positive** winding thickness and the simultaneous witnesses of that proof. The [two marked tori](../../PlasmaLean/Design/CircularMovingGraphPulseSpatial.lean) have the stated embeddedness, current and transform under dilation. The exact jumps, vanishing exterior period and nonzero winding are unchanged. The exterior circulation measures the net plasma current by Ampère’s law with the tangential jumps included. A meridional disk can be taken just outside the outer face in the coil-free region. Tangency and curl-free side fields allow the contour to approach the face. The field is bounded on the vessel and nonzero on a set of positive volume by continuity and the independent traces. This proves the claim on $\beta$. There is no amplitude-uniform lower bound asserted.
4. Dilate this fixed configuration by $x'=Lx$ as in [N-467, §3](circular-reacting-coil.md). Taking $\xi'(Lx)=L\xi(x)$ gives $Q'_i(Lx)=Q_i(x)$ and $f'_j(Lx)=Lf_j(x)$. Curvature scales by $1/L$, so every term of (W4) scales by $L^3$. Fluxes scale by $L^2$ and the correspondence is bijective on variations. Thus [(W10) persists](../../PlasmaLean/Design/CircularMovingGraphWallScaleStable.lean). In physical variables the change of time is $t'=Lt$. Indeed $\xi'(t',Lx)=L\xi(t'/L,x)$ preserves velocity, so the kinetic and potential energies acquire the same factor $L^3$. This carries the weak dynamics to each dilation. The Lean time evolution is stated on the original displacement space. The constant bounding height mass by magnetic energy changes, since each squared height integral scales by $L^4$. Exterior cancellation is exact at each scale. Individual sheet periods can grow like $L\tau$.
5. Now the wall gap $Ld$ exceeds the flight range in ten seconds and the $O(L^{2/3})$ measuring collar for every sufficiently large $L$. There is no thin-gap limit taken during the kinetic proof. Apply [N-467](circular-reacting-coil.md) to this very field, with the source modification proved in [N-469, §5](circular-retained-helium.md). Use the common solution and diagnostics of [N-468, §§1–5](circular-spatial-performance.md), including its definition of electric and kinetic flux observations. In particular all scalar radial electric readouts come from the same three-dimensional Poisson solution. The harmonic control cuts used to measure transport may cross magnetic lines.

The specified core is buffered inside the inner pressure face and the measured edge has the stated finite resolution. There is no pointwise lower density imposed at the outer discontinuity. Charge the initial preparation, use the actual reaction and transfer histories with the positive prefix margin of N-469, and put the extracted energy in isolated distributed reservoirs. Their capacity over the interval can be fixed before choosing a history from the uniform local source bounds of N-466. Take a source-free insulated wall initially at 300 K. The eventual vacuum margin exceeds even the flight range of the stipulated free photons. With zero incident material heat and no electromagnetic dissipation the constant temperature and zero flux solve this ideal thermal problem. These realize the wall inequalities. The reservoirs absorb energy in the kinetic model and are external to this material problem. They provide **no** electrical credit.

This proves the stated model theorem. It is also possible to use the older N-468 pulse with its own assumptions and gain 13. The free-exterior minimum from [the weak coil theorem](../../PlasmaLean/Design/CircularMovingGraphCoilWeak.lean) can be smaller than the fixed-wall minimum, so its remaining finite sign test is still open. The model provides no practical scale, lower bound on magnetic advantage, pulse-cycle heat disposal, physical mechanism for the cooling exceeding 159.65 keV per initial electron, or robust component and operating margins. The existence of a device meeting those stronger requirements does not follow.
