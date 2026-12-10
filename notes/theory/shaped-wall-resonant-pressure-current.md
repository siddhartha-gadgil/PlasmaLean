# Pressure-driven current on the two marked tori of the shaped wall

| Field | Value |
|---|---|
| ID | N-295 |
| Kind | Necessary current response, resonance test and weak equilibrium comparison |
| Addresses | G-1, G-4, G-8, Q-39 |
| Depends on | N-220 for the physical vacuum field, packet and two KAM marks, N-237 for the magnetic-time expansion, N-251 and N-252 for pressure and period compatibility |
| Dependency requirement | For the marked-current test, a regular scalar pressure gradient on one torus with the actual N-220 magnetic trace, or a differentiable equilibrium continuation from that vacuum. For the rational test, a regular leaf with a forward straightened section rotation and the indicated repeat symmetry. |
| Produces | A necessary nonconstant parallel current on each active original mark, a billionth-order selection rule for rational transforms between the marks, a logarithmic absolute-current exclusion when an actual resonant coefficient is present, and an exact cylindrical comparison with arbitrary continuous pressure. |
| Status | The geometry and force reduction are manuscript proofs. Lean checks the section and Fourier integration, resonance arithmetic, marked-current inequalities, logarithmic current cost, pressure flattening, removable divisor and cylinder pressure formula. |
| Last updated | 11 December 2026 |

**A smooth pressure gradient on either original marked torus requires a parallel current with a definite poloidal profile.** In the weak-shaping limit its oscillating part is a cosine. After allowing any mean current, its peak magnitude is at least \(2/\iota-o(1)\) times the mean absolute normal pressure gradient divided by the reference guide strength. The two limiting factors are \(8\sqrt2\) and \(2\sqrt2\). This holds for an exact smooth equilibrium retaining just the field trace on that torus. It also gives a necessary first variation for a smooth pressure continuation of the original vacuum. The degree-five wall packet does not establish a singular current on a rational leaf of an unknown finite-pressure continuation. [Marked field and winding construction](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md) · [Lean reductions](../../PlasmaLean/Design/ResonantPressureCurrent.lean)

## The magnetic travel time enters the current equation

Take smooth static MHD, \(\nabla\cdot B=0,\ \nabla\times B=\mu_0 J,\ J\times B=\nabla p\). On a regular invariant torus write \(Z=B/|B|^2\) and \(J=Z\times\nabla p+\sigma B\), where \(\sigma=J\cdot B/|B|^2\). Current continuity gives \(B\cdot\nabla\sigma=-\nabla p\cdot\operatorname{curl}Z\). The same equations hold for \(J_1,p_1\) linearized at a vacuum guide \(B=H\) with constant pressure. [Newcomb, *Magnetic Differential Equations*](https://doi.org/10.1063/1.1724405)

Use section angle \(u\) in radians and physical cell coordinate \(s\), each cell having length \(2\pi\) in unit minor-radius coordinates. There are \(N\) cells per full circuit. The suspension of the marked section circle gives \(B=c(X_s+\iota X_u/N)\) on its torus, \(c=ds(B)>0\). Let \(D=\partial_s+(\iota/N)\partial_u,\ A=|X_u\times X_s|,\ n=X_u\times X_s/A,\ z_u=Z\cdot X_u\). All signs below refer to this oriented \(n\). The normal pressure gradient is \(\gamma=\partial_n p\). Since \(B\cdot\nabla p=0\) and \(\partial_n(B\cdot n)=-\operatorname{div}_T B\), its first normal derivative gives \(D(\gamma/(Ac))=0\). At an irrational mark this says \(\gamma=CAc\) for a single constant \(C\); an active mark has \(C\ne0\). The surface curl identity \(A\,n\cdot\operatorname{curl}Z=\partial_u(Z\cdot X_s)-\partial_s z_u\) and \(Z\cdot X_s+(\iota/N)z_u=1/c\) then give

\[
 Dg=-\partial_u(1/c),\qquad g=\sigma/C-z_u .
\]

Only the tangential trace of \(B\), solenoidality and smooth force balance near the mark enter. In particular, \(J\) may arise from changes in off-surface derivatives of \(B\) even when its trace equals \(H\). For such an exact equilibrium the right side is cell periodic. The difference of \(g\) under translation by one cell is invariant under the dense flow, hence constant. Its \(N\) translations sum to zero, so \(g\) itself repeats. No symmetry of off-surface current was imposed. For the linearized statement use \(B=H\), \(C\) from \(p_1\), and \(\sigma=J_1\cdot H/|H|^2\) instead. [Surface derivation in signed distance](../reasoning/2026-12-10-shaped-wall-equilibrium/pressure-continuation.md)

Let \(\tau(u)=\int_0^{2\pi}c(u+\iota s/N,s)^{-1}\,ds\) be the **magnetic time** for one cell; physically this is \(\int dl/|B|\). On the section \(s=0\),

\[
 g(u+\delta)-g(u)=-\tau'(u),\qquad \delta=2\pi\iota/N .
\]

With \(\hat f_m=(2\pi)^{-1}\int f(u)e^{-imu}\,du\), the exact mode equation is \((e^{im\delta}-1)\hat g_m=-im\hat\tau_m\). It constrains Fourier coefficients of the actual travel time in the straight section coordinate. A raw boundary mode and a magnetic strength mode need not give this same coefficient.

## A nonzero current coefficient on the actual marks

For the N-220 physical metric \(dx^2+dy^2+(1+x/N)^2ds^2\), the harmonic potential is \(s+\epsilon f+\epsilon^2g_2+O(\epsilon^3)\) in fixed cell norms. Starting at \(X=(x,y)\), the transverse trajectory is \(X+\epsilon Z_1(s)+O(\epsilon^2)\), where \(Z_1'=\nabla_\perp f\), \(Z_1(0)=Z_1(2\pi)=0\). Integrate \(d\tau/ds=(1+x(s)/N)^2/\partial_s\Phi(X(s),s)\) and integrate \(-\nabla_\perp f_s\cdot Z_1\) by parts. This gives

\[
 \tau(X)=2\pi[1+2x/N+\epsilon^2 D_0(|X|)]+O(\epsilon^3),\qquad
 D_0=\langle f_s^2+|\nabla_\perp f|^2\rangle_s .
\]

The actual first packet has one helicity at each nonzero longitudinal frequency, \(j=1\) for the odd frequencies through 25 and \(j=2\) for the even frequencies through 26. Thus its quadratic mean \(D_0\) is radial. The second packet contributes a derivative with zero longitudinal mean. The physical bend produces the \(2x/N\) term. On each fixed-frequency KAM section, choose the poloidal origin so \(X_\epsilon(u)\to r_*(\cos u,\sin u)\) in \(C^1\). Here \(r_*\) is in \((15/32,31/64)\) or \((33/64,17/32)\). The one-cell map advances the same \(u\) by \(\delta\) in the physical lift. Since \(N\epsilon^2\to L=2^{-37}\), multiplying the radial term by \(N\) leaves a constant to leading order on the circle, while \(N O(\epsilon^3)\to0\). Consequently

\[
 N\hat\tau_1\longrightarrow 2\pi r_*,
 \qquad N(e^{i\delta}-1)\longrightarrow 2\pi i\iota,\qquad
 \widehat{z_u}_1\longrightarrow0 .
\]

The last limit uses \(X_u\) in the section and the vanishing transverse guide components there. Therefore \(\widehat{\sigma}_1/C\to-r_*/\iota\) for every family of active responses, independently of the undetermined mean parallel current. The limiting absolute coefficients exceed 2.65 and 0.729 on the respective normalized marks. A finite-device check needs just \(N|\hat\tau_1|\ge0.99(2\pi r_*)\) and \(|\widehat{z_u}_1|\le0.01\). Lean's chord estimate gives lower bounds 2.60 and 0.71 for \(|\widehat{\sigma}_1/C|\) under these tolerances. The geometric estimates imply them for sufficiently small \(\epsilon\); no explicit shaping threshold has been certified. [Full-clock expansion and fixed-frequency section parametrization](../reasoning/2026-12-10-shaped-wall-equilibrium/shaped-sheet-curvature.md) · [Packet and twist intervals](../reasoning/2026-12-09-shaped-wall/packet-certificate.md)

## Construct the complete surface response

For both prescribed quadratic irrational marks, \(|m\iota-p|\ge1/(192|m|)\) for every integer \(p\) and nonzero integer \(m\). Apply this with \(p=Nn\) nearest to \(m\iota\) among the multiples of \(N\). Set \(x=\operatorname{dist}(m\iota/N,\mathbb Z)\). Then \(x\le1/2\), \(192N|m|x\ge1\), and \(2\sin(\pi x)\ge4x\). Every nonzero mode of the zero-mean solution on the section is given explicitly by

\[
 \hat g_m=\frac{-im}{N(e^{im\delta}-1)}\,\widehat{N(\tau-\langle\tau\rangle)}_m,\qquad
 \left|\frac{m}{N(e^{im\delta}-1)}\right|\le48m^2 .
\]

The two-derivative loss is uniform in the repeat count. In the one-dimensional Sobolev norm the multiplier maps \(H^{s+2}\) to \(H^s\) with norm at most 48. The normalized roof converges to \(4\pi r_*\cos u\) in as many fixed derivatives as selected initially for the marked KAM circle. The inverse of its error therefore tends to zero in \(H^s\), and the multipliers of the two surviving modes have explicit limits. For any fixed \(k\) choose \(s>k+1/2\) and enough input regularity. Since \(z_u\to0\) in the same fixed norm,

\[
 \frac{\sigma-\langle\sigma\rangle_u}{C}
       \ \longrightarrow\ -\frac{2r_*}{\iota}\cos u
       \quad\hbox{in } C^k\hbox{ on the marked section.}
\]

Integration along one cell extends \(g\) off the section on that surface; the difference equation makes the endpoints agree. This constructs the smooth surface solution up to an additive constant. It does not construct the normal derivatives of an ambient Ampère field.

On the section \(Ac=r_*+o(1)\) and \(|B|=1+o(1)\) uniformly in normalized units. For any real offset \(b\), the maximum of \(|b-d\cos u|\) is at least \(|d|\), and its angular mean is at least \(2|d|/\pi\): the integral is even and convex in \(b\), hence minimized at zero. Multiplying by \(\min|B|\) gives the following SI bounds for \(J_\parallel=J\cdot B/|B|\) and \(G=\langle|\partial_n p|\rangle_u\), even when the mean of \(\sigma\) depends arbitrarily on shaping:

\[
 \max_u |J_\parallel|\ \ge (2/\iota-o(1))\,G/B_*,
 \qquad \langle|J_\parallel|\rangle_u\ \ge (4/(\pi\iota)-o(1))\,G/B_* .
\]

At \(G=10^5\) Pa/m and \(B_*=5\) T, the inner and outer marks require peaks exceeding 226,000 and 56,500 A/m² and means exceeding 143,000 and 35,900 A/m², respectively, for sufficiently weak shaping. The averages use the straight section angle. A flux-function \(\sigma\) is excluded on either active mark. The C1 cap measures **signed enclosed toroidal current** by meridional circulation. It does not bound this oscillation. A field equalling the original trace on the mark retains its original circulation there. Preserving the marked set and transform alone permits another field trace and another travel time.

## What rational surfaces do and do not force

Consider a proposed smooth, symmetry-preserving, forward-transverse family of nested leaves. The one-cell map on a flux-labelled annulus preserves the magnetic section area \(w(t,\theta)\,dt\,d\theta\) and the label \(t\). Integrating the positive density \(w(t,\cdot)\) around the section supplies an angle in which the map is a rigid rotation. At full-device transform \(\iota=p/q>0\) in lowest terms, the one-cell rotation is \(p/(Nq)\) turns in the selected lift. Its order is \(Q=Nq/\gcd(N,p)\). The period for one closed physical field line is the sum of \(Nq\) cell times; its poloidal dependence consists precisely of the multiples of \(Q\). At a regular rational leaf \(C=\gamma/(Ac)\) can depend on the closed line, but \(DC=0\). Dividing by the nonvanishing \(C\) gives the same equation for \(g\) on that leaf. Summing around a physical closed orbit forces the derivative of its total magnetic time to vanish. Consequently a nonconstant total time, equivalently any nonzero \(\hat\tau_{\ell Q}\) with \(\ell\ne0\), excludes an active pressure gradient. [Closed-line compatibility and signed current periods](shaped-wall-poloidal-current.md)

For any such rational leaf **between the two specified transform values**, an exact nonconstant resonance satisfies \(m\iota=N|n|\), \(|n|\ge1\). The embedded N-220 wall requires \(N\ge1{,}013{,}916{,}310\). With \(\iota\le\sqrt2/2\) this gives \(|m|>1{,}430{,}000{,}000\). For example the order at \(1/2\) is \(2N\). This is a frequency-selection rule, not a claim that the high coefficient is nonzero or negligible. The boundary's 26 first-order modes and quadratic poloidal orders through four cannot, by themselves, certify a genuine resonant coefficient of the unknown straightened roof. A smooth finite-pressure equilibrium can break repeat symmetry. N-220 establishes two specified irrational tori and twist in the limiting section map; it supplies no smooth filling of both collars by rational invariant tori. [Geometric repeat bound](shaped-wall-size-bound.md)

On a symmetric regular annulus the straightened pressure-gradient factor \(C\) is a surface constant if the regular irrational leaves are dense, by smooth continuation from them. At a simple crossing with nonzero pressure-driven numerator \(m C\hat\tau_m\), the divisor vanishes linearly in label distance \(x=|t-t_*|\). A bounded geometry term \(z_u\) cannot cancel a \(1/x\) singularity. More precisely, if \(|d(x)j(x)|\ge A>0\) and \(|d(x)|\le D x\) on one side, \(D\int_a^b|j(x)|\,dx\ge A\log(b/a)\). A finite signed sheet at the resonant leaf cannot remove this one-sided divergence of absolute current in a regular collar with uniformly nonsingular coordinates. A principal value is more singular than a finite Radon current. If the numerator vanishes at the same simple divisor, their quotient instead has the derivative ratio as its radial limit. That one mode needs only a zero of its numerator, without an open pressure plateau. Infinite mode sums, higher smoothness, field reconstruction and Ampère's law on the true device remain separate conditions. [Huang et al., pressure-gradient-driven singularity analysis](https://arxiv.org/abs/2303.02107)

## Flattening pressure and an exact comparison

A continuously differentiable pressure with zero radial derivative on a dense set is constant throughout that interval. Therefore an instruction to flatten the slope at **every** rational in a sheared annulus cannot produce a classical \(C^1\) pressure drop. The same conclusion holds if a dense subset of rational leaves has independently certified nonzero resonant forcing. Flattening only at finitely many confirmed obstructions need not remove all pressure variation. A smooth derivative cannot be nonzero only on a nowhere-dense Cantor set. A fat Cantor set \(F\) instead gives a *Lipschitz* pressure \(p(t)=p(a)-\int_a^t{\bf1}_F(s)\,ds\) and can carry a positive drop. A singular Cantor staircase and a sum of actual pressure jumps use different distributional derivatives. [Kraus and Hudson, fractal pressure gradients in a cylindrical equilibrium](https://arxiv.org/abs/1709.10446)

An exact comparison illustrates the missing geometric condition. Take a straight Euclidean periodic cylindrical annulus of length \(L_z\) and prescribe a smooth nonconstant transform \(\iota(r)\). Set \(b(r)=2\pi r\iota(r)/L_z\), \(B_\theta=b B_z\), \(S=|B|^2\), \(Y=S+2\mu_0p\) and \(a(r)=2b^2/[r(1+b^2)]\). The radial component of distributional stress balance is exactly \(Y'=-aS\). For \(F(r)=\exp\!\int_{r_0}^r a\), its solution is

\[
 Y(r)=\frac{Y_0+2\mu_0\int_{r_0}^r F(s)a(s)p(s)\,ds}{F(r)},\qquad
 B_z=\sqrt{(Y-2\mu_0p)/(1+b^2)}.
\]

On a compact annulus choose \(Y_0\) large enough to keep the radicand positive. Every continuous pressure is allowed, including the fat-Cantor primitive; for bounded piecewise constant pressure \(Y\) is absolutely continuous and total pressure is continuous across every jump. At fixed smooth positive pressure even rational transforms are unproblematic because magnetic travel time is independent of poloidal angle. For singular BV data use the divergence of the stress tensor: a product of a discontinuous field with a distributional curl has no canonical meaning. This comparison has cylindrical symmetry. On the original shaped wall, the N-236 stepped solution uses a free interface, pointwise total-pressure matching and a supported exterior winding. Assigning jumps to arbitrary rational surfaces establishes none of those jump conditions. The result above gives an exact current requirement for active original traces and a way to falsify a specified weak continuation; the remaining rational geometry does not decide existence of a smooth finite-width equilibrium on the original wall. [Actual shaped-wall sheet construction](shaped-wall-invariant-sheet.md) · [Formal jets at a single marked torus](shaped-wall-warped-pressure-jet.md)
