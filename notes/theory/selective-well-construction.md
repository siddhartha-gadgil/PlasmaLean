# Selective bounce action on a winding torus and a force-balance obstruction

| Field | Value |
|---|---|
| ID | N-selective-well-construction |
| Title | Selective bounce action on a winding torus and a force-balance obstruction |
| Kind | Construction and obstruction |
| Addresses | Q-37(b), Q-38, G-10, G-1 |
| Depends on | N-217 and N-220 for motivation and comparison |
| Dependency requirement | None for the geometric proofs. Tracking a particle requires a supplied action-error law and a persistent trapped branch. |
| Produces | Periodic compatibility test, smooth irrational construction, analytic approximation, radial derivative margin, normal-current obstruction |
| Difficulty | Research. Enforcing equilibrium while changing field-line geometry remains open. |
| Status | Proof-ready, informal mathematics in sections 1–6 |
| Lean evidence | None for the new claims |
| Audit evidence | Not audited |
| Last updated | 2026-12-21 |

**Conclusion.** Exact shallow selectivity survives dense winding of the lines in a smooth, divergence-free Euclidean field. One can enforce a strict maximum-$J$ derivative in the chosen coordinates at the same time. The round helical realization fails even the surface current condition for static scalar-pressure equilibrium. A change in its radial profile cannot fix that failure. The construction separates a question about wells from a question about forces.

## 1. The constraint from closing a well

Use model units, $0<m_0<a<H$, field strength $b$, arclength $l$, turning height $y=E/\mu$ with fixed $\mu>0$, and one-way action
$$
A(y)=\int_{b<y}\sqrt{y-b}\,dl
$$
in one cell between successive peaks of height $H$. Write $W(x)$ for the length in this cell below $x$ and $Tf(x)=\int_{m_0}^x f(u)/\sqrt{x-u}\,du$. The full bounce action is $J=2\sqrt{2m\mu}\,A$ for particle mass $m$. Assume one Morse minimum at $m_0$ and strictly monotone regular slopes between Morse extrema.

Layer cake gives $A=TW/2$. Interchanging integrals and substituting $u=v+(x-v)\sin^2 t$ in the inner integral gives $T^2 f=\pi\int_{m_0}^x f$. These identities also apply to signed differences by absolute integrability. Thus differences $d$ of actions supported in $[m_0,a]$ force
$$
\Delta W(x)=\frac{2}{\pi}(Td)'(x)
=-\frac1\pi\int_{m_0}^a\frac{d(u)}{(x-u)^{3/2}}\,du\quad(x>a).
$$

**Periodic obstruction.** Compare two smooth periodic profiles with any finite number of such cells per period, using the *sum* of the actions over each period. If the sums agree for $a<y<H$, they agree for all $m_0<y<H$. Indeed the displayed tail for the total widths is analytic through $H$. But the total width at $H-t^2$, $t>0$, equals the period minus a sum of smooth odd germs in $t$. At each peak use a signed local coordinate $z$ with $b=H-z^2$, so the excluded length is $l(t)-l(-t)$. Hence all positive even derivatives of the width difference in $t$ vanish at zero. Its analytic expansion in $t^2$ must be constant. By analytic continuation the integral tail is constant on $(a,\infty)$, and tends to zero at infinity. Expanding at infinity gives every polynomial moment of $d$ zero, so continuity and polynomial approximation give $d=0$. The periods agree too. In particular a smooth one-cell periodic profile cannot have a nonzero deep action difference and exact shallow equality. For multiple cells the deep differences must cancel in the sum. This argument requires smoothness at the seam even when the interior profile is nonanalytic.

## 2. A construction satisfying the seam constraint

Fix a period length $L>0$ and baseline $b_0(u)=m_0+(H-m_0)\cos^2(\pi u/L)$ on $[0,L]$. Choose a nonzero smooth bump $d$ compactly supported in $(m_0,a)$ and put $F=(2/\pi)(Td)'$. This is smooth up to both ends by convolution with the locally integrable half-power kernel after extending the bump by zero. It vanishes near the floor. Commuting differentiation with $T$ on functions vanishing near the floor gives $TF/2=d$.

Index consecutive cells by a circle label $\alpha$ advancing by $\omega$ at every return. Put $g(\alpha)=\cos\alpha$. In a cell replace the baseline arclength coordinate by
$$
l=u+\epsilon F(b_0(u))
\begin{cases}
g(\alpha), &0\le u\le L/2,\\
g(\alpha+\omega), &L/2\le u\le L,
\end{cases}
\qquad b(l,\alpha)=b_0(u).
$$
Add $kL$ to both arclength origins at cell $k$. Take $0<|\epsilon|\|(F\circ b_0)'\|_\infty<1/2$. This gives a smooth increasing diffeomorphism along the entire infinite line. The shift vanishes around minima and the two prescriptions coincide smoothly across each peak because the next label is $\alpha+\omega$. At the turning points the width changes by $\epsilon F(x)[g(\alpha+\omega)-g(\alpha)]$, giving exactly
$$
A(y,\alpha)=A_0(y)+\epsilon d(y)[g(\alpha+\omega)-g(\alpha)].
$$
Thus the shallow defect vanishes. The deep peak-to-peak variation in label is $4|\epsilon d(y)\sin(\omega/2)|$. Choose $\omega$ nonzero modulo $2\pi$. Over any consecutive block the perturbations telescope, as required for rational closure. Several disjoint bands and different label harmonics may be superposed by adding the shifts with total derivative norm below one. Modes invariant under the return disappear. The label average of the perturbation vanishes.

**Analytic approximation with a derivative budget.** Denote the entire arclength shift by $S(u,\alpha)$, including $\epsilon$. On the quotient $(u+L,\alpha)\sim(u,\alpha+\omega)$ it is smooth. In periodic coordinates $(u\bmod L,\alpha+\omega u/L)$ approximate by real Fourier polynomials $S_n$ in $C^2$ (smoothness gives absolute convergence of differentiated series by repeated integration by parts). Use the same reparametrization $l=u+S_n$ for large $n$, so the extrema and critical values persist. For $D=1$ or $\partial_\alpha$,
$$
|D(A_n-A)|\le L\sqrt{H-m_0}\,\|D\partial_u(S_n-S)\|_\infty.
$$
Indeed the integrals in $u$ have fixed turning limits and Jacobian $1+\partial_u S_n$. This bound is uniform up to the separatrix for the action and label derivative, without claiming uniform bounce times. It permits an arbitrarily small shallow derivative while keeping at least half the variation at any fixed deep height with $d(y)\ne0$. Each approximant is analytic by the inverse function theorem. Exact shallow selectivity in an analytic single regular cell would instead imply full equality by the identity theorem (compare N-220). No common complex extension bound is asserted.

## 3. Embedding and a radial derivative

Use standard circular torus coordinates $(R,\phi,Z)=(R_0+r\cos s,\phi,r\sin s)$ with $0<r_0<R_0$. At $r=r_0$ impose $\phi=\alpha+N(s-s_*)$ for $N>0$ irrational and $s_*=\pi/2$. Let
$$
h_0(s)=\sqrt{r_0^2+N^2R^2},\qquad
l(s)=\int_{s_*}^s h_0(v)\,dv,\quad L=l(s_*+2\pi),\quad\omega=2\pi N.
$$
Here $R$ is evaluated at $r_0$. The construction descends to a positive smooth function $b_*(s,\alpha)=b(l(s),\alpha)$ on this torus by the seam identity. The lines are dense, with poloidal turns per toroidal turn $1/N$.

Define neighboring surfaces by
$$
f=\frac{h_0}{r_0 R b_*},\qquad
r(\psi,s,\alpha)=r_0+f(s,\alpha)(1-e^{-K\psi})/K,\qquad K>0 .
$$
For a thin shell $r_\psi=f e^{-K\psi}>0$ and $0<r<R_0$. Use $\mathbf B=\nabla\psi\times\nabla\alpha$ with globally defined closed differential $d\alpha=d\phi-N\,ds$. This smooth field is solenoidal and follows the prescribed lines on each surface. The absolute volume Jacobian is $rRr_\psi$ by triangular change of variables. Consequently
$$
h=|\partial_s X|_{\psi,\alpha}=\sqrt{r_s^2+r^2+N^2 R^2},\qquad
b=|\mathbf B|=\frac{h}{rRr_\psi},\quad b|_{\psi=0}=b_* .
$$
Here $X$ denotes the Euclidean position and $R$ now uses the actual $r$. For the analytic approximants the same formulas give analytic fields.

At zero set $P=\partial_\psi\log h=f(r_0+N^2R\cos s)/h_0^2$ and $Q=\partial_\psi\log(rR)=f(1/r_0+\cos s/R)$. Both are independent of $K$. Then $b_\psi=b_*(K+P-Q)$. Take
$$
K>\|P-Q\|_\infty+\frac{2(H-m_0)\|P\|_\infty+\eta}{m_0},\qquad\eta>0.
$$
At fixed $E,\mu,\alpha$ on every regular cell at $\psi=0$,
$$
A_\psi=\int_{s_-}^{s_+}\frac{h_0[2P(y-b_*)-b_\psi]}{2\sqrt{y-b_*}}\,ds
\le -\frac\eta2\int_{s_-}^{s_+}\frac{h_0\,ds}{\sqrt{y-b_*}}<0.
$$
Moving endpoints contribute zero. To justify differentiation, factor $y-b=(s-s_-)(s_+-s)c$ with $c$ smooth positive by simple roots, map to a fixed interval and integrate the coordinate-change term by parts. The square root vanishes at the ends and its derivative is integrable. On a compact interior height band the same factorization gives smooth parameter dependence, so the strict bound persists uniformly on a thinner shell. The sign is in the specified Clebsch coordinates, with $\psi$ increasing outwards. On a non-omnigenous branch a radial relabeling of $\alpha$ can alter this derivative. No claim about microstability follows.

## 4. A force-balance failure with a pointwise lower bound

A scalar pressure equilibrium with pressure constant on this torus requires $(\nabla\times\mathbf B)\cdot n=0$ there. Indeed the normal current crossed with a tangent nonzero field would exert tangent force. The same necessity follows for any continuous differentiable scalar pressure in equilibrium because the lines are dense and $\mathbf B\cdot\nabla p=0$.

Up to an orientation sign the restriction of $\mathbf B\cdot dX$ to the round surface is
$$
b_* h_0\,ds+b_* C\,d\alpha,\qquad C=NR^2/h_0.
$$
Its exterior derivative divided by the area Jacobian $r_0 R$ gives normal curl up to sign. At $s=s_*,\alpha=\pi/2$ the shift is zero and $b_*=H$ is a surface maximum, so both first derivatives vanish. Thus
$$
|(\nabla\times\mathbf B)\cdot n|
=\frac{H |C'(s_*)|}{r_0R_0}
=\frac{H N(2r_0^2+N^2R_0^2)}{(r_0^2+N^2R_0^2)^{3/2}}>0.
$$
This survives $C^1$ approximation with at least half this value for all sufficiently close fields and rules out arbitrarily close vacuum approximation in $C^1$. Even uniform approximation on the surface by vacuum fields fails by circulation around a small rectangle where the derivative has fixed sign.

Moving the phase alone cannot cure this. Vanishing normal curl implies $\partial_s(C b_*)=\partial_\alpha(h_0 b_*)$. At every common global maximum this forces $C'=0$, hence $s=0$ or $\pi$ modulo $2\pi$. The connected peak curve in section 2 would have to be one of these circles, with constant $b_*=H$ there. The transport equation for $w=C b_*$ is $w_s=(h_0/C)w_\alpha$. Constant data on either circle propagate to constant $w$ everywhere along its characteristics. Therefore $b_*$ would be independent of label, contradicting the nonzero deep variation. This obstruction uses the prescribed helical directions and metric. It does not exclude other shapes or directions.

## 5. Finite-time consequence and its cost

Fix a compact regular height band and a single continued cell, initial radius $\psi_0=0$, and constants $M>0$, $D\ge0$ with $-J_\psi\ge M$ on the shell $|\psi|\le\rho$ and $\operatorname{osc}_\alpha J(0,\alpha)\le D$ uniformly on the band. Section 3 provides $M$ for fixed positive mass and magnetic moment. Section 2 gives $D=0$ in the smooth shallow band and the analytic case costs at most twice the uniform action approximation error times $2\sqrt{2m\mu}$. Suppose a continuous trajectory has fixed $E,\mu$ and, up to first exit and time $T$, satisfies
$$
|J(\psi(t),\alpha(t))-J(0,\alpha(0))|\le e_0+e_1 t,\qquad e_0,e_1\ge0.
$$
Subtract and add $J(0,\alpha(t))$ and integrate the radial derivative at fixed current label. Then
$$
|\psi(t)|\le (D+e_0+e_1 t)/M .
$$
If the numerator at $T$ is strictly below $M\rho$, first exit through either radial boundary is impossible. In the ideal reduced system $(\dot\psi,\dot\alpha)=c(t)(J_\alpha,-J_\psi)$ the action error vanishes by cancellation. With additive errors $(u,v)$ bounded by $U,V$, take $e_0=0$, $e_1=U\|J_\psi\|_\infty+V\|J_\alpha\|_\infty$. This allows arbitrarily many label turns. It does not control separatrix crossing, collisions, a time-dependent electric potential, loss on untracked branches or the error of averaging actual guiding-centre dynamics. Increasing $K$ can shrink the usable shell. The physical radial displacement must use the actual map in section 3.

## 6. Sources, checks and next test

- [Helander et al., §3.2](https://arxiv.org/html/2405.07085v1) and [N-217](helander-positive-er-assessment.md) motivate the selective Abel inverse. The transport argument about a positive radial electric field needs separate species-dependent kinetic coefficients. The two action budgets here do not determine those coefficients or an ambipolar root.
- [N-220, claims 33–39](plasmalean-proofs-assessment.md) records prior smooth realization and analytic approximation in the supplied source. The present argument derives its own seam, derivative and equilibrium checks. No priority claim is made. [MirrorSublevelInverse](../../PlasmaLean/Theory/Kinetic/MirrorSublevelInverse.lean) gives a related full-height inversion in different normalization.
- [Rodríguez, Helander and Goodman, §§1–2](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/maximumj-property-in-quasiisodynamic-stellarators/4691B14FC2713173CD8AB2490649761A) motivate the radial sign. Their quasi-isodynamic physics has extra hypotheses. [Velasco et al.](https://doi.org/10.1103/PhysRevLett.133.185101) consider piecewise constant action. The deep defects here instead vary smoothly with label.

The proofs are informal. The first algebraic formalization target is section 5. The next geometric test is to vary the winding direction and enforce closedness of the tangent field one-form *before* selecting wells. For a prescribed surface metric this requires a closed one-form of specified norm, with its dual trajectories also furnishing the arclength data. Satisfying closedness alone does not extend the surface to vacuum or MHD equilibrium. The present family is excluded as a direct input to exterior coil realization.
