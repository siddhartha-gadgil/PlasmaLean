# From two magnetic jumps to a finite kinetic gas and a nonlinear stability test

## 1. Scope of the transfer

Start from one fixed sharp solution of the supplied Gadgil–Pingali manuscript, with all its regularity and wall hypotheses. Use its (5.10) for the particular lifts (5.1), including the original labels and small $r_4$, finite $r_7$ hypotheses, only where indicated. This is a mathematical comparison conditional on that input. No verification of the manuscript's formal dependencies is assumed here. Keep the 21 December brief, fixed47, fixed48 and all joint tests.

There are two difficulties even after a convolution. The Maxwell variance can have a negative tangential stress. Also an energy error small in volume at launch need not be small compared with a disturbance energy. The construction below repairs both problems. On prescribed **fixed collar** graph lifts with transported flux and cotangent particle momenta it gives an $H^1$ lower on the energy increment of a diffuse kinetic gas, uniform as the smoothing width tends to zero. The claim depends on these particular variations. It does not extend the manuscript's minimum for arbitrary rearrangements to a kinetic evolution. The lift is a phase-volume preserving comparison, and has no status as a control.

## 2. Inputs and their local form

Write $T(B)=(|B|^2 I/2-B\otimes B)/\mu$ and $S=P I+T(B)$. Work in the fixed coil-free vessel and smooth with a normalized radial probability $K_h(z)=C_k h^{-3}(1-|z/h|^2)_+^k$, integer $k\ge20$. A fixed smooth positive radial multiplier in the scaled variable on the closed unit ball, followed by renormalization, makes no difference. Use signed distance $d$ to each sheet, positive outwards, $t=d/h$, $n=\nabla d$, $\theta=K_h*{\bf1}_{D_j}$. The collars are disjoint and away from other sources. For a fixed sharp input all constants below can depend on the geometry and field. Write $P_-,P_+$ for the pressures and $b_-,b_+$ for magnetic traces at the closest point.

Use $B_h=K_h*B$ and the divergence-free smoothed total stress with exterior correction. We need the following properties of the resulting preliminary particle stress $P_h^0$.

* In each layer $-1\le t<1$,
$$
 P_h^0=\big(\theta P_-+(1-\theta)P_+\big)I
                 +\theta(1-\theta) T(b_- -b_+)+O(h\theta).
                                                               \tag{A}
$$
The error $O(h)$ alone suffices on the inner sheet.
* In the bulk $P_h^0=P I+O(h^2)$, exactly $P I$ on a smaller core and zero in the exterior vacuum outside the layer. $B_h=B$ everywhere at distance greater than $h$ from either sheet in the vessel. The completed field is unchanged outside the vessel.

Here is an independent way to check these inputs. Choose a smooth enough symmetric reference $S^r$ equal to $S$ through the exterior up to its outer face and equal to the corresponding $S$ in the deep core. In a collar extend $T(B_+)$ from the exterior by a regular extension of $B_+$, writing the extension $b$. Local harmonic potentials with zero normal derivative on the $C^{15}$ faces have the needed one-sided regularity by boundary elliptic regularity. Only finite derivatives are needed. Put
$$
 \Delta H_h=K_h-\delta_0,\qquad
 {\cal L}U=\Delta U-\nabla\operatorname{div}U
 -(\nabla\operatorname{div}U)^t+I\operatorname{divdiv}U .
$$
Take the radial solution supported in the closed $h$-ball. Then $\operatorname{div}{\cal L}U=0$ on symmetric tensors. Set $P_h^0+T(B_h)=K_h*S-{\cal L}(H_h*S^r)$. This is the double curl on the trace reversal with the corresponding sign. All operations are local. The correction is $O(h^2)$ since $\|H_h\|_1=O(h^2)$. Off the layers both exact equalities follow where $S^r=S$ throughout a convolution ball, using the harmonic mean value property on $B$.

In the outer layer, $H_h*\Delta b$ and $H_h*(\Delta-{\cal L})S^r$ are $O(h^2\theta)$. The sources vanish in the exterior. For $t<1/2$ use $\theta\ge c>0$. For $t\ge1/2$ only radii $|z|\ge h/2$ enter, where $|H_h(z)|\le C h^2 K_h(z)$ by two radial integrations from $h$. Thus $B_h=b(x)+\theta(b_- -b_+)+O(h\theta)$ and the corrected total stress is $T(b(x))+\theta(P_- I+T(b_-)-T(b_+))+O(h\theta)$. Subtraction gives (A). Ordinary convolution and the $O(h^2)$ correction suffice at the inner sheet. The same proof applies with a fixed cutoff on the double-curl potential, identically one near the vacuum.

## 3. A compact tangential reinforcement

On $-1\le t<1$, $\theta\asymp(1-t)^{k+2}$ uniformly. In fact, about the nearest point use the tangent graph with normal coordinate $O(|z_T|^2)$ at tangential distance $|z_T|$. In units of $h$, for $1/2<t<1$ the overlap projects into a disk of radius $C\sqrt{1-t}$ with depth at most $C(1-t)$ and the kernel factor is $O((1-t)^k)$. This follows from $|z_T/h|^2+(t-O(h)|z_T/h|^2)^2\le1$. A smaller disk of radius $c\sqrt{1-t}$ and inward depth between $(1-t)/8$ and $(1-t)/4$ gives the reverse bound. For $-1\le t\le1/2$ a uniform patch lies inside. Applying the same upper to kernel derivatives of orders $i=1,2$ costs $C/[h(1-t)]^i$ relative to this volume estimate.

Choose a nonnegative $G$ supported in $[-2,1]$ equal to $(1-t)^{k+2}$ on $[-1,1]$, with a smooth cutoff at the left. Take $\zeta=0$ on $(-\infty,-2]$, $\zeta=1$ on $[-1,\infty)$, smooth and between zero and one. On each collar add the following tensor to $P_h^0$ and call the result $\Pi_h$.
$$
 (I\Delta-D^2)\psi,\qquad
 \psi=A h^2\zeta(t/R)\int_t^1(z-t)G(z)\,dz.
$$
Set $\psi=0$ for $t\ge1$. This tensor is symmetric and divergence free. On $-1\le t<1$ it is
$$
 A G(t)(I-n\otimes n)+O(Ah\theta)
$$
by bounded curvature and the integral tail of $G$. The jump is tangent. Thus $T(b_- -b_+)$ has no normal-tangential coupling and has nonnegative normal entry. Choose fixed $A$ large enough on each sheet to dominate its entire adverse tangential contribution in (A). On $-R\le t<-1$ the principal term is still nonnegative. On $-2R<t<-R$, $R>2$, the integral is affine of size $O(R)$ and the negative cost is at most $C A/R+C A h$. Choose $R$ sufficiently large using the positive inner pressure and then $h$ small. This proves
$$
 c(P_+ +\theta P_-) I\preceq \Pi_h\preceq C(P_+ +\theta P_-) I
$$
on the transition, with uniform positive upper and lower eigenvalue bounds on the warm side and unchanged bulk beyond $2Rh$. All tensors are extended by their original values beyond their support. This addition and the correction in §2 are changes of particle stress to be realized by **the particles themselves**. There is no mechanical membrane.

On the outer tail set $\delta=h-d$. There $|\nabla\Pi_h|\le C\theta/\delta$, $|j_h|\le C\theta/\delta$, $|\nabla j_h|\le C\theta/\delta^2$ for $j_h=\operatorname{curl}B_h/\mu$. Indeed differentiate the crossing integrals in §2 using the kernel bounds above. For the Newton correction, derivatives can act on its regular sources, whose needed derivatives vanish outside. The Airy term has the same bounds. On the inner layer $|j_h|\le C/h$, and outside the $h$-layers it vanishes. Complete cut currents agree with the sharp total by Stokes on an unchanged exterior loop. The two currents separately agree with their original circulations on intermediate cuts clear of the layers. Peak and unsigned currents do not follow from cancellation.

## 4. Simultaneously realize neutral charge, current, momentum and stress

Use D–T with equal number shares, or H. Let $m_i$ denote mean ion mass and $m_e$ electron mass in kg. Let $Y$ have smooth compact radial probability density, covariance $I$, with $|Y|\le M$. Define
$$
 D=\Pi_h/\operatorname{tr}\Pi_h,\quad z=D^{1/2}Y,\quad
 v=\lambda z,\quad \Gamma=(1-|v|^2/c^2)^{-1/2},\quad
 \eta=\frac{\operatorname{tr}\Pi_h}{(m_e+m_i)\lambda^2}.
$$
Choose a smooth positive speed where the stress is nonzero, with $\lambda M\le c/2$. Use $\lambda=\lambda_* h$ in the current layers, except on the outer tail where it is $\lambda_*\delta$, interpolated with smooth comparable factors at $\delta\asymp h$. Here $\lambda_*$ has units of inverse seconds. Where $j_h=0$ on the plasma side interpolate from $\lambda_*h$ to a fixed allowed speed over a further distance $h$ starting at layer distance $h$. Keep the speed at least $\lambda_* h$ in these joins for small $h$.

Define the number measures by pushing
$$
          \eta\Gamma^{-1}(1+a_s\cdot z)\,d{\mathbb P}(Y)
$$
to the mechanical momentum $m_s\Gamma v$, dividing the ion measure according to the species shares. Take
$$
 L={\mathbb E}[\Gamma^{-1}zz^t],\qquad
 a_e=-\frac{L^{-1}j_h}{e\eta\lambda(1+m_e/m_i)},\qquad
 a_{\rm ions}=-(m_e/m_i)a_e .
$$
The eigenvalues of $L$ have uniform positive lower bounds. The ratio $\lambda |j_h|/\operatorname{tr}\Pi_h$ is bounded by $C\lambda_*$ wherever the stress is nonzero. Choose $\lambda_*$ small enough for $M|a_s|\le1/2$. By parity the measures give equal numbers of the two signs, exact current $j_h$, and exactly $\Pi_h$ with the relativistic $p\otimes v$ convention. Both total momentum and rest-mass flux vanish, since the mass-weighted odd coefficients cancel before integration. This construction may be very expensive in ion inventory. The combined count is $O(1/h)$ plus the bulk count, by integrating $\theta/\delta^2$ in the outer tail. On any fixed patch with nonzero jump the layer count is at least $c/h$ for this lift.

At the cold edge $\lambda\asymp\delta$, so on each fixed $h$ the phase density and its first two momentum derivatives cost at most $C_h\theta/\delta^{5+i}$ for orders $i=0,1,2$. A spatial derivative of the density costs at most $C_h\theta/\delta^6$ by §3 and differentiation of the inverse change of variables on its support. Hence extension by zero has the finite first spatial and second momentum bounds of stability101. A hot distribution with zero flux right up to the outside would fail the support test. Neither smoothness constants nor collisional evolution times are uniform as $h\downarrow0$.

## 5. Nonlinear test on the diffuse gas

Take any fixed disjoint collars and cutoffs of manuscript (5.1) small enough to stay away from an optional central modification in §8. Put
$$
 \Phi=I_{\rm map}+V_f,\quad V_f=\chi_j(d)n f_j\circ\pi_j,\quad
 F=I+DV_f,\qquad J=\det F ,
$$
with $\pi_j$ nearest-point projection. Keep $r_4$ small independently of $h$ so that $\|DV_f\|_\infty<1/4$. Use the manuscript's $r_7<\infty$. For particle measures $dN_s(x,p)$ of §4 and kinetic energy $K_s(p)$, put
$$
 {\cal D}_h(f)=
 \int_W\frac{|FB_h|^2/J-|B_h|^2}{2\mu}\,dx+
 \sum_s\int\{K_s(F^{-t}p)-K_s(p)\}\,dN_s .
                                                               \tag{B}
$$
These are frozen flux and the cotangent lift of the position map, preserving respectively divergence and six-dimensional volume. Spatial charge stays zero. The electric field can be left fixed in laboratory coordinates for the comparison, satisfying Gauss's law. No constraint on the subsequent displacement current is removed. The first variation vanishes exactly since it pairs $-DV_f$ with $\Pi_h+T(B_h)$ of zero divergence. Gravity, radiation, reactions and command work are separate in any dynamical application.

Claim, for small enough $h$ and the stated fixed collars,
$$
                {\cal D}_h(f)\ \ge\ c_*\sum_j \|f_j\|_{H^1}^2
                                                               \tag{C}
$$
with $c_*>0$ independent of $h$. The constants may deteriorate as collars, wall or coils change. All norms of heights use the manuscript's fixed labels.

First take isotropic particle data of scalar pressure $P$ at a point. Average $K_s(F^{-t}p)$ over directions of $p$ of magnitude $r$. The angular average of $|F^{-t}p|$ is at least $r$ times the mean of the three singular values of $F^{-t}$ by projecting onto the unit input direction in singular coordinates. This is at least $rJ^{-1/3}$. Convexity and monotonicity in magnitude, then the tangent at $r$, give a kinetic increment at least $rK_s'(r)(J^{-1/3}-1)$. Integrating gives $3P(J^{-1/3}-1)$, precisely the physical increment for $\gamma=4/3$ with relative mass one. Odd parts of any measure contribute zero to (B).

For the sharp field and this ideal increment the manuscript's (5.10) with $U_i=0$ and $m_i=1$ gives a lower $c_0 H(f)$, after division by $2\mu$, with $H$ equivalent to the squared $H^{1/2}$ norm. Compare **Taylor remainders** after subtracting the respective linear terms. They each integrate to the original increment by exact balance, both for the sharp and the diffuse configuration. For $\|F-I\|\le 1/4$ the second derivative of magnetic energy in $F$ is bounded by $C|B_h|^2/\mu$ and that of $K_s(F^{-t}p)$ by $C p\cdot v_s(p)$. The latter follows from $|\partial_p K_s|=|v_s|$ and $\|\partial_p^2 K_s\|\le1/(m_s\gamma_s)$ at comparable momenta.

Thus in the $2Rh$ layers one may lose $C|DV_f|^2$ per volume by discarding the sharp comparison. Elsewhere in the plasma compare first with the same lift of §4 at $\Pi=P I$ keeping the same $\lambda$. The second derivative under the velocity integral is Lipschitz in the matrix $\Pi$ with a constant independent of $\lambda$. Indeed $D$ stays in a compact positive definite set and the energy Hessian in $F$, evaluated at $p=m_s\Gamma\lambda D^{1/2}Y$, is smooth in these parameters and vanishes to second order in $\lambda$, also after one matrix derivative. This cancels the factor $\lambda^{-2}$ in $\eta$. Hence the loss there is at most $C h^2|DV_f|^2$ by §3. In vacuum the fields agree. In each collar $|DV_f|\le C(|f_j|+|\nabla f_j|)\circ\pi_j$, so
$$
 {\cal D}_h(f)\ge c_0H(f)-C h\sum_j\|f_j\|_{H^1}^2.              \tag{D}
$$

## 6. Recover all frequencies for these lifts

Using (D) alone would restrict the average tangential frequency to order $1/h$ or less. A second inequality exploits the exact geometry of normal extension. In each collar decompose
$$
 DV_f=N+L_0,\qquad
 N=n\otimes w,\quad w=\chi_j\nabla(f_j\circ\pi_j),\qquad
 L_0=(f_j\circ\pi_j)D(\chi_j n).
$$
Since $w\cdot n=0$, the whole line $I+r N$ has determinant one and inverse $I-rN$. Frozen magnetic and cotangent particle energy are convex along this line. Both remainders at $N$ are nonnegative. The particle remainder is at least
$$
        c\, |w|^2\sum_s\int
             \frac{(p\cdot n)^2}{m_s\gamma_s^3}\,dN_s(x,p)
$$
using the local momentum measures per volume. Indeed the transformed momentum is $p-rw(p\cdot n)$ and the least eigenvalue of the kinetic Hessian is $1/(m_s\gamma_s^3)$ at its argument, uniformly comparable with the original on the segment. Here and in §5 decrease $r_4$ once so both $N$ and $DV_f$ are small.

For each sheet choose a fixed positive-width subcollar on its **inner** side where $\chi_j=1$, outside the smoothing layers for all small $h$. By §4 all its particle speeds are at most $c_{\rm light}/2$, so the momentum integral is bounded below by $3n^t\Pi_h n/4$, uniformly positive. Integrating gives at least $c_1\sum_j\|\nabla f_j\|_2^2$ using invertibility of the tangential coordinates there. Over all collars the second derivative bounds in §5 show that replacing the remainder at $N$ by that at $N+L_0$ costs at most $C(|L_0|^2+|N||L_0|)$ per volume, including the vacuum. Young's inequality yields
$$
 {\cal D}_h(f)\ge (c_1/2)\sum_j\|\nabla f_j\|_2^2-C_1\sum_j\|f_j\|_2^2 .
$$
Take a fixed small positive fraction of this bound and the rest of (D), absorbing the last term with the $H(f)$ gain. Now take $h$ small. This proves (C) with no spectral truncation. Allowing the lift itself to concentrate in arbitrarily thin collars as the frequency rises destroys the fixed subcollar argument. An arbitrary internal displacement, a pure magnetic shear test or a freely rearranging kinetic plasma does not have the same conclusion.

## 7. The same stability test on the later states of one kinetic solution

Use the forward system and short solutions of §8, before material contact. Let $\mathcal D_{h,t}(f)$ be the change of **instantaneous** kinetic and electromagnetic energy under the same virtual deformation of the actual state at time $t$. Include all mobile products. Transport the actual $B$ by $FB/J$. For $E$, leave a fixed divergence-free initial $E_0$ unchanged and transport $e_t=E(t)-E_0$ by $Fe_t/J$. The transformed charge and both divergence constraints then agree in the open apparatus-free collars even after charge separation. Nothing is imposed during evolution.

In addition to (B) on the actual state the change includes
$$
 \epsilon_0\int_W
  \left\{\frac{|F e_t|^2/J-|e_t|^2}{2}
      + e_t\cdot (F^t E_0(\Phi)-E_0)\right\}dx .                     \tag{E}
$$
The combined first variation at zero is
$$
 \ell_t(f)= -\int_W \big\{\Pi(t)+T(B(t))+
 \epsilon_0(|e_t|^2 I/2-e_t\otimes e_t)\big\}:DV_f\,dx
 +\epsilon_0\int_W e_t\cdot\{DV_f^t E_0+DE_0 V_f\}\,dx ,
$$
where $\Pi(t)$ includes particle momentum flux of neutrons. At launch $\ell_0=0$.

From (C) the graph Hessian at launch has lower $2c_*\|f\|_{H^1}^2$. This extends to $H^1$ test directions by density from trigonometric polynomials. Near identity the Hessian of (B) depends Lipschitz continuously on $F$ with pointwise coefficient bounded by a constant times the trace of particle stress and magnetic energy. Use the derivative estimates in §5 through third order, since $\left|D^3 K_s(p)\right|\le C/(m_s^2 c_{\rm light}\gamma_s^2)$ and each differentiated momentum costs a factor of $|p|$. In (E) use bounded derivatives of $E_0$ through second order. The change of Hessian from changing the state at fixed $f$ is at most $C_h(t+t^2)\|g\|_{H^1}^2$ in direction $g$ by (12) of stability101. Both field changes are $O_h(t)$ in supremum. Absolute phase differences integrated against $p\cdot v$ are $O_h(t)$ in spatial supremum as well.

After decreasing graph radius and time interval the Hessian in every trigonometric direction therefore dominates $c_*\|g\|_{H^1}^2$ throughout, and
$$
 {\cal D}_{h,t}(f)\ge \ell_t(f)+(c_*/2)\|f\|_{H^1}^2,\qquad
 \|\ell_t\|_{H^{-1}}\le C_h t .
$$
Every such energy-lowering graph has $\|f\|_{H^1}\le 2\|\ell_t\|_{H^{-1}}/c_*$. On the closed small convex ball in $r_4$ intersected with any finite Fourier space the minimizing graph is unique. Its $H^1$ change between two states is bounded by the $H^{-1}$ norm of the change in energy gradients at the second minimizer divided by $c_*$. Add the two variational inequalities and use strong monotonicity along their segment. No extra frequency factor enters.

The actual forcing in $\ell_t$ can be evaluated on smooth graphs via the particle test $\varphi_s=-p\cdot DV_f\,v_s$. Its derivative pairs the true gas with $v_s\cdot\nabla_x\varphi_s$ plus the complete mechanical force dotted with $\partial_p\varphi_s$, and pairs all ordered collision and event terms with $\varphi_s$. Use Maxwell with these same currents for the other terms, taking differences of quadratic terms on weak fields. The initial force cancellation supplies no long-time control of the signed forcing. The minimizing graphs are diagnostics. Any use in feedback needs delivered data and a common command for every compatible history of the data, including missed inputs. They supply no physical actuation.

## 8. Two distinct forward comparisons

Take the sharp input with $p=32000$ Pa, arbitrary fixed $0<q<p$, and $\mu=\mu_0$. In a smaller open core well clear of the collars, $B_h$ is harmonic, $j_h=0$ and $\Pi_h=pI$ exactly. Choose any still smaller nonempty open test region with compact closure there. On a neighborhood of its closure replace the gas by the uniform preparation of heating120 including its constant electron dipole, with a smooth convex blend back to §4 in this exact plateau. Both preparations have identical charge, current, momentum, rest-mass flux and stress there. The even parts are isotropic. The dipole changes no even moment. Use D–T on one branch and H separately on the other, without reinitialization.

Use $E_0=0$ on D–T. On H take a smooth solenoidal launch field away from the core,
$$
 E_0=-\frac{P_* j_h}{\int |j_h|^2dx},\qquad
            0<P_*< \min\left(55\ {\rm W},
          \frac{14300}{2 j_{\rm keV} L_{\min}}\,48000 V_{\rm test}\right),
$$
where $V_{\rm test}$ is the volume in cubic metres of the chosen test region, $j_{\rm keV}=1.602176634\,10^{-16}$ J/keV and $L_{\min}=3.06\,10^{21}$ in numerical keV s m$^{-3}$. Here smoothness means the available finite regularity. The nonzero circulations inside the shell give a positive denominator. Faraday's law gives a generally nonzero magnetic derivative. The initial current and electric divergence satisfy Maxwell and the charge force is zero. These choices test a stored launch field. Its generation is not costed by the comparison, and there is no permission to apply a field repeatedly.

Use boundary92 §1, wall92 §13 and stability101 with the fitted **forward** network of reaction97, all ordered reference collisions, all products including neutrons, rest-mass gravity, empty initial stocks, stationary currents, zero initial conductor data, smooth bounded processing separated from the gas and no change of control on this interval. This is the whole-space comparison. In particular the ideal fixed wall occurs in the sharp variational premise only. The prescriptions for realistic physical mechanisms are unchanged.

Here are the changes needed for the forward proof. The finite derivatives of §4 and the blend give the initial weighted bounds. The compact divergence-free electric field on H has bounded curl. Its stationary trial has a bounded Faraday residual, preserving the $O_h(t)$ estimate since the initial current mismatch still tends to zero. At fixed $h$ the launch field is sufficiently smooth for the bounded residual argument of wall92 §13. The sharp circular volume winding can have a discontinuous current at its tube rim. To use the smooth prescribed-current proof, convolve **that current alone** with a smooth radial unit mass of sufficiently small support. Its Biot–Savart field is unchanged off a small enlarged winding set, by harmonic mean value. Use the auxiliary smooth stationary current and change the initial magnetic field by the corresponding static difference, with the enlarged set disjoint from the gas and vessel. Solve the short comparison and restore the original static difference in current and field afterwards. This is exact for a short time by speed bounded by $c_{\rm light}$, no material supply near the turns, initially empty marks, and the comparison conductor law driven by $E$ alone there. No particle law is changed on occupied support. The jump in the original prescribed current cancels its static curl in Maxwell. This proof does not cover a field-dependent material law in the enlarged winding set.

Thus at each fixed sufficiently small $h$ there is a positive, uncalibrated interval for the moving gas, its fields, the local energy comparison of §7 and the following signed tests. In the test region the launch averages of fitted D–T release density and its derivative exceed $6000$ W/m$^3$ and $400$ W/m$^3$/s. On H the smooth trial pressure undercut starts above $14300$ Pa with derivative above $1000$ Pa/s. These are the strict base inequalities of heating120, without the perturbation of local120 §5. Magnetic rotation on the radial terms vanishes, the electron dipole preserves the vector cancellation for any field, and its odd collision change contributes zero to the measured scalar derivatives. The short-interval expansion of local120 §§7–8 applies because the velocity distributions are uniform on a neighborhood of the test region. Approximate its indicator in spatial absolute integral and use the uniform bound on the difference quotients as in local120 §8. In particular each average exceeds its start for positive sufficiently small times. These are local comparisons per unit physical volume.

On H the full mobile charged kinetic stock starts above $48000V_{\rm test}$ J by the pressure trace and $p_{\rm mom}\cdot v<2K$ for nonzero momenta away from zero. Integrated gravity work is initially zero and integrated electrical work $-P_*$. There is no nuclear heating for the pure H comparison graph. Thus under the separate signed channel accounting of local120 §9 the loss starts at $P_*$ and stays continuous and strictly positive, below the trial allowance using the indicated test region and provisional floor, on a sufficiently short interval. Use the **whole** charged stock and sum continuous work across the gas before taking each sign. A test region has no standing as the fixed half cubic metre R sample without proving its required location and geometry.

## 9. Match the order of the initial collision cost

Take the compact radial probability density of §4 to be the square of a smooth bump, rescaled to covariance $I$. Then on the two layers and their joins the initial reference entropy production of this gas is at most $C h^{-6}$ after spatial integration. Indeed the scaled momenta $p/(m_s\lambda)$ have compactly supported densities of mass $O(\eta)$, supremum $O(\eta)$ and square-root gradient squared integral $O(\eta)$ in the scaled variable. The inverse velocities and Jacobians in §4 are smooth uniformly there after scaling, and the odd factor stays above one half. Thus in physical momenta the integrated square-root gradient cost is $O(\eta/\lambda^2)$. At these bounded speeds the ordered reference tensor norm is at most $C/|v-v'|$. Its integral against each partner is bounded uniformly by $C\eta/\lambda$ by scaling velocity, including at coincidence. Split the entropy square into its two legs. This gives $C\eta^2/\lambda^3$ per unit volume. The outermost tail costs at most
$$
 C\int_0^h (\delta/h)^{2k+4}\delta^{-7} d\delta=O(h^{-6}).
$$
Elsewhere in the joins and layers use width $O(h)$ and $\lambda\gtrsim h$. Thus the lower order in collision121 for a fixed nonzero sharp jump is attained in this comparison at launch. A long exposure does not follow.

## 10. Failures and limits

Direct convolution alone gives a Maxwell covariance of indefinite sign and can even leave stress in vacuum. Using only a small absolute energy error or (D) alone loses high modes. The tangential reinforcement and the fixed-collar kinetic cost remove these two restrictions. Neither step proves stability against all particle perturbations, arbitrary transport or moving walls. A short interval with a convex family of virtual tests need not follow the minimizing deformation. The comparison needs large carrier densities as $h$ decreases. It has no verified ionization, collision correction, radiation, hardware or preparation budget. The nonlinear minimum in the manuscript is used as input for a particular sharp functional only. No gap, transform, pressure volume or winding limit for a qualified installation is inferred from arbitrary approximation accuracy. Keep every signed forcing, event channel, equipment and causal-control condition of the joint tests on the same history. Neither discharge has been verified.
