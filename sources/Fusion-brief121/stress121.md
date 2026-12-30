# What survives at finite depth

## 1. A half derivative for an average

Work in fixed units as in obstruction121. In a smooth chart with coordinates $(y_1,y_2,z)$ write $V=(B^1,B^2)$ for the projection of the smooth contravariant field components. Let $a$ be a smooth compactly supported weight. Suppose
$$
                    \det(V,\partial_z V)\ne 0
$$
on its support. The field may have a normal component. Put $D_B=B\cdot\nabla$, $A h(y)=\int a(y,z)h(y,z)\,dz$. Then
$$
         \|A h\|_{H^{1/2}_y}^2
                \le C(\|h\|_2^2+\|D_B h\|_2^2).                       \tag{1}
$$
This applies to scalar displacements or components of vector fields in smooth frames, with the corresponding vector norms. Constants depend on the chart, the support, the weight and the field. There is no uniform limit for a weight collapsing on one fixed depth. The hypothesis is on the projection associated with the actual averaging rule, not an invariant of the magnetic field alone.

The estimate needs neither a pressure law nor frozen flux. Its significance for the supplied manuscript is that one smooth field can recover its half derivative by measurement through a turning layer. This uses a different observable from a single height. It leaves the project's physical diagnostics unchanged.

## 2. Proof for a curved layer

Partition the weight into sufficiently small patches before taking any norm. On each write $(y,z)=(Y(r,t),Z(r,t))$ in flow coordinates, $r\in\mathbb R^2$, $D_B=\partial_t$. With a cutoff equal to one on the weight support, the right side of (1) controls the squared $L^2_r H^1_t$ norm on full lines. Against a smooth test $\psi(y)$, the adjoint has form $b(r,t)\psi(Y(r,t))$ with $b$ a smooth compactly supported amplitude including the volume Jacobian. Its squared $L^2_r H^{-1}_t$ norm is obtained by pairing at $t$ and $s$ on each line with kernel $e^{-|s-t|}/2$.

Change $(r,t)$ to $(y,z)$, put $\tau=s-t$ and write $y'=Y(r,s)=y+\tau W(y,z,\tau)$ with $W(y,z,0)=V(y,z)$. On each sign of $\tau$ the map
$$
        (z,|\tau|)\longmapsto
         (\arg(\pm W),\,\rho=|\tau|\,|W|)
$$
has nonzero Jacobian even at zero lag by the determinant assumption. On small enough patches it is a smooth diffeomorphism onto its image by the inverse function theorem. Both times are localized to that same patch. Thus the resulting kernel in $dy\,dy'$ has the form
$$
                  K(y,y')=\rho^{-1} c(y,\rho,\omega),\qquad
       \rho=|y'-y|,\quad \omega=(y'-y)/\rho,
$$
summed over the two signs, with compactly supported coefficients smooth in polar variables up to zero radius.

On dyadic annuli $\rho\sim d$ the Fourier transform in $y'-y$ is bounded by $C_N d(1+d|\xi|)^{-N}$ by scaling and integration by parts. The same holds with any fixed number of derivatives in $y$ at fixed difference. Summation and transformation in $y$ give an operator in frequency variables bounded in kernel magnitude by $C_N\langle\eta-\xi\rangle^{-N}\langle\xi\rangle^{-1}$, with input frequency $\xi$ and output frequency $\eta$. Conjugating by half a derivative on both sides leaves an integrable convolution majorant. Hence $K:H^{-1/2}\to H^{1/2}$ is bounded, proving the adjoint bound and (1).

## 3. Sharp test for the distribution of angles

On a periodic slab $\mathbb T^2\times[0,L]$ with periods $2\pi$, suppose $B=(B_1(z),B_2(z),0)$ smooth and nowhere zero, $a=a(z)$ real smooth with compact interior support. Let $\theta$ denote the horizontal field angle modulo $\pi$. For $0<s\le 1/2$, control of the squared $H^s$ norm of the averaged vertical displacement by graph (1) of obstruction121 holds exactly when
$$
     \nu(I)\le C|I|^{2s}\quad\text{on every arc},\qquad
                           \nu=\theta_\#(|a|^2 dz).                     \tag{2}
$$
Necessity holds even for smooth incompressible perturbations.

For horizontal frequency $k\ne0$ put $\kappa=k\cdot B$, $I_k=\int a^2/(1+\kappa^2)\,dz$. Condition (2) gives $I_k\le C |k|^{-2s}$ by summing over the arc within $1/|k|$ of perpendicular and dyadic multiples of this distance. The denominator grows at least quadratically in the multiple. Cauchy–Schwarz in each mode gives the squared average at most $I_k$ times the integral of the squared vertical coefficient weighted by $1+\kappa^2$. Summing and using the commutator formula in obstruction121 proves sufficiency.

Conversely use the mode $e^{ik\cdot y}$ with vertical coefficient $H=a/(1+\kappa^2)$ and horizontal coefficients $ikH'/|k|^2$. The divergence vanishes. Its graph costs at most
$$
     C\int(1+\kappa^2)(H^2+|H'|^2/|k|^2)\,dz
                    \le C'(I_k+|k|^{-2})
$$
by $|\kappa'|\le C|k|$. Real and imaginary parts may be taken separately. The averaged coefficient is $I_k$, so $|k|^{2s}I_k^2\le C(I_k+|k|^{-2})$, implying $I_k\le C'|k|^{-2s}$. For each short arc choose an integer $k$ by rounding a vector perpendicular to its midpoint of length $1/|I|$. Then $|\kappa|$ is bounded on its preimage, giving (2). A constant angle on a band carrying weight defeats every positive exponent. At a point with $a\ne0$ and angular variation $O(|z-z_0|^m)$, one needs $s\le1/(2m)$.

## 4. A finite ideal deformation estimate

In the slab assume additionally $|\det(B,B')|\ge c>0$ using horizontal components. Let $q=p+|B|^2/(2\mu_0)$ be constant with $p$ bounded below by a positive number. This yields a smooth equilibrium with bounded volume current. No actual coil or vacuum match is implied.

Consider smooth diffeomorphisms of the slab
$$
    \eta=(y+w,z+h),\quad u=(w,h),\quad J=\det D\eta>0,\quad
    G=I+D_yw,\quad d=\det G\ge c_1>0,
$$
with $u$ periodic, $h=0$ at both ends and a fixed upper $C^2$ bound on $u$. For $\gamma>1$, the exact ideal potential excess of obstruction121 controls
$$
   \|h\|_2^2+\|A h\|_{H^{1/2}}^2
    \le C\mathcal E,\qquad
   \mathcal E=\|D_Bu\|_2^2+\|j\|_2^2\le C'\Delta V,
              \quad j=J-1.                                             \tag{3}
$$
Indeed the last two terms of obstruction121 (3) integrate to zero by periodicity and constant total pressure. Convexity of the compression term on $0<J\le J_{\max}$ controls $j^2$ uniformly since its second derivative is $p\gamma J^{-\gamma-1}$. The magnetic square then controls $D_B u$. The issue is to recover $h$ from these quantities without replacing the nonlinear determinant by a divergence.

## 5. A multiplier for the determinant

Use horizontal Fourier multipliers $T(k)=(k\cdot B')/(i|k|^2)$ and $Z=T D_B$ at $k\ne0$, both zero on the mean. $Z$ is symmetric. Its symbol satisfies
$$
     Z'(k)=\frac{(k\cdot B')^2+(k\cdot B)(k\cdot B'')}{|k|^2}
                 \ge c_2-C\frac{(k\cdot B)^2}{|k|^2},\qquad c_2>0,
$$
by the uniform frame bound and Young's inequality. Write $\widetilde h=h-\langle h\rangle_y$ with brackets for horizontal mean. Integration in $z$ gives
$$
 c_2\|\widetilde h\|_2^2\le C\|D_Bh\|_2^2-2\int h_z Z h .
$$
By the determinant formula,
$$
      h_z=j/d+F(D_y w)+ b\cdot\nabla_yh,\qquad
      F=1/d-1,\qquad b=G^{-1}w_z.
$$
The first term paired with $Zh$ costs $C\mathcal E$, since $\|Zh\|_2+\|\nabla_y Zh\|_2\le C\|D_Bh\|_2$. For the last term write $\nabla_y h=\nabla_y\widetilde h$ and integrate horizontally by parts. The cost is at most $C\|\widetilde h\|_2\|D_Bh\|_2$ by the uniform $C^1$ bound on $b$. For the middle term,
$$
 \int F Z h=-\int D_B F\, T h
       =-\int (F'(D_y w):D_y(D_B w))\,T h ,
$$
where $F'$ differentiates with respect to the matrix argument. Integrate horizontally by parts again. The uniform $C^1$ bound on $F'(D_y w)$ and $\|Th\|_2+\|\nabla_y Th\|_2\le C\|\widetilde h\|_2$ give cost $C\|D_B w\|_2\|\widetilde h\|_2$. Absorption yields $\|\widetilde h\|_2^2\le C\mathcal E$.

Horizontal periodicity gives $\langle d\rangle_y=1$. The cofactor identity $d_z=\operatorname{div}_y(db)$ now gives
$$
  \partial_z\langle hd\rangle_y=\langle J-d\rangle_y=\langle j\rangle_y .
$$
Integrating from the fixed end controls $\langle hd\rangle_y$ in $L^2_z$ by $C\|j\|_2$. Subtract $\langle\widetilde h d\rangle_y$ to recover the mean of $h$. This proves (3) by §1. The linearized estimate follows by scaling any fixed smooth perturbation to zero with common bounds. A smooth energy-conserving ideal motion with no boundary work would retain the height bound while these geometric hypotheses hold. This does not give a continuation time.

## 6. What real transfer costs

On general smooth static ideal equilibria with displacements supported on compact positive-pressure patches and $J\le J_*$, obstruction121 (3)–(4) give $\mathcal E\le C(\Delta V+C_0\|u\|_2^2)$ by absorbing a small multiple of $\|j\|_2^2$. This gives (1) with a displacement cost, without proving full stability.

For actual kinetic equations use a smooth flow $\eta$ of a chosen species mean velocity $U$ starting at identity on a patch staying inside gas. Suppose a solenoidal field obeys $\partial_t\Omega-\operatorname{curl}(U\times\Omega)=\operatorname{curl} C$. For $\Omega=B$ take $C=-(E+U\times B)$ by Faraday. With subscripts denoting time slices put $R=D\eta\,\Omega_0-J\Omega_t(\eta)$. Then
$$
 \begin{aligned}
       \dot R&=(DU)(\eta)R-J(\operatorname{curl} C)(\eta),\qquad R(0)=0,\\
       D_{\Omega_0}u&=R+J(\Omega_t-\Omega_0)(\eta)+j\Omega_0(\eta)
                                           +\Omega_0(\eta)-\Omega_0 .
 \end{aligned}
$$
The $L^2$ norm of the second term on the last line is at most $\sqrt{J_*}\|\Omega_t-\Omega_0\|_2$ on the image. By the same change of variables
$$
 \|R(t)\|_2\le\sqrt{J_*}\int_0^t
       \exp\left(\int_s^t\|\operatorname{sym}DU\|_\infty dr\right)
                 \|\operatorname{curl}C(s)\|_2\,ds .
$$
Thus (1) for smooth turning $\Omega_0$ with a common Lipschitz bound across the traversed region prices the average displacement by these errors, $j$ and $\|u\|_2$. Keep $\dot J=J(\operatorname{div}U)(\eta)$.

## 7. A second field using kinetic stress

For a massive charged species write $n,nU,g,\Pi$ for its number, number flux, momentum and laboratory momentum flux densities. Assume smoothness and $n>0$. Write $S,F$ for number and momentum moments of all kinetic right sides apart from the Lorentz force. Use unaveraged balances or retain all covariance residuals. Set $P=g/n$, $\Sigma=\Pi-g\otimes U$. Then
$$
  (\partial_t+U\cdot\nabla)P=
       q_s(E+U\times B)+\frac{F-PS-\operatorname{div}\Sigma}{n}.
$$
Add $(DU)^tP$ on both sides and take curl. Since $U\cdot\nabla P+(DU)^tP=\nabla(U\cdot P)-U\times\operatorname{curl}P$, by Faraday §6 also holds with
$$
 \Omega=B+\operatorname{curl}P/q_s,\qquad
 C=\frac{1}{q_s}\left((DU)^tP+
                   \frac{F-PS-\operatorname{div}\Sigma}{n}\right).
$$
This version removes electric force from slip. It requires the curl of the indicated signed combination of kinetic stress, transport and collision, reaction and other source moments. Gradients cost nothing. Turning must be rechecked. Both tests use the same history, without mixing the slip of one with the field change of the other. Neither supplies control of slip, continuation, physical wall transmission, vacuum edges, winding error or either performance margin.

## 8. How much parallel current a prescribed estimate needs

In the horizontal slab of §4 one can **deduce** a shear lower from the desired energy estimate without assuming a field jump or a turning hypothesis. Keep $B$ smooth nonzero, $q$ constant, $a=a(z)$ smooth compactly supported. Use physical lengths and horizontal wave vectors $k$ in reciprocal metres. Normalize horizontal Fourier coefficients by the period area $A_0$. Suppose all sufficiently small smooth perturbations as in §4 satisfy
$$
 \sum_k |k|\left|\int a(z)\widehat h(k,z)\,dz\right|^2
               \le C\,\Delta V/A_0 .
$$
The left hand side has units of length if $a$ has units of inverse length. Then, writing $\theta$ for a local angle lift, at every interior depth
$$
    |B|\,|\theta'|=\frac{|B\cdot\operatorname{curl}B|}{|B|}
                   \ge \pi\sqrt{\mu_0/C}\, |a| .                        \tag{4}
$$

Fix $z_0$ and wave vectors with $K=|k|\to\infty$ and $k\cdot B(z_0)\to0$. For rational direction in lattice coordinates there is an exact perpendicular sequence. Otherwise use rational approximation of the ratio of the two coefficients in the linear form on integer pairs. Take an incompressible perturbation as in §3 with $H=\varphi(K(z-z_0))$, $\varphi$ smooth compactly supported. Apply the inequality to real and imaginary parts after scaling to zero at each fixed $k$. The quadratic energy is exactly $\|D_Bu\|_2^2/(2\mu_0)$ since the first variation of $J$ vanishes. Multiply by $K$ and pass to the limit. With $r=K(z-z_0)$, $\kappa^2$ tends to $r^2|B(z_0)|^2\theta'(z_0)^2$. Thus
$$
 |a(z_0)|^2\left|\int\varphi\right|^2
       \le \frac{C}{2\mu_0}|B(z_0)|^2\theta'(z_0)^2
                         \int r^2(|\varphi|^2+|\varphi'|^2)\,dr .
$$

For $\int\varphi=1$ the infimum of the last integral is $2/\pi^2$. Indeed with $\Phi(\xi)=\int e^{-i\xi r}\varphi(r)\,dr$, Plancherel and integration by parts give
$$
 \frac{1}{2\pi}\int\big(|\Phi'|^2+|(\xi\Phi)'|^2\big)
     =\frac{1}{2\pi}\int(1+\xi^2)|\Phi'|^2 .
$$
Use Cauchy on each half-line and $\Phi(0)=1$. The extremal profile $1-(2/\pi)\arctan|\xi|$ can be smoothed near zero and cut off at large frequency with vanishing error in this weighted derivative norm. The cutoff derivative cost on $[R,2R]$ is $O(1/R)$ by decay. Normalize at zero. Inverse transforms are Schwartz and can then be truncated smoothly in $r$ and renormalized. This gives (4), without claiming global sharpness of the resulting energy constant.

## 9. Cost even for a field that turns back

Use collision121 §§1–4 on the very same tube. Suppose a smooth time-dependent horizontal field admits the instantaneous auxiliary energy inequality of §8 with a common $C$ and weight throughout an interval of length $T$. This is a test of an ideal comparison strategy, without imposing ideal evolution. For smooth $0\le\chi\le1$ compactly supported where $a\ne0$, take
$$
        X=-\chi(z)\operatorname{sign}(\theta') B/|B|.
$$
The sign is locally constant on this support by (4). Since $(B/|B|)\cdot\operatorname{curl}B=-|B|\theta'$, the integrated Ampère test of collision121 §3 gives
$$
 eJ_*\ge
 \frac{\pi A_0 T}{\sqrt{\mu_0 C}}\int\chi |a|\,dz
 -\int |j_o|-\epsilon_0\int|E|\,|\partial_t X|
 -\epsilon_0\sum_{\rm ends}\int|E|-c\int|\rho| .
$$
Use spacetime integrals on the tube except at its time ends, and count all omitted currents in $j_o$. This bound uses the twisting direction, even when the two outer fields agree. A single static slice admits the analogous spatial bound charging the instantaneous displacement current. Neither test asserts a lower on net toroidal current.

If a normalized nonnegative weight is squeezed to thickness $\ell$ with $C$ fixed, choose $\chi$ retaining half its integral. When the debits leave a fixed positive fraction, the tube has bounded area above and below and weighted stress density is bounded, collision121 (2) requires count integral at least of order $T/\ell$ and reference entropy production at least of order $T/\ell^6$. This requires neither a fixed nonzero field jump nor prescribed particle temperatures. Allowing the estimate constant to deteriorate or enforcing it only on a finite frequency band changes the conclusion. Charging the actual entropy balance and all physical departures remains necessary.
