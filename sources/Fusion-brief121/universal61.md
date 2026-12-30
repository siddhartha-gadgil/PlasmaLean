# A single collision constraint on current, stress and kinetic evolution

The inputs here are simultaneous unknowns of the [fixed equations](fixed47/Standard.md). No velocity profile, magnetic geometry, density range or temperature is chosen. One local inequality couples the actual plasma current, mechanical stresses, a signed kinetic residual and the entropy budget. Its tail estimate needs only finite particle counts and kinetic energy. It does not need a bound on a fifth momentum moment.

## 1. Assemble the observations

Work at one point of spacetime before all averaging. For each charged species $i$ of positive count density $n_i$, use its mean velocity $u_i$, mean mechanical momentum $\bar p_i$ and
$$
 C_i=\Pi_i/n_i-u_i\otimes\bar p_i,\qquad
 \Pi_i=\int v\otimes p\, f_i\,dp .
$$
The lab tensor equals the prescribed $p\otimes v$ integral. $C_i$ need not be symmetric. Absent species contribute no pairs. On every unordered pair choose a vector $w$, matrices $S,T$ with equal trace and put
$$
 \begin{aligned}
 H&=w+S(p-\bar p_i)+T(p'-\bar p_j),\qquad b=H\cdot(v-v'),\\
 B_{ij}&=n_i n_j\big[w\cdot(u_i-u_j)+S:C_i-T:C_j\big].
 \end{aligned}                                                       \tag{1}
$$
On a like pair use $w=0,\ T=-S$. Give every like pair weight $1/2$ in sums marked by a star. Expanding against the reference product $F=f_i(p)f_j(p')$ gives $\iint Fb=B_{ij}$ exactly. No independence hypothesis on nuclear events is involved.

These are physical observations. With $n=\sum n_i>0$, $\bar u=\sum n_i u_i/n$ and $w=(q_i-q_j)y/n$ on unlike pairs, their vector terms sum to $y\cdot(j_p-\rho_p\bar u)$. Keep charge convection separately in $j_p$. This is the same current used in Maxwell, momentum, the complete cuts and any kinetic inventory estimate. Like pairs can supply the traceless parts of each $C_i$. Taking $S=T$ proportional to the identity on unlike pairs measures differences of their traces. Preserve the actual species drifts and thermal splits when using a central sample. In particular the trace here includes all fast particles.

Choose **also** smooth species tests $\phi_i(p)$ and let
$$
 R(\phi)=\sum_i\int\phi_i(\mathcal L_i f_i-S_i^{\rm other})\,dp ,
$$
with monopole Lorentz transport in $\mathcal L_i$. Remove in $S_i^{\rm other}$ everything outside the locked reference Coulomb operator, including the physical discrepancy. On a solution this is its signed weak collision pairing. Choose multiplier units so $R$ and each $B_{ij}$ have entropy production units $\mathrm{m^{-3}s^{-1}}$ with dimensionless logarithms. In particular $\phi_i$ is dimensionless and $b$ has units of volume per second.

## 2. The sharp price given each shell mass

Use [the exact sphere coordinates](spheres59.md) on each pair. At fixed total momentum $P$ and total energy divided by $c$ denoted by $E$, write $s=E^2-|P|^2$, $a,b'$ for the individual energies divided by $c$, and
$$
 \begin{gathered}
 L=(I-PP^t/E^2)^{-1/2},\quad p=dP+kL\omega,\quad p'=P-p,\quad|\omega|=1,\\
 d=\frac{s+(m_i^2-m_j^2)c^2}{2s},\quad
 k=\frac{m_i m_j c^2\sqrt{r^2-1}}{\sqrt s},\quad
 J=\frac{ab'k}{\sqrt s},\quad
 \kappa=\frac{\Gamma_{ij}r^2}{c(r^2-1)} .
 \end{gathered}
$$
Here $r$ is the relative Lorentz factor. Off threshold $dp\,dp'=J\,dP\,dE\,d\omega$ with ordinary sphere area. Keep the **ordinary pair mass**
$dN_{ij}=(\int JF\,d\omega)dP\,dE$. In particular it has total mass $n_i n_j$. The reference entropy production $\mathcal D^0$ integrates $4\kappa|\nabla_\omega\sqrt F|^2$ and the weak pairing integrates $\kappa F\Delta_\omega\phi^\oplus$, both in $dP\,dE\,d\omega$ with the starred sum, where $\phi^\oplus=\phi_i(p)+\phi_j(p')$.

With angular derivatives on the unit sphere put
$$
 V=J b/\kappa+\Delta\phi^\oplus,\qquad
 \lambda_{ij}(P,E)=
 \sup_{0\ne z\in H^1(S^2)}
 \frac{\kappa\int (Vz^2-4|\nabla z|^2)\,d\omega}
      {\int Jz^2\,d\omega}.
$$
Then for **all** choices jointly,
$$
 \boxed{\displaystyle
  \sum_{ij}^{*} B_{ij}+R(\phi)
  \le\mathcal D^0+\sum_{ij}^{*}\int\lambda_{ij}\,dN_{ij}.}             \tag{2}
$$
Insert $z=\sqrt F$. Require the weak identities and integrable terms, or justified limits at zeros and threshold. Hold the test coefficients and centering moments fixed here. The bound is sharp for the relaxation with only the indicated shell mass fixed. On each regular sphere the largest generalized eigenvalue of $\kappa(4\Delta+V)$ against $J$ has a positive eigenfunction by compactness and the maximum principle. Its square, rescaled to the shell mass, attains equality there. Like-pair symmetry is preserved by simplicity. Products sharing a single set of species laws generally cannot realize these independent extremizers.

There is genuine coupling already on one shell. At $P=0$, $J$ is constant. For $V=uP_1(x)+vP_2(x)$ with unit-axis cosine $x$ and Legendre polynomials, the top eigenvalue times $J/\kappa$ near zero is
$$
 \frac{u^2}{24}+\frac{v^2}{120}+\frac{u^2v}{288}+\frac{v^3}{10080}
 +O((|u|+|v|)^4).
$$
The constant eigenfunction is isolated by a gap of eight and bounded multiplication gives an analytic simple branch. Normalize its mean to one. Its first correction is $z_1=uP_1/8+vP_2/24$. The quadratic and cubic coefficients are the uniform means of $Vz_1$ and $Vz_1^2$, by self-adjointness. The mixed term changes sign with the stress multiplier. This example checks structure only.

## 3. Upper certificates with no spectral truncation

One needs upper bounds on $\lambda$, whereas restricting the Rayleigh quotient to a computed subspace gives lower bounds. Write $H=H_0+k(S-T)L\omega$ on the shell. Put
$$
 a_1=L^{-1}H_0,\quad Q=\operatorname{sym}(L^{-1}(S-T)L),\quad
 M=\frac{cEk^2}{\kappa\sqrt s}.
$$
Then $Q$ is traceless. Since $ab'(v-v')=cEkL^{-1}\omega$,
$$
 \frac{J b}{\kappa}
  =M(a_1\cdot\omega+k\omega^tQ\omega)=-\Delta\psi,\qquad
 \psi=M(a_1\cdot\omega/2+k\omega^tQ\omega/6).
$$
In particular $\lambda\ge0$ by the constant trial. For any smooth real $h$, completing the square with the positive function $e^{h/4}$ gives
$$
 \lambda\le\sup_\omega\frac{\kappa}{J}
                  (V+\Delta h+|\nabla h|^2/4).
$$
Indeed integrate $4|\nabla z-z\nabla h/4|^2$. Taking $h=t\psi-\phi^\oplus$ yields the explicit upper certificate
$$
 \inf_{0\le t\le1}\sup_\omega
 \left[(1-t)b+\frac{\kappa}{4J}|\nabla(t\psi-\phi^\oplus)|^2\right].      \tag{3}
$$
At $t=1$ this is quadratic in all the multipliers together. At $t=0$ there is a uniform tail bound. For example suppose $\nabla_p\phi_i$ is the same Lipschitz function of velocity on all species, with constant $K$. This includes testing the actual total stress by $\phi_i=p^t Dv$ for fixed symmetric $D$, since its gradient is $2Dv-v(v^t Dv)/c^2$. With $w_0=|v-v'|$ the second term for $t=0$ is
$$
 \frac{\Gamma_{ij}}4|\partial\phi^\oplus|_A^2
 \le\frac{\Gamma_{ij}K^2}{4}(w_0+2w_0^2/c),
 \qquad \partial=\nabla_p-\nabla_{p'} .
$$
Use the [velocity kernel bound](sources56.md). Other tests can retain their actual singular integral. Since
$$
 |b|\le 2c\big[|w|+\|S\|(E+|\bar p_i|)+\|T\|(E+|\bar p_j|)\big],
$$
only count and kinetic energy are needed for integrability of this price. In particular for $\phi=0$ a nonzero signed observation in (1) forces strictly positive production. Choose its sign and scale its multiplier by $\epsilon>0$. At each regular shell $t=1$ gives $O(\epsilon^2)$, and $t=0$ dominates the price divided by $\epsilon$ by an integrable function. Dominated convergence proves the claim even with unbounded tails.

## 4. Simultaneously charge kinetic inventory

Here is an explicit form needing no eigenvalue evaluation. Use the common Lipschitz tests and let $t$ in (3) be one below a finite pair energy threshold, zero above. The threshold can depend on the pair and may be optimized. Form
$$
 \begin{aligned}
 L&=\sum_{ij}^*\int (1-t)\sup_\omega b\,dN_{ij},\\
 Q&=\sum_{ij}^*\int\sup_\omega
 \frac{\kappa}{4J}|\nabla(t\psi-\phi^\oplus)|^2\,dN_{ij}.
 \end{aligned}
$$
Both are finite. At bounded total energy approaching threshold of relative motion, $\kappa/J=O(k^{-3})$ and $\nabla\psi=O(k^4)$. Scale all multipliers by the same positive number in (2) and minimize after division by it. This gives $\sum^* B_{ij}+R(\phi)\le L+2\sqrt{\mathcal D^0 Q}$, including $Q=0$ by a limit. The mixed square matters.

For any simultaneous kinetic bound $|j_p|\le J_{\max}$, take a required current multiplier $y$ and split it arbitrarily as $y_1+y_2$. Use $y_2$ in the current construction of §1 and the actual $J_{\max}$ from the same moments. Write $B_{\rm stress}$ for the remaining matrix terms in (1), summed with the starred weights. Then
$$
 y\cdot j_p+B_{\rm stress}+R(\phi)
 \le |y_1|J_{\max}+y_2\cdot\rho_p\bar u+L+2\sqrt{\mathcal D^0 Q}.          \tag{4}
$$
For example one always has
$$
 J_{\max}^2=2\left(\sum_i n_i q_i^2/m_i\right)
                 \sum_i\int(K_i/\gamma_i)f_i\,dp
$$
by Cauchy–Schwarz since $K_i/\gamma_i=m_i|v|^2\gamma_i/(\gamma_i+1)$. By [the current block](carrierfree61.md) the first term on the right of (4) can be replaced by $\sqrt{(D_x-\sigma B_x)y_1^t M_x y_1}$, with the same particles and actual central credit. The infimum over all splits is valid. A current that would cost little entropy by moving charge bodily can still cost kinetic inventory. The same drift contributes to stress and is constrained by Maxwell and force balance.

## 5. Retain one set of particles and sources

One can eliminate the unknown angular pair density from the price without inventing independent shell populations. Pull any certified upper envelope of $\lambda$ back to $(p,p')$ by $(P,E)$. Majorize it by sums of separated products $a_\nu(p)b_\nu(p')$. The resulting price uses products of the **same** individual moments $\int a_\nu f_i$ and $\int b_\nu f_j$. For the Lipschitz tests, exact prices are approached by rectangular upper sums on compact momentum boxes with the affine energy majorant on the complement. Indeed $\lambda$ is continuous away from threshold by the smooth positive eigenproblem. At threshold it tends to zero by (3) with $t=0$, since $w_0$ tends uniformly to zero there on bounded sets. The complement cost tends to zero by finite first energies. A uniform relaxation over histories must retain their own tails or a uniform integrability bound. This argument does not exchange a supremum over designs with that limit.

Use (2) under the same spacetime and microscopic integration as the kinetic residual. Include all derivatives of varying tests, jumps and actual moving-face traces in its weak form. The upper budget on $\mathcal D^0$ must use the same entropy stocks, signed event increments, physical discrepancies and wall responses. Each shared event or command enters all rows together. Do not add separate production prices for overlapping pairs. Keep all branches and the actual Q or R meters under the [application rules](fixed48/Application.md). No physical entropy allowance, survival time or installed control authority follows from (2). The [exact checks](kinetic61/universal61.py) cover the current and stress contractions, shell multipliers and mixed spectral coefficient.
