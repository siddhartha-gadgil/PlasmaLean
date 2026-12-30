# An entropy floor for the actual differential current

**What can be excluded.** With the [40 kW entropy allowance](weighted52.md), even a one cubic metre patch of cold gas can be too expensive. The test below uses the reference Beliaev–Budker entropy production, local counts, currents and speed moments. Angular dependence is unrestricted. The estimate uses no tilt, fluid friction law, spatial symmetry, fitted resistivity or identification of entropy production with heater power.

## 1. An exact velocity difference on every collision sphere

Use SI. Work locally with electrons and one positive ion species, masses $m,m_i$. Set
$$
 a=\sqrt{m^2c^2+|p|^2},\quad b=\sqrt{m_i^2c^2+|p'|^2},\quad
 P=p+p',\quad E=a+b,\quad s=E^2-|P|^2 .
$$
Here $E$ is total energy divided by $c$. Write $\gamma=a/(mc)$, $\gamma'=b/(m_i c)$, $d=v-v'$, $w=|d|$, $\kappa=cE/(ab)$ and
$$
 M=I-PP^t/E^2,\qquad H=M^{-1},\qquad
 B=\frac{(d^t H d)I-Hd\,d^t}{2\kappa}.
$$
$B$ is a test matrix with energy units, unrelated to the magnetic field. Its columns are perpendicular to $d$. Write $\partial=\nabla_p-\nabla_{p'}$. For the product $f f'$ of the two actual phase densities, any vector $h(P,E)$ and normalized pair average $\langle\cdot\rangle$,
$$
 \boxed{\langle h\cdot d\rangle
 =\langle (B h)\cdot\partial\log(f f')\rangle .}                      \tag{1}
$$
This product belongs to the [locked reference operator](fixed47/Standard.md). It makes no independence assumption for nuclear events. Require positive counts, valid integrations by parts and finite moments used below. At zeros use the product derivative or a justified entropy limit.

To see (1), fix $P,E$ and put
$$
 r=p-\frac{s+(m^2-m_i^2)c^2}{2s}P,\qquad y=M^{1/2}r .
$$
The identity $2(Ea-P\cdot p)=s+(m^2-m_i^2)c^2$ gives $d=\kappa M r$. Substitution into the mass shell gives constant $|y|^2=[s+(m^2-m_i^2)c^2]^2/(4s)-m^2c^2$. On a nondegenerate shell the entire sphere occurs. The implied energies are positive at the starting pair and cannot change sign on the connected sphere since the mass shells exclude zero. At fixed $P$, $\nabla_p E=d/c$ with $p'=P-p$. Thus the conditional measure from $d^3p\,d^3p'/(ab)$ is proportional to $dS_p/|M r|$, hence uniform in the sphere coordinates by the linear change of variables.

On that uniform sphere, integration by parts using $\Delta_{S^2_{|y|}} y=-2y/|y|^2$ gives, for any smooth scalar $F$,
$$
 \int (|y|^2 H-r r^t)\partial F\,dS_y=2\int r F\,dS_y .
$$
Indeed conjugate the ordinary tangential projection by $M^{-1/2}$. Multiply by $c E M/2$, take $F=f f'$ and return to ordinary pair volume. Since $B=\kappa (|y|^2 H-r r^t)M/2$, this proves (1). One may localize in $P,E$ before integration. Coincidence has zero volume for ordinary densities.

## 2. A shape-independent dissipation bound

Let $A$ be the reference kernel, $\Gamma_{ei}=Z_i^2\Gamma_{ee}$ for ion charge $Z_i e$, and $\mathcal D_{ei}$ the contribution of this unlike pair to [entropy production](entropy52.md), counting both orders with the half factor. For any such $h$,
$$
 \boxed{\mathcal D_{ei}\ge
 \frac{4\Gamma_{ei} n_e n_i}{m^2}
 \frac{\langle h\cdot d\rangle^2}
 {\langle |h|^2 w^5\gamma^4(\gamma')^6\rangle}.}                      \tag{2}
$$
A zero denominator requires zero numerator. Cauchy–Schwarz in (1) uses the matrix $A$ and its inverse on $d^\perp$. Here is the needed uniform estimate, including counterstreaming and nearly parallel pairs.

Rotate $v/c,v'/c$ to $(x,z,0),(x',z,0)$ with $x>x'$. Put $\nu=1-z^2$, $u=P_1/E$, so $u^2<\nu$, $P_2/E=z$. By the [velocity form](bb51.md),
$$
 A^\dagger=\frac{w\sqrt\nu}{(\nu-xx')^2}\operatorname{diag}(0,\nu,1).
$$
The second and third rows of $2\kappa B/w^2$ are $(-H_{21},H_{11},0)$ and $(0,0,H_{11})$. Since $H_{21}/H_{11}=zu/\nu$, we have $\nu(1+H_{21}^2/H_{11}^2)\le1$. Also $H_{11}/\kappa=abE\nu/(cs)$. Now
$$
 s\ge m_i^2c^2+mm_i c^2\gamma/\gamma',\qquad
 1/(\nu-xx')\le\gamma\gamma'.
$$
The first uses $2(1-v\cdot v'/c^2)\ge1/(\gamma')^2$. The second uses the relative Lorentz factor being at least one. Thus $E m_i c\le s\gamma'$ and $\|B^t A^\dagger B\|\le m^2 w^5\gamma^4(\gamma')^6/4$, proving (2).

**Tails.** In (2) one can replace the fifth-moment weight inside the integral by
$$
 \min\!\left(w^5\gamma^4(\gamma')^6,\frac{c^2 E^2 w}{4m^2}\right).
$$
Indeed $s\ge2ab(\nu-xx')$ and $(\nu-xx')^2\ge\nu w^2/c^2$, since the difference is $(\nu-x^2)(\nu-(x')^2)$. Apply both inequalities in
$\|B^t A^\dagger B\|\le w^5 a^2 b^2 E^2\nu^{5/2}/(4 c^2s^2(\nu-xx')^2)$.
Thus even second momentum moments suffice for constant $h$. With only kinetic energies, localize $h$ to $K_e+K_i\le\Lambda$ and debit the lost mean velocity difference by $2c\langle K_e+K_i\rangle/\Lambda$. This cuts the test alone.

**Use both currents together.** With constant $h$ along the mean difference and $L_i=\langle w^5\gamma^4(\gamma')^6\rangle$, sum the disjoint pair productions and apply Cauchy–Schwarz over ions. With all positive species included and electrons the only negative charges,
$$
 \mathcal D\ge
 \frac{4\Gamma_{ee}n_e}{m^2 e^2}
 \frac{|j_p-\rho_p\bar v_e|^2}{\sum_i n_i L_i},\qquad
 \bar v_e=\frac{\int v f}{n_e}.                                      \tag{3}
$$
Additional negative species require a separate current correction. In particular a common drift of net charge is not priced by (3).

To include [the weighted current](weighted52.md) take $h=h_0+h_1\lambda(K_e+K_i)$ with constant vectors and $\lambda(t)=t(1+t/(2mc^2))/(2\Theta_*)$. This depends only on the conserved total energy. The electron part of $\langle\lambda(K_e)d\rangle$ is $j_2/(-en_e)$. Keep the ion term $-\langle\lambda(K_e)v'\rangle$ and add $\langle(\lambda(K_e+K_i)-\lambda(K_e))d\rangle$. Optimize the ratio in (2) over the two vectors simultaneously. The quadratic denominator requires the corresponding higher moments. Never add two independent lower bounds for the same pair.

## 3. Reserve entropy when bounding the collision source

There is also a joint bound for the signed reference collision contribution $C_2$ in [the electron balance](weighted52.md). Use the pair inner product $(U,V)$ integrating $U^t A V$ against $\Gamma_{\alpha\beta}f_\alpha f_\beta'/2$ over all ordered pairs, both momenta, the common gas and the stipulated interval and ensemble average. Put $Z=\partial\log(f_\alpha f_\beta')$, $G=\partial(\psi_\alpha+\psi'_\beta)$ with $\psi_e=-eY_2$ and all other $\psi$ zero. Put $U=A^\dagger Bh$ on selected electron–ion pairs, extend antisymmetrically to the reversed order and take zero elsewhere. Write
$$
 J=(Z,U),\qquad R=(U,U)>0,\qquad D=(Z,Z),\quad b=(G,U).
$$
Equation (1) computes $J$ from the velocity differences, with the common $\Gamma_{ei} n_e n_i$ factors. The cross term $b$ uses $G^t Bh$ in the selected integrals since $Bh\perp d$. Subtracting the orthogonal projections onto $U$ yields
$$
 \left|C_2-bJ/R\right|^2\le
       \big((G,G)-b^2/R\big)\big(D-J^2/R\big).
$$
Indeed $C_2=(G,Z)$ by its negative-pairing convention. This tests the same production allowance twice only through an exact projection. If the selected rows force substantial production, keep the signed centre as well as the reduced radius. The algebra applies to actual joint data and any compatible bounds after enclosing the entire expression.

## 4. What a 40 kW allowance buys

For pointwise charge-neutral H, D or D–T plasma containing only singly charged fuel ions and electrons, suppose **only the radial marginals** are those of rest Jüttner laws with possibly different temperatures at most $T$ keV. The following equally applies whenever the indicated $L_i$ ceiling is verified directly. Put $t=T/510$, $\Theta_*=10$ keV in joules. The [interval check](kinetic53/drag53.py) gives
$$
 L_i\le C c^5 t^{5/2},\qquad \Theta_* \mathcal D\ge \eta_* |j_p|^2 .
$$

| $T$ in keV | $C$ ceiling | $\eta_*$ floor in Ω m |
|---:|---:|---:|
| 0.2 | 43.14 | $4.73\times10^{-6}$ |
| 1 | 43.55 | $8.39\times10^{-8}$ |
| 5 | 45.65 | $1.43\times10^{-9}$ |
| 10 | 48.40 | $2.38\times10^{-10}$ |
| 20 | 54.32 | $3.76\times10^{-11}$ |

For verification set $\theta$ equal to temperature divided by rest energy, $\beta$ equal to speed divided by $c$. With $X$ gamma distributed with shape $3/2$ and unit rate, define
$$
\begin{aligned}
 G_k(q)&=\mathbb E[(1+qX)^{k+1}(1+qX/4)],\\
 F_k(q)&=\frac{2^{5/2}}{\Gamma(3/2)}
 \int_0^\infty x^3 e^{-x}(1+qx/2)^3(1+qx)^{k-4}\,dx .
\end{aligned}
$$
For $k=4,6$ these bound $\mathbb E\gamma^k$ and $\mathbb E(\beta^5\gamma^k)/\theta^{5/2}$ respectively whenever $\theta\le q$. Use the radial density in [the lift](Lift50.md), normalization at least its Gaussian value and $\sqrt{1+qX/2}\le1+qX/4$. With $b=t/1800$ bounding ion temperatures in rest units, Minkowski for $w\le|v|+|v'|$ gives a sufficient $C$ of
$$
 \left[(F_4(t)G_6(b))^{1/5}+(F_6(b)G_4(t))^{1/5}/\sqrt{1800}\right]^5 .
$$

Thus on any moving cold subset obeying the first row, $\Theta_*\overline{\int\mathcal D}\le40$ kW across the containing cut requires $\overline{\int_{\rm cold}|j_p|^2}< (92{,}000)^2$ in SI. A root mean square current density of 100 kA/m² through an average one cubic metre there is impossible. This tests the squared current before time and phase averaging. A signed time mean gives a weaker necessary bound by Jensen. A cold rim of negligible current can pass. The hot rows alone give much weaker restrictions. No lower bound on cold current or actual entropy budget follows just from the nine charts. Neither the reference production nor its weighted value is a direct physical energy loss. Retain the mandatory discrepancy, entropy sources and real boundary fluxes.
