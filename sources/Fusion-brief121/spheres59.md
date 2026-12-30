# The collision spheres and their projective quantization

Here the complex-geometric idea gives **convergent lower bounds**. Quantize the sphere of relative directions at fixed total four-momentum. This differs from the [one-particle sphere](Quantum51.md) at fixed speed. The round sphere is $\mathbb{CP}^1$ with its metric scaled to unit radius. We will recover the whole reference angular entropy cost in a monotone limit. The calculation refines the pair-sphere arguments in the supplied proofs and [the differential current test](drag53.md).

## 1. Exact geometric weak form

For an ordered species pair use momenta in SI. Write $a=\sqrt{m_a^2c^2+|p|^2}$, $b=\sqrt{m_b^2c^2+|p'|^2}$, $P=p+p'$, $E=a+b$ and $s=E^2-|P|^2$. Here $E$ is total energy divided by $c$. Use the standard's dimensionless relative Lorentz factor $r$ and $h=r^2-1$. Away from threshold set
$$
 k=\frac{m_a m_b c^2\sqrt h}{\sqrt s},\quad
 d=\frac{s+(m_a^2-m_b^2)c^2}{2s},\quad
 L=(I-PP^t/E^2)^{-1/2},\qquad p=dP+kL\omega .
$$
The entire unit sphere occurs. Indeed $2(Ea-P\cdot p)=2sd$ gives $(p-dP)^t L^{-2}(p-dP)=k^2$ by squaring, and the two energies cannot change sign on that sphere. The gradient of $E$ at fixed $P$ is $E L^{-2}(p-dP)/(ab)$. Coarea and $\det L=E/\sqrt s$ give, using **ordinary area** on the unit sphere,
$$
 dp\,dp'=\frac{abk}{\sqrt s}\,dP\,dE\,d\omega,\qquad
 A_{ab}=\frac{r^2}{c\gamma_a\gamma_b\sqrt h}\,L(I-\omega\omega^t)L.
$$
For the tensor insert $L^2=I+PP^t/s$, $L\omega=(p-dP)/k$ and expand. The [algebra check](kinetic59/sphere59.py) compares the three dyadic coefficients directly. For any test of the pair, its angular gradient is $k(I-\omega\omega^t)L\partial$ applied to that test. Thus the weak bracket on this pair is a round-sphere integral with scalar weight
$$
 d\Lambda_{ab}=\frac{\Gamma_{ab}r^2}{c h}\,dP\,dE.
$$
The factors $ab/(\gamma_a\gamma_b)=m_am_b c^2$ and $k\sqrt s=m_a m_b c^2\sqrt h$ explain the cancellation. With $F=f_a(p)f_b(p')$ and the angular Laplacian negative on nonconstant harmonics,
$$
 \begin{aligned}
 \sum_a\int\phi_a C_a^0\,dp
    &=\tfrac12\sum_{ab}\int d\Lambda_{ab}\int F\,\Delta_\omega\phi^\oplus\,d\omega ,\\
 \mathcal D^0
    &=\tfrac12\sum_{ab}\int d\Lambda_{ab}\, I(F),\qquad
 I(F)=4\int|\nabla_\omega\sqrt F|^2\,d\omega .
 \end{aligned}                                                     \tag{1}
$$
Use legitimate weak integration, with localization away from degeneracy and controlled limits. For polynomial tests in four-momentum the weak integral on each sphere uses only finitely many harmonics because the energies also depend affinely on $\omega$. For example $\Delta_\omega p=-2(p-dP)$ gives momentum exchange from degree one. A vanishing first harmonic leaves the entire higher angular cost. The weight and the pair product in (1) belong to the reference operator alone.

## 2. Monotone finite matrices

Use the standard Pauli matrices $\sigma_i$ and unit spinor $z$ with $zz^*=(I+\omega\cdot\sigma)/2$. Let $P_j=(zz^*)^{\otimes j}$ act on the symmetric power of dimension $j+1$, dual to the holomorphic sections of $\mathcal O(j)$. Define
$$
 M_j=\int F P_j\,d\omega,\qquad
 S_{j,i}=\left.\sum_{\rm slots}\sigma_i^{(\rm slot)}/2\right|_{\rm sym},
 \qquad Y_{j,i}=i[S_{j,i},M_j].
$$
In $Y$ the multiplying $i$ denotes the imaginary unit. Put $D_i=(e_i\times\omega)\cdot\nabla_\omega$. The spin action gives $D_i P_j=-i[S_{j,i},P_j]$. Integration by parts gives $Y_{j,i}=\int (D_i F)P_j$. For Hermitian matrices $X_i$ set
$$
 I_j=\sup_{X_i}\sum_{i=1}^3
     \left(2\operatorname{tr}(X_iY_{j,i})-\operatorname{tr}(M_j X_i^2)\right).
$$
Every trial is **linear in the measured moments**, so its lower bound can be used even with intervals and uncertain high modes. Products are formed before lifting. The precise result is
$$
          0=I_0\le I_1\le\cdots\le I(F),\qquad \sup_j I_j=I(F).           \tag{2}
$$
Here assume $F$ integrable, nonnegative, with finite Fisher integral, interpreted through $\sqrt F\in H^1$. Vacuum gives zero. In an eigenbasis of $M_j$ with eigenvalues $\lambda_\alpha$, solve the anticommutator equation $M_jX_i+X_iM_j=2Y_{j,i}$. The value is $\sum_{i,\alpha,\beta}2|(Y_{j,i})_{\alpha\beta}|^2/(\lambda_\alpha+\lambda_\beta)$ on positive denominators. On a joint null block $Y$ vanishes. The variational form avoids conditioning on small eigenvalues.

**Upper bound.** With symbol $X(\omega)=\operatorname{tr}(X P_j)$, the variance inequality $X(\omega)^2\le\operatorname{tr}(X^2P_j)$ and completion of squares give $I_j\le\sum_i\int |D_i F|^2/F=I(F)$. The last equality follows from $\sum_i(e_i\times\omega)(e_i\times\omega)^t=I-\omega\omega^t$.

**Monotonicity.** Compress $X\otimes I_2$ from the product of level $j$ and one spinor to level $j+1$. Its symbol is unchanged, and the symbol of its square cannot increase, by orthogonal projection. The linear term is unchanged as well. This proves the inequality for every trial.

**Sharp limit.** For continuous real $a$ take $X=(j+1)\int a(\eta)P_j(\eta)\,d\eta/(4\pi)$. This sends 1 to the identity by the binomial formula. Its symbol is $B_j a$, convolution with the normalized kernel proportional to $[(1+\omega\cdot\eta)/2]^j$. It converges uniformly to $a$ by concentration in every fixed spherical cap. Also $\operatorname{tr}(X^2 P_j)\le B_j(a^2)$ by Cauchy–Schwarz, testing $X$ between a coherent unit vector and any other unit vector and using the identity resolution. Consequently the limiting lower bound includes $\sum_i\int(2a_iD_iF-a_i^2 F)$. Continuous functions are dense in $L^2(F\,d\omega)$. Take the supremum to prove (2). This works on every sphere, so monotone convergence recovers (1) after spacetime and ensemble integration. If matrices are pooled first, convexity can lose production.

When the scores $a_i=D_i\log F$ are Lipschitz with constants $L_i$ in chord distance, completing the square under the convolution gives
$$
       0\le I(F)-I_j\le\frac{4\,\operatorname{tr} M_j}{j+2}\sum_i L_i^2 .
$$
Indeed the mean squared chord under the kernel equals $4/(j+2)$. This upper error needs actual score regularity. Lower bounds from any fixed trial do not.

## 3. Tests that work at low degree

Write $m_0=\int F$, $m_1=\int\omega F$. Inserting the two eigenvalues $(m_0\pm|m_1|)/2$ gives $I_1=2|m_1|^2/m_0$. Identical particles have $m_1=0$. With a unit pole $e$ let $s_2=\int(e\cdot\omega)^2 F/m_0$. Direct Cauchy–Schwarz using $\Delta_\omega x^2=2-6x^2$, $x=e\cdot\omega$, gives another witness,
$$
        I(F)\ge m_0\frac{(3s_2-1)^2}{s_2(1-s_2)} .
$$
Indeed $\int|\nabla x^2|^2 F\le4m_0s_2(1-s_2)$ by Jensen. This requires only $M_2$. Use the best bound or one joint test, never a sum of prices for the same modes.

For an exact check on convergence take $F=(1+P_2(\omega_3))/(4\pi)$ with $P_2(x)=(3x^2-1)/2$. Then $I_1=0$, $s_2=7/15$ and the scalar witness is $9/14$. The matrix computation is diagonal in the monomial basis. Its entries are beta means of $1+P_2(2t-1)$ divided by $j+1$, with beta parameters $j-r+1,r+1$ for $0\le r\le j$. The [script](kinetic59/sphere59.py) computes these and the adjacent spin couplings by exact rational arithmetic. Direct integration of $18x^2(1-x^2)/(1+3x^2)$ on $[0,1]$ gives the target. At level 1024 the lower bound is above 1.1561 against an exact value between 1.1632 and 1.1633. This example exercises the angular machinery, with no assignment of such a product to a discharge.

**What is still nonlinear.** At fixed spacetime and realization, undo the coordinate change and put all species and momenta on one disjoint union. On any finite partition the ordinary reference pair masses must be the outer product of the count vector with itself. This includes cross cells and diagonal cells. Consistency on a generating algebra determines the product measure by uniqueness for finite measures. Positivity of $M_j$ alone cannot enforce these identities, the reaction pair law or the trace and field equations. This is why the exclusion proofs work with common distributions.
