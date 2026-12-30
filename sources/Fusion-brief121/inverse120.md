# Local rates from a single set of particles

## 1. A simultaneous inverse

Can the particles carrying a specified stress and current also set how those quantities start to change? Take electrons and a finite nonempty set of massive positive ion species. Use the full ordered relativistic Beliaev–Budker operator of the fixed standard. Write $u=p/(m_s c)$, $a=(1+|u|^2)^{1/2}$ and use densities per $d^3u$. Fix strictly positive smooth rapidly decreasing distributions with rapidly decreasing derivatives. Take any finite list of real smooth tests $\psi_s(u)$ with derivatives of at most polynomial growth at every order. Compute each **rate** by summing the integrals of $\psi_s C_s^0$ over species and momentum.

* Remove dependencies modulo species counts, total momentum and total energy. These are rows $\psi_s=\alpha_s+m_s(b\cdot u+d a)$ with common $b,d$.
* Prescribe **any finite list** of smooth linear moments to preserve separately in each species. They can include the moments whose rates are calculated and their velocity fluxes.
* Arbitrarily close to the original ion distributions one can choose smooth positive ion distributions preserving those moments such that changes of the **electrons alone**, still preserving their assigned moments, give every sufficiently small simultaneous change of the remaining rates. Perturbations have compact momentum support. Closeness of the ion perturbation can be in any given finite number of derivatives with fixed positive continuous weights.

The inverse is local in the rates. No lower on its radius uniform in the tests is asserted. Arbitrary independent powers cannot be assigned to a system with conserved energy. The proof resolves two successive singularities of the collision kernel.

## 2. The interaction seen from the electron row

Use [operator84](operator84.md) for $M,B,K$, with the common $c$ in the prefactor. Put $\eta=m_e/m_s$. Varying the electron distribution against an ion partner at $w$ gives, up to positive $\kappa_{es}$, the rate weight
$$
 \begin{aligned}
 R_s(u,w)={}& M:(\psi_e''(u)+\eta^2\psi_s''(w))\\
      &+(B-\eta K)\cdot(\nabla\psi_e(u)-\eta\nabla\psi_s(w)).
 \end{aligned}                                                    \tag{1}
$$
Integrate both ordered rows by parts, using $B=\operatorname{div}_u M$ and $K=\operatorname{div}_w M$. The first derivatives of $M$ have no contact measure. The same formula with $\eta=1$ and electron partner differentiates the self pair, counting both slots. A smooth partner gives a smooth weight by changing variables to $u-w$ and using the simultaneous derivative bounds of operator84 §3. On momentum compacts the singularity costs at most $C|u-w|^{-2}$. Large second momenta cost polynomial weights.

Put $d=u-w$, $G=I-uu^t/a^2$, $D=G^{1/2}$ and $q=Dd$. Thus $\det D=1/a$. At fixed $u$,
$$
 \begin{aligned}
 M&=a^{-2}D^{-1}\left(\frac I{|q|}-\frac{qq^t}{|q|^3}\right)D^{-1}+O(1),\\
 B-\eta K&=-2(1+\eta)a^{-2}\frac{D^{-1}q}{|q|^3}+O(|q|^{-1}).
 \end{aligned}                                                     \tag{2}
$$
Use $2(r-1)=|d|^2-(a-b)^2$, $b=\sqrt{1+|w|^2}$ and $S=hI-dd^t+(r-1)(uw^t+wu^t)$ in the numerator. After removing the indicated powers the remainders are smooth in $u$, direction and nonnegative radius near coincidence. Each derivative in $d$ costs at most one inverse radius by factoring the smooth expressions and using positive definiteness of $G$ on compacts.

## 3. A velocity plane distinguishes first derivatives

For constant $l\ne0$, insert a localized ion perturbation proportional to $(l\cdot(w-u_0))_+^k$ near $u_0$, with smooth cutoff one there. Take an integer $k$ larger than the requested differentiability order by at least four. Smooth this temporary law in §5. Put $N=D^{-1}l/|D^{-1}l|$ at $u_0$. Smoothness of the integrated rate weight near this centre requires
$$
        N^t D^{-1}(\nabla\psi_e-\eta\nabla\psi_s)(u_0)=0.           \tag{3}
$$
For each $u$ change integration variables using $D$ at $u$ and align the third axis with $D^{-1}l$. The normal distance in the kernel becomes $z=l\cdot(u-w)/|D^{-1}l|$. Integration of $q/|q|^3$ over a tangential disk gives singular part $2\pi N\operatorname{sgn}z$. Tangential components average to zero. Use a fixed small disk locally. The contribution away from its centre is smooth. The Jacobian and normal rescaling are smooth and strictly positive.

Convolving this sign with the one-sided power produces a jump in derivative $k+1$ in the normal coordinate $l\cdot(u-u_0)$. Lower order terms have no such jump. Change the integration coordinate to $l\cdot d$ and transfer $k+1$ derivatives to the power. They give a delta on the plane. The tangential integral of an order $-1$ remainder is continuous across it by domination by $C/|q_{\rm tan}|$. Terms differentiated on the explicit smooth parameters instead use integrable kernels and derivatives of the power through order $k$. This proves (3).

## 4. A second test and the geometry of energy

Consider combinations for which $\psi_s/m_s$ have a common gradient with primitive $T$. The gradient difference in (1) starts with $m_e T''(u)d$. Set $H=D^{-1}T''(u)D^{-1}$. The order $-1$ part of (1) is
$$
  m_e(1+\eta)a^{-2} H:
       \left(\frac I{|q|}-3\frac{qq^t}{|q|^3}\right).             \tag{4}
$$
The coefficient three includes the drift. The nonsmooth part of the integral of that matrix over a tangential disk is
$$
                      -4\pi(3NN^t-I)|z| .
$$
Indeed $1/|q|$ contributes $-2\pi|z|$, and $z^2/|q|^3$ contributes $2\pi|z|$. The two tangential diagonal entries of $qq^t/|q|^3$ are equal after integration and their sum is the difference of these scalar integrals. Derivative $k+2$ therefore has a jump unless
$$
                    3N^tHN-\operatorname{tr}H=0.                 \tag{5}
$$
The order zero remainder has continuous first normal derivative after tangential integration by the integrable majorant of §3 for its first derivative.

Vanishing for all planes implies $T''=\lambda(u) a''(u)$ where $a''=G/a$. Equality of mixed third derivatives gives $\partial_i\lambda\,a''_{jk}=\partial_j\lambda\,a''_{ik}$. Distinct rows of $a''$ are independent. Hence $\lambda$ is constant. The remaining freedom is affine plus a multiple of relativistic energy. Conversely every such row cancels in the paired weak form. The curvature of the energy graph identifies the precise obstruction.

## 5. Finite selection, smoothing and inversion

Select finitely many points, partners and planes in (3) cutting the span down to the kernel of **all** first differences. Choose further points and planes cutting the remainder down to the kernel of (5) for every point and direction. Take distinct points by small displacements preserving rank and disjoint balls for the perturbations. Restore the prescribed ion moments by smooth compact corrections. Such corrections exist because the moment vectors of smooth tests span the range on compactly supported integrable inputs by density and finite dimensionality. Keep every kink coefficient nonzero and sufficiently small for positivity and the desired closeness. Every other ball has smooth influence near each centre.

If a combination of the electron rate weights annihilates every smooth compact electron variation preserving its assigned moments, by linear factorization that weight is a combination of their smooth functions distributionally. Applying §§3–4 successively contradicts independence modulo the invariant rows. Thus finitely many moment-preserving smooth compact electron perturbations have an invertible rate matrix.

Smooth the ion kinks with compact mollifiers and restore the moments by the same finite right inverse. The matrix on the selected electron directions converges by local integrability of (1), with tails unchanged. Fix one sufficiently accurate smoothing. All distributions are smooth, positive and as close as requested. Add directions spanning allowed moment changes if needed. The combined Jacobian is block triangular after separating the null space of those moments. The implicit function theorem gives a locally smooth inverse, also under small changes in the finite equations in the continuously differentiable norm. Compact supports ensure positivity for small amplitudes.

## 6. Localizing the inverse in physical space

For a test $\psi_s$, streaming contributes minus the divergence of the linear moment with test $v_s\psi_s$. Include that moment in the constraints. Do the same for linear responses to each component of the fields and any smooth prescribed force when needed. This avoids spatial derivatives of unknown amplitudes in the rate equations. It gives no access to future observations as a control.

Use this conclusion only for smooth tests. Newly created species with vanishing initial density do not carry independent signed directions. Events involving perturbed electrons, material interactions and physical corrections require separate terms. Reactions among ions may be kept exactly when only electrons vary. Nonlinear observations require a chain rule accounting for dependence of their tests on the gas.

The earlier current inverse of kinetic102 treated one vector and gave an explicit radius. This theorem treats arbitrary finite lists and gives a structural restriction. Exactly matching many rates need not give a kinetic solution on a specified duration. The supports and norm of the right inverse can deteriorate with the tests.
