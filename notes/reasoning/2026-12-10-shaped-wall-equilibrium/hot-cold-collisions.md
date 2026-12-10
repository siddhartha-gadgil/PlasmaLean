# Coulomb relaxation of the smooth hot–cold launch

A cold-tag energy ceiling equal to its initial energy fails on every positive pulse for the stated launch in a smooth one-species Vlasov–Landau solution with positive Coulomb logarithm, provided $0<\delta\le\beta<1$ and the edge region has positive volume. Cold particles gain energy at a strictly positive initial rate. The physical distribution also changes immediately. Its fourth velocity moment falls wherever the two local temperatures differ. Local number density and total kinetic-energy density are both collision invariants. The heat exchanged between tags therefore does not measure how rapidly the observable 100:1 core-to-edge mixture-temperature contrast is lost.

## Landau weak form and exchange coefficient

Use three velocity dimensions, nonrelativistic particles of mass $m$ and charge $q$, SI units, and temperatures $\Theta$ in joules. Tags remember each particle's initial population and have identical physical mass and charge. With a common fixed $\ln\Lambda>0$, bilinearity gives the usual one-species Landau equation for $F=f_c+f_h$ by summing the tagged equations. A prescribed space-dependent common logarithm gives the same pointwise launch calculation. Write $P_u=I-u\otimes u/|u|^2$, $A(u)=P_u/|u|$, $k_q=q^2/(4\pi\varepsilon_0)$, and $\Gamma=2\pi k_q^2\ln\Lambda/m^2$. For the collision of population $i$ against $j$ the weak form is

$$
 \int \psi(v) C_{ij}(v)\,dv =
 -\Gamma\iint f_i(v) f_j(w)\,\nabla\psi(v)\cdot A(v-w)
 [\nabla\log f_i(v)-\nabla\log f_j(w)]\,dv\,dw.
$$

A tagged energy tests only one population, so its expression has no pair-counting factor $1/2$. The SI normalization follows from equations (1.2), (1.3) and (1.6) of Carrillo, Hu and Van Fleet. [Carrillo, Hu and Van Fleet, original Landau operator](https://doi.org/10.1007/s10440-024-00692-9)

Take centered Maxwellians $M_i=n_i(m/2\pi\Theta_i)^{3/2}\exp[-m|v|^2/(2\Theta_i)]$. Put $K(v)=m|v|^2/2$ and define $Q$ positive for energy entering the cold tag. Because $A(v-w)w=A(v-w)v$, its launch rate is

$$
 Q=\Gamma m^2 n_c n_h(1/\Theta_c-1/\Theta_h)
 \mathbb E[|P_U V|^2/|U|].
$$

Here $V,W$ are independent normalized cold and hot Gaussian velocities and $U=V-W$. Write $a=\Theta_c/m$, $b=\Theta_h/m$, $s=a+b$. Conditional on $U$, $V=(a/s)U+Y$ with independent $Y\sim N(0,(ab/s)I)$. The two transverse coordinates contribute $2ab/s$, and radial integration gives $\mathbb E|U|^{-1}=\sqrt{2/\pi}/\sqrt{s}$. The exact launch rate in W/m³ is therefore

$$
 \boxed{Q=4\sqrt{2\pi}\,\frac{k_q^2\ln\Lambda}{\sqrt m}\,
 n_c n_h\,\frac{\Theta_h-\Theta_c}{(\Theta_h+\Theta_c)^{3/2}}.}
 \tag{1}
$$

The hot tag loses the same energy. Dividing (1) by $3n_c/2$ gives the instantaneous collisional temperature derivative. Its magnitude agrees with the equal-mass Landau–Spitzer benchmark of Turrell, Sherlock and Rose, equation (6.3). The sign here specifies energy entering the cold population. The identity holds at a Maxwellian pair for any positive temperatures in the stated model. Maintaining two Maxwellians after launch is a separate closure assumption. [Turrell, Sherlock and Rose, §6](https://doi.org/10.1017/S0022377816000131)

## A physical moment independent of tag observation

Define $M_2=\int K^2 F\,dv$. Add the fourth-moment tests for both tags. Before Gaussian averaging the tagged energy integrand is multiplied by $m(|v|^2-|w|^2)$. Indeed $\nabla K^2=m^2|v|^2v$, and projection normal to $u$ identifies $P_uv=P_uw$. Conditioned on $U$, the factor $|V|^2-|W|^2=((a-b)/s)|U|^2+2Y\cdot U$ multiplies $|P_UY|^2/|U|$. The odd conditional term integrates to zero, and $\mathbb E|U|/\mathbb E|U|^{-1}=2s$. This yields

$$
 \left.\partial_t M_2\right|_{\rm coll,0}=-2(\Theta_h-\Theta_c)Q. \tag{2}
$$

The right side is strictly negative wherever both populations are present at unequal temperatures. For a centered isotropic launch it is also the full initial Eulerian derivative. The streaming flux of $K^2$ vanishes identically in space, and magnetic and electric terms have vanishing moment at that instant. Equations (1)–(2) as written concern **one physical species with self-collisions**. In a D–T–electron Landau system, other species contribute collision terms to each species' moments.

## Failure of the saturated cold-energy budget

The reference has $n_h=(1-\beta)n_0$, $n_c=(\beta+99\chi)n_0$, $\Theta_h=(1-\delta)p_0/n_h$, and $\Theta_c=\delta p_0/n_c$, with $0\le\chi\le1$. For $0<\delta\le\beta<1$, (1) is nonnegative everywhere and positive where $\chi>0$. Initially $E=0$, each kinetic energy flux is zero by velocity parity, and a specular wall contributes no energy flux. For a solution differentiable in this integrated moment the whole cold energy satisfies

$$
 \mathcal K_c'(0+)=\int_\Omega Q\,dx>0.
$$

For every $T>0$ there is $0<t<T$ at which $\mathcal K_c(t)>\mathcal K_c(0)$. In fact the inequality holds throughout a sufficiently short right-hand interval. This invalidates the collisionless ceiling $F_0=\mathcal K_c(0)$ for this launch. With $0<\beta<\delta$, the cold tag can cool at central points, and the sign of the integral needs checking.

The convex hot entropy Casimir has collisional derivative $Q/\Theta_h$ per unit volume at launch, from $\log M_h=\mathrm{const}-K/\Theta_h$. The cold Casimir derivative is $-Q/\Theta_c$. Thus the separate hot conservation law used in the collisionless relative-energy identity already fails to first order. Their summed derivative is nonpositive. The entropy of the untagged physical distribution is $\int F\log F$, distinct from the sum of tagged entropies. For fixed $0<\beta<1$ and positive edge density, (1) tends to a nonzero positive limit as $\delta\downarrow0$ at fixed $\ln\Lambda$, whereas the initial cold energy density is $(3/2)\delta p_0$. Their ratio, energy divided by initial gain rate, is consequently $O(\delta)$. Extrapolating towards zero cold temperature requires a separate check of the weak-coupling and ionization assumptions. [Collisionless budget](../../../PlasmaLean/Theory/Kinetic/HotColdEnergy.lean) · [Landau entropy law, equations (1.9)–(1.11)](https://doi.org/10.1007/s10440-024-00692-9)

## Edge example

Choose $\beta=\delta=0.05$, $p_0/n_0=10$ keV for each species, $\chi=1$ and $\ln\Lambda=15$. Then $\Theta_h=10$ keV, $\Theta_c=5.04796$ eV and the combined edge moment temperature is 100 eV. The reference densities $n_0$ are $10^{20}$ m⁻³ for electrons and $5\times10^{19}$ m⁻³ for each fuel ion. Use $e=1.602176634\times10^{-19}$ C, $\varepsilon_0=8.8541878128\times10^{-12}$ F/m and masses $(9.1093837\times10^{-31},3.3435838\times10^{-27},5.0073567\times10^{-27})$ kg. Each row evaluates **only the same-species contribution** at the initial edge point.

| Physical species | Cold-tag gain $Q$ (W/m³) | Initial cold energy divided by $Q$ | Initial hot energy divided by $Q$ |
| --- | ---: | ---: | ---: |
| Electron | $1.9692\times10^{11}$ | 61.0 ns | 1.16 µs |
| Deuteron | $8.1260\times10^8$ | 7.39 µs | 140 µs |
| Triton | $6.6401\times10^8$ | 9.05 µs | 172 µs |

These local clocks divide energy densities by instantaneous internal exchange. The charge state and Coulomb logarithm are prescribed. A wall heat load requires a boundary trace; an elapsed equilibration time requires a subsequent evolution. For example, an independently proved bound $\mathcal K_c'(t)\ge Q_0-Lt$ through $T$ gives gain at least $Q_0T-LT^2/2$, where $Q_0$ is the integrated initial rate. The launch calculation supplies $Q_0$ and leaves $L$ open.

## Spatial pressure at second order in time

For a **single physical species** in a smooth source-free solution, write $\mathcal E(x,t)=\int KF\,dv$ for local kinetic-energy density. Suppose $E(x,0)=0$, the initial velocity distribution is the centered isotropic mixture above, and the initial scalar pressure is spatially constant. A neutralizing background or compensating species is needed to realize Gauss's law for a one-sign plasma with zero electric field. The dynamics of any compensating species require separate treatment. Assume sufficient regularity to differentiate the following moments twice and integrate by parts.

Let $J_{\mathcal E}=\int Kv F\,dv$. Electric work and its first derivative vanish at launch because both $E$ and current initially vanish. In the equation for $J_{\mathcal E}'(0)$ the isotropic self-collision operator has vanishing odd moment, and the magnetic force annihilates the initial isotropic velocity law. The remaining transport tensor is $\int Kv_iv_jF\,dv=\delta_{ij}\,2M_2/(3m)$. Therefore $\mathcal E'(0)=0$ and

$$
 \mathcal E''(0)=\frac{2}{3m}\Delta M_2(0)
 =\frac{5}{2m}(\delta p_0)^2\Delta(1/n_c).
$$

Here $M_2(0)=(15/4)(n_h\Theta_h^2+n_c\Theta_c^2)$. Mean flow has zero initial acceleration because mean flow and electric force vanish and $\nabla p_0=0$. Thus $n'(0)=n''(0)=0$ and centered scalar pressure has $p''(0)=\tfrac{5}{3m}(\delta p_0)^2\Delta(1/n_c)$. If $\chi$ is nonconstant on a bounded connected vessel and constant on a collar of its boundary, the Neumann flux of $1/n_c$ vanishes. Its Laplacian integrates to zero and cannot vanish identically, since a Neumann harmonic function there is constant. Hence at some interior point $p''(0)<0$, and a pointwise saturated floor $p\ge p_0$ throughout the vessel cannot persist on any positive interval. This effect also occurs without collisions and initially acts in the transition region. Core and edge plateaus have zero launch curvature. A pulse with slack or a loss of the 100:1 plateau contrast cannot be decided from this derivative. No multispecies analogue for a species-local second derivative is assumed.

Lean checks the pair reductions for the energy and fourth-moment weak integrands and the saturated-budget obstruction from a positive right derivative. The Gaussian averaging, spatial-moment calculation and numerical example are derived in this note. [LandauLaunch.lean](../../../PlasmaLean/Theory/Kinetic/LandauLaunch.lean)
