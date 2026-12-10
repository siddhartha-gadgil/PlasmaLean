# Can the sharp pressure interface be an exact kinetic interface?

A hot isotropic pressure trace adjoining a true vacuum across a freely traversable internal surface contradicts the ordinary particle transport jump. The same conclusion holds on any positive time interval, however short. The magnetic jump of the proposed static pressure-bearing sheet independently requires a surface current. A dispersed population, a material wall, and a layer of finite width are different physical problems. The width estimates and an exact collisionless layer below quantify one possible change of model.

## Transmission across an internal surface

Write the separating surface as \(F(x,t)=0\), with \(n=\nabla F/|\nabla F|\) from plasma to vacuum, normal speed \(U=-F_t/|\nabla F|\), and \([g]=g_{\rm out}-g_{\rm in}\). Assume a \(C^1\) surface, locally bounded electromagnetic fields with one-sided traces, and nonnegative, ordinary species distributions. Assume classical one-sided kinetic traces or a kinetic Green formula with traces locally integrable against \(|v\cdot n-U|\,dv\,dS\,dt\). The equation is in conservative form, with finite bulk Lorentz acceleration on bounded velocity sets. Collisions, if present, are local in position and have locally integrable action on compact-velocity tests. There is no material boundary, singular forcing, or source supported on the surface. Mere bulk \(L^1\) does not by itself give all these trace and moment hypotheses. For kinetic Green formulas and the different role of gas-wall reflection laws, see [Mischler, §§2–3](https://numdam.org/item/ASENS_2010_4_43_5_719_0/).

The coefficient of the surface measure in \(\partial_t f_s+v\cdot\nabla_x f_s\) is \((v\cdot n-U)[f_s]\). Derivatives in velocity of Lorentz flux and local Landau collisions supply no spatial surface measure under the stated assumptions. Testing against compact functions of velocity gives

\[
          (v\cdot n-U)[f_s]=0.
\]

The traces agree for almost every nongrazing velocity. For ordinary velocity densities the grazing plane has zero measure. A true exterior vacuum therefore forces the entire ordinary interior trace to vanish. This proves the steady result with \(U=0\) and the time-dependent result for almost every surface point and time in the interval. Time continuity of the traces upgrades the latter to every interior time. A discontinuous initial preparation at a single time is possible. For example free streaming from \(f(0,x,v)={\bf1}_{x<0}M(v)\) immediately occupies the exterior. For a centered Maxwellian of density \(n_0\), mass \(m\), and temperature in energy units \(\Theta\), the instantaneous outward number flux is \(n_0\sqrt{\Theta/(2\pi m)}\) and its outward-carried normal momentum flux is \(n_0\Theta/2\). These are initial one-way fluxes. Subsequent return trajectories affect accumulated net loss.

There is a useful formulation directly in terms of fluid moment traces. Suppose the conservative particle mass and total momentum equations hold with locally integrable Lorentz force and no surface source, and that density \(\rho=\sum m_s\int f_s\,dv\), momentum \(M=\sum m_s\int v f_s\,dv\), and uncentered momentum flux \(\Pi=\sum m_s\int v\otimes v f_s\,dv\) admit their physical one-sided traces. Multispecies Landau collisions exchange momentum internally and conserve its sum. The two normal jump identities are \([M_n-U\rho]=0\) and \([\Pi_{nn}-UM_n]=0\). Combining them against a true vacuum gives

\[
 \Pi_{nn}^- -2UM_n^-+U^2\rho^-
 =\sum_s\big(p_{s,nn}^-+m_s n_s^-(u_{s,n}^--U)^2\big)=0 .
\]

Here \(p_s\) is the species pressure tensor about the species mean \(u_s\). In particular any strictly positive normal pressure trace is impossible, including an isotropic positive trace. The moment version can be applied when one has verified the conservative moment equations and traces directly. Identifying a macroscopic pressure trace with the velocity moment of a weak kinetic trace can otherwise require uniform control of high-velocity tails. Tangency of \(B\) does not enter the proof.

## What Ampère's law requires

Full Maxwell transmission gives \(n\cdot[B]=0\), \(n\times[E]=U[B]\), and a surface current coefficient

\[
 K=\mu_0^{-1}n\times[B]+\epsilon_0U[E],\qquad
 K_t=(\mu_0^{-1}-\epsilon_0 U^2)n\times[B].
\]

These follow by taking the surface terms in Faraday's and Ampère–Maxwell's laws. The possible normal part is \(U\epsilon_0[E_n]\), the convection of surface charge. At a stationary or subluminal sheet a tangential magnetic jump requires a tangential current measure. Ordinary kinetic populations with locally integrable first moments produce a locally integrable current and cannot furnish that measure. Static tangential ideal-MHD balance with vacuum outside gives \(|B_{\rm out}|^2-|B_{\rm in}|^2=2\mu_0p_{\rm in}\). Thus both independent objections apply to the positive-pressure sheet. At the straight [close-wall seed](close-wall.md) the two tangent fields are \(B_i e_z\) and \(B_i(\sqrt{1-3s/4}\,e_z+\sqrt{s}\,e_\theta)\). Its required surface current magnitude is \((B_i/\mu_0)\sqrt{s+(1-\sqrt{1-3s/4})^2}\), while the pressure drop is \(B_i^2s/(8\mu_0)\).

## Necessary width at finite current and momentum budgets

In a static planar layer with all data depending only on the normal coordinate \(x\), integration gives

\[
 \ell\ge\frac{|[B_t]|}{\mu_0J_{\max}},\qquad
 \ell\ge\frac{|[\Pi_{nn}]|}{\|\rho_q\|_\infty\|E\|_\infty+
                                      J_{\max}\|B\|_\infty}.
\]

The first is Ampère's law, the second is the signed normal particle momentum equation \(\partial_x\Pi_{nn}=(\rho_qE+j\times B)_n\). A zero denominator requires zero numerator. The energy density \(\mathcal E_s=(m_s/2)\int |v|^2 f_s\,dv\) gives \(J_{\max}\le\sum_s |q_s|\sqrt{2\|n_s\|_\infty\|\mathcal E_s\|_\infty/m_s}\) when \(J_{\max}\) denotes the actual essential supremum of the current. Alternatively, the areal constraint

\[
 \frac{|[B_t]|^2}{\mu_0^2}
 \le 2\left(\int\sum_s\mathcal E_s\,dx\right)
       \left(\sum_s\frac{q_s^2}{m_s}\int n_s\,dx\right)
\]

follows by Cauchy–Schwarz over species, velocities and position. For a fixed magnetic jump and bounded densities the required kinetic energy per area diverges at least as \(1/\ell\). Bounds on central temperatures and densities alone allow arbitrarily large counterstreaming currents. A current limit, an uncentered energy or velocity budget, or corresponding additional kinetic assumptions are essential.

For a curved layer let \(r\) be signed distance and extend \(n=\nabla r\) along normal rays. At fixed time the first inequality persists with denominator replaced by

\[
 \mu_0 J_{\max}+c^{-2}\|\partial_t E\|_\infty+
 \|\nabla_{\Sigma_r} B_n\|_\infty+
 \|\nabla_{\Sigma_r} n\|_\infty\|B_t\|_\infty .
\]

Indeed \(\partial_r B_t=(\nabla\times B)\times n+\nabla_{\Sigma_r} B_n-(\nabla_{\Sigma_r}n)^T B_t\). Evaluate the endpoints on the same normal ray. The exact normal momentum counterpart is

\[
 \partial_r\Pi_{nn}
 =(\rho_q E+j\times B-\partial_tM)\cdot n
 +\Pi:\nabla n-(\nabla\cdot n)\Pi_{nn}
 -\operatorname{div}_{\Sigma_r}((\Pi n)_t).
\]

Thus a thin-layer estimate for a finite pulse on the shaped wall needs bounds on these additional terms. In particular, a displacement current or tangential stress gradient may help carry the load.

## A finite-width kinetic construction

There is a controlled planar substitute for a hot-to-vacuum pressure jump in collisionless Vlasov–Maxwell. Let \(E=0\), \(B=B_g e_y+A'(x)e_z\), and choose neutral bulk species \(\sum_s q_s n_{s0}=0\). The constants of particle motion \(m_s|v|^2/2\) and \(m_s v_y+q_s A(x)\) allow a smooth distribution. Write \(M_s\) for the centered bulk Maxwellian with temperature \(\Theta_s\), \(\Phi\) for the standard normal distribution function, and choose a magnetic potential scale \(\Delta^2>\max_s m_s\Theta_s/q_s^2\). Set

\[
 d_s^2=\Delta^2-m_s\Theta_s/q_s^2,\qquad
 f_s=M_s(v)\,\Phi\!\left(-\frac{A(x)+(m_s/q_s)v_y}{d_s}\right).
\]

Each species satisfies Vlasov exactly. Gaussian convolution gives \(n_s(A)=n_{s0}\Phi(-A/\Delta)\), hence exact charge neutrality. The normal momentum flux is \(P(A)=p_{\rm hot}\Phi(-A/\Delta)\), where \(p_{\rm hot}=\sum_s n_{s0}\Theta_s\). Gaussian integration by parts in \(v_y\) gives \(j_y=\sum_s\Theta_s\,dn_s/dA=P'(A)\), with \(j_x=j_z=0\). Ampère's law becomes \(-A''=\mu_0P'(A)\). Choosing \(B_->0\), the first integral

\[
 A'=\sqrt{B_-^2+2\mu_0(p_{\rm hot}-P(A))}
\]

defines a global monotone solution by separation, unique up to translation. Its varying tangential field goes from \(B_-\) to \(B_+=\sqrt{B_-^2+2\mu_0p_{\rm hot}}\). The guide \(B_g\) is constant. The 10–90% thickness satisfies

\[
 \frac{2\Phi^{-1}(0.9)\Delta}{B_+}\ \le\ell_{10\text{–}90}
 \le\frac{2\Phi^{-1}(0.9)\Delta}{B_-},\qquad 2\Phi^{-1}(0.9)\simeq2.5631.
\]

For \(A\ge\Delta\Phi^{-1}(1-\eta)\) the exterior number density and normal pressure are at most \(\eta\) times their bulk values and its squared magnetic-strength error is at most \(2\mu_0\eta p_{\rm hot}\). There are corresponding interior bounds for \(A\le-\Delta\Phi^{-1}(1-\eta)\). The exterior becomes vacuum asymptotically. This is an explicit instance of the classical canonical-momentum construction; a wide family of one-dimensional asymmetric kinetic layers is already known. [Channell (1976)](https://doi.org/10.1063/1.861357), [Mottez (2003)](https://arxiv.org/abs/physics/0401145).

The simple monotone solution cannot reproduce the close-wall seed's two magnetic vectors, even after rotating axes and adding the common guide. It has \(B_{\rm in}\cdot(B_{\rm out}-B_{\rm in})=B_-(B_+-B_-)>0\). The seed has \(B_i^2(\sqrt{1-3s/4}-1)<0\). More general two-canonical-momentum layers may change that sign. Matching on the physical torus, spectral stability, and control of collisions in the transition all remain open. The transition distribution is non-Maxwellian, so the collisionless equilibrium does not by itself solve a multispecies Landau equilibrium problem.

## Consequence for the shaped-wall programme

The particular sheet branches cannot serve, verbatim, as a single self-consistent classical Vlasov–Maxwell or Vlasov–Landau–Maxwell state with the specified hot trace, exact exterior vacuum and only ordinary particle populations. This is independent of the length chosen for the pulse. The [N-221 finite-transport contract](../2026-12-10-finite-thermal-transport/README.md) also permits model-specific performance estimates. An ideal background with a declared reduced transport model, or a loss estimate that counts first passage out of the core, can still answer such a conditional question. It does not supply the kinetic current sheet, pressure trace or bulk kinetic stability. A quantitative finite-width replacement would need bounds on the changed fields, loss, and stability over the pulse in the same physical configuration. A positive pressure deeper inside a plasma can taper to zero at its edge; an actual material wall or conductor can exchange momentum and furnish current. Thus the local obstruction does not rule out the shaped outer wall, smooth pressure profiles on it, or a macroscopic controlled interface limit. See the [kinetic closure audit](kinetic-audit.md) and [finite-time collisional bounds](collisional-barriers.md).
