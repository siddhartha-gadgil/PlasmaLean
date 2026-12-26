# Actual mirror cycles in the off-axis annular well

**Result.** Use the same Euclidean vacuum field on the explicit second-order wall, with the two magnetic tori straddling its off-axis well. Fix field-jet degree \(d\ge3\). There is a single cohort of whole-device Maxwellian probability at least \((1-\eta)c_d\epsilon^{1+4/(d-1)}\) which, for **every** \(k\ge1\), completes \(k\) transverse excursions to negative and back to positive parallel velocity by time \(C_d k\ell/(\eta\epsilon v_s)\). All these births stay between the two tori for all time. A deterministic count applies to **every** birth in the elementary launch set below when \(k\epsilon\rho_s/\ell\le c_d'\). This argument uses actual first-order guiding-centre trajectories in a static field with zero electric field. [Construction and actual-field estimates](combined-helical.md)

## Units, fixed launches and strength estimates

Take a species of mass \(m_s>0\), signed charge \(q_s\ne0\), and thermal energy \(\mathcal T_s>0\) in joules. Fix field unit \(B_*\) and length unit \(\ell\); the physical cell length is \(2\pi\ell\). Write \(v_s=\sqrt{\mathcal T_s/m_s}\), \(\rho_s=m_sv_s/(|q_s|B_*)\), \(\delta_g=\rho_s/\ell\). Below, \(X,v,\mu,t,S\) use units \(\ell,v_s,\mathcal T_s/B_*,\ell/v_s,B_*\), respectively. Work in centered *Cartesian* coordinates at the prescribed off-axis probe \(p\) in each cell. Define \(R=c_d\epsilon^{1/(d-1)}\), choosing \(c_d>0\) sufficiently small in the field estimates before launching particles.

Use the same elementary birth cuts in each copy of the well:
\[
       |X-p|<R/32,\qquad 1<\mu<2,\qquad
             \epsilon R/8<v<\epsilon R/4 .
\]
The reference experiment has uniform physical position on the whole actual device and an isotropic Maxwellian velocity at each position. Predeclare the broad energy and pitch windows \(1/2\le E_{\rm phys}/\mathcal T_s\le3\) and \(1/2\le B_*\mu_{\rm phys}/E_{\rm phys}\le2\). The proof uses neither a trajectory-dependent starting support nor the unknown location of the exact minimum.

Let \(b=B/|B|\). On the closed ball \(\overline U=\{|X-p|\le R\}\), the true field has, for sufficiently small \(\epsilon\),
\[
 \frac14\epsilon^2\,{\rm Id}\le \nabla^2S\le2\epsilon^2\,{\rm Id},\qquad
 |\nabla S(p)|\le\epsilon^2R/128,\qquad S(p)=1+O_d(\epsilon^3).
\]
To see this, use the computed leading Hessian \(\epsilon^2\operatorname{diag}(1/2,1/2,1)\) and the error \(O_d(\epsilon R^{d-1}+\epsilon^3)+o(\epsilon^2)\). The first term is made small by \(c_d\). The displaced minimum costs \(O_d(\epsilon^3)\) in the gradient at \(p\), and \(R/\epsilon\to\infty\) for \(d\ge3\). Converting the cell-coordinate Hessian to physical Cartesian tensors changes its norm by \(O_d(\kappa)\) times its size plus \(O_d(\kappa|\nabla S|)\), where \(\kappa=1/N=O(\epsilon^2)\); the longitudinal scale factor is uniformly close to one. Decreasing \(c_d,\epsilon\) if needed absorbs these errors with the stated slack. Uniformly on \(U\), \(S\) is bounded above and below by positive constants, the component of \(b\) along the longitudinal direction of the chart at \(p\) exceeds \(1/2\), and \(|Db|\le C_d(\epsilon+\kappa)\). All bounds concern the solved Neumann field.

Write \(h=E/\mu=S+v^2/(2\mu)\) in normalized units. Taylor's inequality gives \(S-S(p)\ge (1/8-1/128)\epsilon^2R^2\) on \(\partial U\). On the birth ball, \(S-S(p)\le (1/32^2+1/(128\cdot32))\epsilon^2R^2\), and the maximum birth kinetic contribution to \(h\) is \(\epsilon^2R^2/32\). Thus the closed cap
\[
    X_{\rm cap}=\{X\in\overline U,\ 1\le\mu\le2,\
                          h\le S(p)+\epsilon^2R^2/16\}
\]
contains the launch set \(A\) and is separated from \(\partial U\). Energy and magnetic moment conservation trap this entire cap in a compact subset of \(U\) in both time directions, with \(|v|\le C_d\epsilon R\). In vacuum \(B^*_\parallel=S\) in normalized variables. The nonvanishing denominator gives a complete smooth trajectory on the cap. The chosen energy and pitch windows contain every launch, since \(\mu\in[1,2]\) and \(h=1+O_d(\epsilon^3+\epsilon^2 R^2)\). With fixed physical scales this pitch interval for the actual launches shrinks about \(1/B_*\); the *specified* windows stay fixed.

The normalized invariant Gibbs measure on each cap is proportional to \(S\exp(-v^2/2-\mu S)\,d^3X\,dv\,d\mu\). Integrating a uniform spatial Maxwellian in gyrophase gives exactly this density. On the governing compact moment band and small velocity interval its weight is bounded above and below. The launch mass per cell is therefore at least \(c_d R^3\epsilon R\), and the cap mass is at most \(C_d R^3\epsilon R\). The ratio of cap to launch mass is uniformly bounded. The full-device fraction has the stated order since the volume per cell remains bounded and the \(N\) congruent copies all contribute. [Vacuum Liouville identity](../2026-12-09-conceptual-stellarator-design/mirror-recurrence.md) · [Littlejohn's equations](https://doi.org/10.1017/S002237780000060X)

## The deterministic clock

Define \(G=b\cdot\nabla S\). The gradient and Hessian estimates imply
\[
   |\nabla S|\le C_d\epsilon^2 R,\qquad |\nabla G|\le C_d\epsilon^2,\qquad
   c_d\epsilon^2\le b\cdot\nabla G\le C_d\epsilon^2.
\]
In particular the term from field-line curvature in the last derivative has the favorable sign: for a vacuum field, \((b\cdot\nabla)b=\nabla_\perp S/S\), hence \(b\cdot\nabla G=\nabla^2S[b,b]+|\nabla_\perp S|^2/S\). All derivatives are physical. At every position in the cap, a frozen field line reaches the ball boundary in each direction within arclength \(O(R)\), because its longitudinal component is bounded below. On that component \(S\) is strictly convex in arclength. Its boundary values exceed the cap height, so it has a unique interior minimum \(F(X)\) on the line. For each of our launches, \(h>S(X)\), and the two roots \(S=h\) bounding this first well are simple. Thus the stated cuts really belong to the trapped reference for the predeclared windows.

The surface \(G=0\) defining the minimum is transverse to the frozen flow. Its arclength hitting-time derivative is uniformly bounded, because the numerator contains \(\nabla G=O_d(\epsilon^2)\), the denominator is \(b\cdot\nabla G\gtrsim_d\epsilon^2\), and the arclength-flow derivative stays bounded for \(O(R)\) lengths. These statements hold on a neighborhood of the cap with strict boundary clearance. Thus \(b\cdot\nabla F=0\), \(|\nabla F|\le C_d\epsilon^2R\), and integration from the minimum gives
\[
        c_d G^2/\epsilon^2\le S-F\le C_d G^2/\epsilon^2 .
\]
The vacuum Littlejohn velocity and acceleration take the form \(\dot X=vb+D\), \(\dot v=-\mu G\), where \(D\) is perpendicular to \(b\) and \(|D|\le C_d\delta_g\epsilon^2R\) throughout the cap. This follows directly from \(D=\operatorname{sign}(q_s)\delta_g(\mu/S+v^2/S^2)b\times\nabla S\). Consequently \(|\dot F|\le C_d\delta_g\epsilon^4R^2\), while initially \(h-F\ge v^2/(2\mu)\ge\epsilon^2R^2/256\).

In time \(\tau=\epsilon t\), introduce \(V=v/(\epsilon R)\), \(Y=G/(\epsilon^2R)\). Their exact equations on the cap are
\[
  V'=-\mu Y,\qquad Y'=a(\tau)V+e(\tau),\qquad
  a=\frac{b\cdot\nabla G}{\epsilon^2}\in[c_d,C_d],\qquad
  |e|\le C_d\delta_g\epsilon .
\]
For \(0\le \tau\le L_d k\), the change of \(h-F\) from its birth value is at most \(C_d L_d k\delta_g\epsilon^3R^2\). For \(k\delta_g\epsilon\le c'_d\) this leaves a fixed positive fraction of the original margin and, by the upper bound on \(S-F\), implies \(V^2+Y^2\ge c_d''>0\). The polar angle of \(V+iY\) has derivative
\[
       \frac{aV^2+\mu Y^2+Ve}{V^2+Y^2}.
\]
It is bounded above and below by positive model constants. First choose \(L_d\) large enough for \(k+1\) turns, then shrink \(c'_d\) using that \(L_d\). Each zero of \(v\) is simple because \(Y\ne0\) there. For **every** admitted birth the time to its \(k\)-th negative excursion and subsequent positive crossing is between \(c_d k\ell/(\epsilon v_s)\) and \(C_d k\ell/(\epsilon v_s)\) in this regime. Starting with positive velocity, completion of \(k\) excursions requires at least \(k\pi\) of polar angle, which gives the lower bound.

## One cohort with all the clocks simultaneously

The following gives a uniform-in-\(k\) probability statement even on a single fixed device. Use the exact Gibbs measure restricted to the invariant cap. In the ball the field has a single-valued local vacuum scalar potential \(\Phi\), in units \(B_*\ell\); \(\dot\Phi=S v\) because all drift is perpendicular to \(B\). Its oscillation on the ball is \(O_d(R)\). Take a sampling step \(\Delta=c_d/\epsilon\) with \(c_d\) small enough that \(|\dot v|\Delta\le\epsilon R/16\). Each visit of a sampled trajectory to \(A\) begins an interval of length \(\Delta\) with \(v\ge\epsilon R/16\), gaining at least \(c_d'R\) of potential. These intervals are disjoint apart from endpoints. A group of visits with no intervening negative velocity can have at most a fixed \(M_d\) members, since the potential is then nondecreasing throughout and bounded. Counting the birth, the \(kM_d\)-th return to \(A\) forces at least \(k\) negative excursions and returns to positive velocity. With \(D_0=\{v=0,\ G=0\}\) excluded, all the crossings are transverse. This set has codimension two by \(b\cdot\nabla G>0\). Its saturation by any finite time interval has zero phase volume by smoothness and dimension; a countable union excludes the full saturation.

Let \(P_A\) be the induced first-return map on \(A\) for the time-\(\Delta\) flow, and let \(n_A\) be the waiting time in sampling steps. With probability normalized on \(A\), \(P_A\) preserves the measure, and Kac's first-return tower gives \(\mathbb E_A n_A\le {\rm mass}(X_{\rm cap})/{\rm mass}(A)\le C_d\), also for nonergodic flows. The waiting time to the \(j\)-th return is the sum of \(n_A\) over \(j\) iterates of \(P_A\). The maximal ergodic inequality for the nonnegative integrable \(n_A\) gives
\[
  \mathbb P_A\left(\sup_{j\ge1}\frac1j\sum_{i=0}^{j-1}
            n_A(P_A^i x)>\frac{\mathbb E_A n_A}{\eta}\right)\le\eta .
\]
Indeed apply the maximal ergodic theorem to \(n_A-\mathbb E_A n_A/\eta\); on the exceptional set its integral is nonnegative. Outside this single exception the \(j\)-th return occurs by \(C_d j\Delta/\eta\), **simultaneously for every \(j\)**. Taking \(j=kM_d\) proves the stated linear clock for all \(k\) on a single cohort of conditional probability at least \(1-\eta\). No mixing or independence of bounces is used. Applying the same argument to the inverse sampled flow with \(\eta/2\) in each direction gives two-sided clocks after changing the constant. [Kac's recurrence theorem](https://doi.org/10.1090/S0002-9904-1947-08927-8) · [Garsia's proof of Hopf's maximal ergodic theorem](https://iumj.org/article/1584/)

## Dimensional interpretation

The normalized parallel curvature at the actual minimum is \(\epsilon^2(1+o(1))\): the minimum's displacement is \(O_d(\epsilon)\), and the twice differentiated jet remainder there is \(O_d(\epsilon^d+\epsilon^3)\). The local frozen-line small-oscillation period is therefore \(2\pi\ell/[\epsilon\sqrt{\mu_{\rm phys}B_*/m_s}](1+o(1))\). The deterministic result bounds the elapsed time for actual guiding-centre bounces on that scale.

Within the entire cap the meridian component of \(b\) in physical bending coordinates is \(O_d(\epsilon R)\): the prescribed translated quadrupole vanishes as a vector at \(p\), its transverse derivative is \(O_d(\epsilon)\), and the bent Neumann error at \(p\) is \(O_d(\epsilon^3)\). The velocity window and cap bound the parallel contribution to meridian speed by \(C_d v_s\epsilon^2R^2\), and the transverse drift by \(C_d v_s\delta_g\epsilon^2R\). Thus throughout the deterministic \(k\)-bounce horizon the change in distance to the geometric central circle is at most \(C_d k(\ell\epsilon R^2+\rho_s\epsilon R)\). At the all-\(k\) cohort horizon this bound has an additional factor \(1/\eta\); the independent all-time spatial diameter is \(2\ell R\). The thermal gyroradius and the width of a bounce orbit are separate scales. For example in a family with \(\rho_s/\ell=R^2\) the well radius is \(1/R\) thermal gyroradii, while the finite-clock radial change is \(O_d(k\epsilon)\) thermal gyroradii. This choice scales cell length or field with amplitude.

As a unit conversion, for deuterons at \(\mathcal T_s=10\,{\rm keV}\), \(B_*=5\,{\rm T}\) and \(\ell=1\,{\rm m}\), \(v_s\) is about \(6.92\times10^5\,{\rm m/s}\), \(\rho_s\) about \(2.89\,{\rm mm}\), and \(\ell/v_s\) about \(1.44\,\mu{\rm s}\). The leading frozen period at normalized moment one is about \(9.08\,\mu{\rm s}/\epsilon\). The sufficient small-\(\epsilon\) thresholds, \(c_d\), and the clock constant have not been evaluated for an operating design. [CODATA recommended constants](https://physics.nist.gov/cuu/pdf/RevModPhys.97.025002.pdf)
