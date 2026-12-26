# Both target tori on the eccentric 5 T, 320 kPa branch

For the finite-thickness reference \(R=1,\ b=0.999,\ K^2=10(b-a)\) at \(p_c=320435.3268\) Pa, **every reference center \(|d|\le2\,10^{-7}\)** has a second-order averaged core flow with nondegenerate circles of rotations \(\sqrt2/8\) and \(\sqrt2/2\), measured in turns per physical toroidal circuit. The bound includes all orientations, the finite permeability interval in the pressure specification, all angular harmonics, and the mean second-order harmonic core potential. It applies to the smaller positive-center interval supplied by the independent force calculation. At an actual simple equilibrium root for which the free-boundary construction and smooth averaging expansion hold, the same target circles persist on the bent device for sufficiently small wall amplitude. This result concerns magnetic field lines. It does not establish the marked particle pocket, thermal performance, or a numerical threshold for wall amplitude. [Finite-thickness centered pressure and transfer](finite-neutral-winding.md) · [Free-boundary center selection and tangency](neutral-winding.md) · [Reproduce the eccentric inequalities](computations/eccentric_winding_bounds.py)

## The second-order mean from a boundary condition

Use coordinates about the straight core center, \(I=r^2/2,\theta,z\). In one longitudinal sector write \(f=\Re(F(x,y)e^{-inz})\), \(n>0\). Exactly one incident angular harmonic occurs for each \(n\), but eccentricity mixes its transmitted angular orders. The transverse first-order velocity is \(\nabla_\perp f\). Averaging the next-order velocity and the first-order trajectory displacement gives the vector
\[
 X=\nabla_\perp\overline{f_2}+Y,\qquad
 Y=\sum_{n>0}\frac{1}{2n}\Im\left(n^2\overline F\nabla F+
                    \sum_{i=x,y}\overline{\partial_iF}\nabla\partial_iF\right).
 \tag{1}
\]
For example the two terms arise from \(-\langle f_z\nabla f\rangle_z\) and \(\langle D(\nabla f)\int_0^z\nabla f\,ds\rangle_z\). The real and imaginary parts of \(F\) solve \(\Delta_\perp F=n^2F\). Consequently \(\operatorname{div}Y=0\), and \(\overline{f_2}\) is harmonic. A bend of order \(\epsilon^2\) makes no transverse contribution from the pure axial one-form \(dz\); its effect on the first-order transverse term is of order three. A first correction to the static center affects only nonzero longitudinal frequencies of \(f_2\). [Averaging convention](../2026-12-09-shaped-wall/05_final_manuscript.md)

The one-cell return is the identity through order one and preserves the displaced free-edge section. Substituting its expansion and the graph \(r=a+O(\epsilon)\) gives \(X_r(a)=0\) pointwise. Thus the **entire mean correction** in (1) is recovered from the disk Neumann problem \(\partial_r\overline{f_2}(a)=-Y_r(a)\). Its compatibility follows by divergence. At the centered state \(Y_r(a)=0\). In coordinates aligned with \(d\), write \(F=\sum_m z_m(r)e^{im\theta}\) with real radial amplitudes after removing a common phase. The symmetry about the line of centers makes the coefficients real for a real incident radial amplitude; the boundary equation and the mode recursion below show the same fact. Rotating the geometry changes a given incident harmonic by a common unit phase, which leaves (1) invariant. For distinct orders \(m<l\), their contribution to \(Y_r(r)\) is
\[
 \frac{(l-m)\big(m z_m z_l'+l z_l z_m'\big)}{2nr^2}
            \sin((l-m)\theta). \tag{2}
\]
Indeed before using the radial ODE the numerator divided by \(2n\) is built from \((n^2+ml/r^2)(z_m z_l'-z_l z_m')+z_m'z_l''-z_l'z_m''\). Substituting \(z_k''=(n^2+k^2/r^2)z_k-z_k'/r\) gives (2). Each self-pair contributes zero radial velocity. Formula (2) retains a cancellation which a direct entrywise bound on the near-edge Hessians would lose.

For instance, choose a streamfunction with angular speed \(\partial_I\psi\). Each mixed pair supplies a term
\[
 \frac{\cos((l-m)\theta)}{2n}
 \left[\frac{m z_m(r)z_l'(r)+l z_l(r)z_m'(r)}r
 -\left(\frac ra\right)^{l-m}
   \frac{m z_m(a)z_l'(a)+l z_l(a)z_m'(a)}a\right].
\]
The second term is the harmonic mean correction. In the actual certificate only its boundary normal data are needed.

## Solving and bounding the eccentric first-order field

The interior circles remain concentric about \(d\). For each longitudinal \(n\), a concentric forced harmonic of signed order \(m\) and unit wall radial derivative at \(r=1\) gives a wall value \(U_{mn}\) and a regular core edge value \(C_{mn}\). Both are real. The script eliminates the inner displacement in the two-interface quadratic form to get a Robin condition \(u(b)=N_e u'(b)\). With \(J_{11},-g,J_{22}^{\rm mid}\) the core-plus-middle quadratic entries before the outer annulus is added,
\[
 N_e=(J_{22}^{\rm mid}-g^2/J_{11})/(bn^2).
\]
They are the entries in the centered finite-thickness calculation. For \(m=0\) the core does not respond and \(N_e=K^2/(b^3n^2)\). For the other orders the core edge amplitude is \(n[U_m(a)/U'_m(a)](g/J_{11})v_b\). In the outer transfer matrix on \((u,ru')\) the columns propagate this Robin trace to \(r=1\), giving both required values per unit load. An ordered product of eight positive-matrix interval bounds on each annulus encloses these coefficients. This relatively coarse method suffices for bounding the error; the leading centered frequencies use the tighter verified transfer. [Two-interface entries, checks and pressure box](finite-neutral-winding.md)

To bound a shifted solution, use circle coordinates \(y=x-d e_x\) but prescribe the physical outer derivative at \(x=e_\theta\) with normal \(e_\theta\). Approximate the potential by \(\sum_{h=0}^4 d^h F_h(y)\). Each \(F_h\) satisfies the exact concentric **internal** conditions, including both movable sheets. For the unit incident order \(j\) set the outer load of \(F_0\) to \(e^{ij\theta}\), and prescribe at \(r=1\)
\[
 \partial_r F_h=-\sum_{k=1}^h\frac{(-1)^k}{k!}\partial_r\partial_x^k F_{h-k}.
 \tag{3}
\]
These loads cancel terms through degree four in the true derivative \(e_\theta\cdot\nabla\sum_h d^h F_h(e_\theta-d e_x)\). Only \(|m-j|\le h\) occur. For one radial pair \((u,u')e^{im\theta}\) the contribution of \(\partial_x\) to order \(m+s,\ s=\pm1\), at radius \(r\) is
\[
 \tfrac12\left(u'-smu/r,\,
 (n^2+m(m+s)/r^2)u-(1+sm)u'/r\right).
\]
In particular all calculations in (3) are finite signed interval operations.

The actual wall mismatch has supremum at most
\[
 e_n=|g_{jn}|\,d_{\max}^5\sum_{h=0}^4
 \frac{2\,60^{\,6-h}}{(5-h)!}\sum_m |G_{hm}|\max(|U_{mn}|,1/30),
 \tag{4}
\]
where \(g_{jn}\) is the actual original wall derivative and \(G_{hm}\) is the load from (3) for the **unit** forcing. For Taylor's integral remainder only radial states with \(|r-1|\le d_{\max}\) occur. The radial ODE in \((u,u'/30)\) on this short interval has maximum row sum less than 35 at the starting orders \(|m|\le6\), so its propagator norm is below two. For \(D_\pm=\partial_x\pm i\partial_y\), the differentiated state at angular order \(m\pm1\) has maximum row sum below 60 in this norm: the first row is bounded by \(30+|m|/r\) and the second by \((n^2+|m|(|m|+1)/r^2)/30+(1+|m|)/r\). The total order of the Taylor derivatives keeps \(|m|\le8,\ n\le26\). Real unit directional derivatives are combinations of the two \(D_\pm\) with absolute coefficient sum one. These observations prove (4) without treating a formal displacement series as convergent.

## Bounding the omitted field and all its angular orders

Let \(E\) be the minimized quadratic form for the exact correction with outer normal load bounded by \(e_n\), using \(d\theta/(2\pi)\) throughout. The real equilibrium equations extend by polarization to this complex sector. The core-plus-middle form in every angular order is nonnegative and bounds half the core Neumann energy. This follows from the comparison in the straight two-sheet proof with loss factor \(K^2b^2/a^4<1/2\), including \(m=0\) via its constant trial. The only eccentric region is the exterior. Boundary work gives \(E=\Re\int_{\rm wall}\overline u\,g\,d\theta/(2\pi)\). The full collar \(1-1/2000<|x|<1\) about the original wall center is inside the exterior. The one-dimensional trace inequality along its radii gives
\[
 \|u_{\rm wall}\|_2^2\le
 (4000/n^2+0.001)(1-1/2000)^{-1}E_{\rm exterior}<64^2E.
\]
Consequently \(\sqrt E\le64e_n\). [Straight core-plus-middle lower bound](neutralized-sheets.md)

Write \(A_m\) for the core edge amplitude of this remaining error. For all \(m\ne0\) one has
\[
 |A_m|\le 400(25/26)^{|m|}\sqrt E . \tag{5}
\]
To check it, put \(p=|m|\). For \(p\le51\), the regular radial logarithmic derivative is at least \(p/a\), so \(|A_m|\le\sqrt{2E/p}\). For \(p\ge52\), let \(\tau=\log(b/a)>\log(26/25)\), \(v=\sqrt{p^2+n^2 b^2}\). Comparing the middle Dirichlet energy in log radius with the constant potential \(v^2\) gives a lower bound on its Neumann energy by the constant-coefficient inverse. Its least endpoint eigenvalue yields a coefficient \(K^2 p^2\tanh(v\tau/2)/v\) on \(|v_a/a|^2+|v_b/b|^2\). After adding the local terms the coefficient is at least \(0.6pK^2\), since \(p/v\ge1/\sqrt{1.25}\) and \(p\tau>2\). Thus \(|v_b|\le b\sqrt E/(|K|\sqrt{0.6p})\). In the middle transfer matrix \(C\ge p\sinh(p\tau)\) by positive ODE comparison in log radius, and \(D/C\ge1/v\) by the same Neumann comparison at a single endpoint. Consequently \(J_{11}\ge(K^2/a^2)(p^2/v-1)>(K^2/a^2)0.87p\), while \(g=p^2K^2/(ab C)\). Hence \(|v_a/v_b|\le 2.4e^{-p\tau}\) in the sense of the corresponding homogeneous linear relation, and \(|A_m|\le na|v_a|/p\). These bounds imply (5) with room. \(A_0=0\) exactly.

For each Cartesian derivative of order \(k\le3\), its absolute value per regular mode, on the closed core, is bounded by \((34+3p)^k |A_m|\). Indeed \(D_\pm\) multiply the regular Bessel harmonic by \(n\) and shift its order by one. The recurrences and \(I_{p+1}(u)/I_p(u)\le1\) bound any successive ratio by \(n+2(p+3)/a\). The latter Bessel inequality follows from the Riccati equation for that ratio, which starts below one and has strictly negative derivative at a first contact with one. The checker sums the geometric moments in (5) through degree three exactly. For the retained finite terms it instead uses the binomial sum of \(I_{|m+2t-k|}(nr)/I_{|m|}(na)\) with the positive regular-series bounds. Thus the normal boundary correction also has a bound on every omitted mode and every retained–omitted product. [Modified Bessel derivative recurrences](https://dlmf.nist.gov/10.29)

## Quantitative winding for the full averaged flow

Scale (1) by \(L=2^{-37}\) so the physical limiting return is the time-\(2\pi\) map. The checked componentwise bounds for \(L(Y_d-Y_0)\) and its Cartesian derivative throughout \(r\le53/64\) are \(0.0000217289\) and \(0.0008143700\). The boundary bound for \(|LY_r(a)|\) is \(0.0000101874\). In the interior, a product of derivatives of orders \(k,l\) incurs absolute error at most \(u_kv_l+u_lv_k+v_kv_l\), where \(u\) bounds the centered mode and \(v\) bounds the retained corrections plus (5). Use this in (1) and its first derivative. At the boundary, use the sharper identity (2) on all retained pairs and the product bound on the remaining error. All three numbers are enclosures at **the larger** \(d_{\max}=2\,10^{-7}\).

For a harmonic disk potential with radial derivative bounded by \(B\) on \(r=a\), its regular Fourier expansion bounds its gradient by \(2B/(1-s)\) and the operator norm of its Hessian by \(2B/[a(1-s)^2]\) on \(r/a\le s<1\). Apply this to the full mean correction using \(s=(53/64)/a_{\min}\). Define \(H\) by \(LX=(-\partial_yH,\partial_xH)\) and \(H_0\) similarly at \(d=0\). Then on \(7/10\le r\le53/64\),
\[
 |H_I-(H_0)_I|<0.00027383,\qquad
 |H_{II}-(H_0)_{II}|<0.00617465,\qquad H_{II}>1.061 .
\]
Here \(H_I=X_{\theta}^{\rm scaled}/r\) for the physical angular component and the \(H_{II}\) error is bounded by the Jacobian error divided by \(r^2\) plus the velocity error divided by \(r^3\). Convexity of the centered rotation in \(I\) and a backward secant from \(r=17/25\) give the last bound. Throughout this region \(H_I>0\).

Each of the following separated bands contains an entire graph level \(H=E\). The second column bounds angular speed \(H_I\) throughout the band. The third is a lower bound for \(\min_\theta H(r_{\rm right},\theta)-\max_\theta H(r_{\rm left},\theta)\).

| Radius band about actual center | Angular speed | Energy separation |
| --- | --- | --- |
| \([0.70,0.74]\) | \([0.031786,0.113774]\) | \(>0.0004937\) |
| \([49/64,0.79]\) | \([0.260806,0.586394]\) | \(>0.0044834\) |
| \([0.80,0.82]\) | \([0.820137,1.620143]\) | \(>0.0128042\) |

For the energy separation, integrate \(H_I\) between the endpoints at fixed angle and allow an oscillation at the left endpoint of at most \(\pi r_{\rm left}\|LX-LX_0\|_\infty\). Any two angles have shortest separation at most \(\pi\). All intermediate levels between the three test graphs are also regular graphs because \(H_I>0\). The period of a level is
\[
 T(E)=\int_0^{2\pi}\frac{d\theta}{H_I(I(E,\theta),\theta)},\qquad
 T'(E)=-\int_0^{2\pi}\frac{H_{II}}{H_I^3}\,d\theta<0 .
\]
The rotation \(2\pi/T(E)\) therefore increases strictly and lies between the extreme angular speeds of that graph. The first two test levels straddle \(\sqrt2/8\), and the last two straddle \(\sqrt2/2\). The enclosed-area action has strictly positive derivative \(T(E)/(2\pi)\) with respect to energy, so the two target levels have nonzero action twist. This step treats the eccentric average as its own autonomous Hamiltonian rather than requiring a numerical smallness threshold for perturbations of the centered twist.

Finally fix the finite-thickness equilibrium root and take \(\epsilon\) small. On compact collars of these two regular levels the full \(N=\lceil L\epsilon^{-2}\rceil\) turn map converges in each requisite fixed derivative norm to the time-\(2\pi\) map just analyzed. Its magnetic-flux area form tends to ordinary area, and extension across the filled core gives the intersection property. Local action-angle coordinates and the fixed-frequency invariant-circle theorem then preserve the two specified Diophantine rotations for sufficiently small \(\epsilon\). The physical lifts follow from convergence through all intermediate cell iterates; changing the transverse origin within the disk does not change the winding of the target graphs surrounding both origins. The estimates supply the twist and the two limiting levels numerically. The existence and regular expansion of the finite-pressure equilibrium are separate hypotheses here, and the shape/KAM argument has not been formalized in Lean. [Return-map averaging and physical lift](../2026-12-09-shaped-wall/05_final_manuscript.md) · [González-Enríquez and de la Llave, invariant tori for differentiable symplectic maps](https://empslocal.ex.ac.uk/people/staff/mag208/publications/GdlL07.pdf)

The default reproduction command is

~~~sh
python3 -B notes/reasoning/2026-12-10-shaped-wall-equilibrium/computations/eccentric_winding_bounds.py
~~~
