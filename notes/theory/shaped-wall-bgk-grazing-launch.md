# BGK gain calibration excludes the repaired angular launch

| Field | Value |
|---|---|
| ID | N-377 |
| Kind | Collisional kinetic boundary compatibility and perturbation bound |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-220 shaped material and guide, N-275 laboratory BGK model, N-369 compact repaired launch, N-373 resonant grazing identity, N-375 launch holonomy |
| Requires | A sufficiently weak N-220 member, its analytic harmonic guide on the launch wall, a smooth specular gas-side history through grazing, the electric and magnetic launch jets below, and a conservative laboratory BGK electron channel with a positive smooth common scalar rate. Variable-rate calibration uses a compact high-energy tail and an occupied spatially homogeneous radial plateau. |
| Produces | Even with BGK scattering, the repaired two-lobe preparation admits no smooth pulse of any positive duration. The whole angular law can change after launch. A nonzero physical residual also bounds how much a general calibrated perturbation must change the measured launch derivatives. |
| Status | Manuscript kinetic and geometric reduction. Lean checks the sourced jet algebra, loss cancellation, actual three-direction circle calibration, the two-energy and radial-rate tests, angular analytic continuation, the physical residual and the perturbation estimate. |
| Last updated | 11 December 2026 |

The electron collisions in N-275 cannot repair the N-369 launch. At high energies its material electron population is exactly zero, while its matched thermal gain is strictly positive. At selected grazing directions this mismatch determines which normal gain gradients are possible. A populated cold shell also determines the normal derivative of a spatially varying collision rate. The same measured source then drops out of the obstruction on the energetic lobes. This is a launch-time test of the collision law itself. It requires no finite-depth measurement of temperature or drift and has no small-rate assumption. [Electron collision model](shaped-wall-causal-burn.md) · [Repaired two-lobe preparation](shaped-wall-rotation-orbits.md)

## The field and collision assumptions at the prepared instant

At the stationary material all charged species are specular over the history, including its one-sided launch endpoint. The actual electron equation has source
\[
    \nu(t,x)[G-f],\qquad G=n_e Z_e^{-1}\exp[-\beta K(P)+\xi\cdot p],\qquad P=|p|.
\]
Here \(\beta,\xi\) match total charged energy and three-momentum at the actual species counts. The D–T channel has no electron reaction term. Assume a regular positive-temperature closure, \(n_e>0\), and a smooth positive rate independent of momentum. The specified N-275 rate is \(1\,{\rm s}^{-1}\). The proof also allows arbitrary times and sizes of a positive common scalar rate \(\nu(t,x)\); its trace derivatives are used below.

Specularity makes the total charged gas momentum tangent at the material. Reflection of the matched \(\xi\) gives another parameter pair matching the very same counts, energy and momentum. The strict covariance/uniqueness of this matched exponential family gives \(\xi\cdot n=0\). Thus \(G\), \(f\) and their difference are all even in signed normal pitch on the material throughout the history. At a fully reversal-even launch the total gas momentum vanishes, so the same argument under full reversal gives \(\xi=0\) at that instant. No future full-reversal symmetry is imposed. [Covariance and matching convention](shaped-wall-causal-burn.md)

At launch assume \(E=0\) in a gas-side collar, \(\partial_tE=0\) on the wall and \(B|_W=H|_W\), the actual nonzero analytic harmonic guide trace. The fixed PEC wall has \(B_n=0\). Faraday gives \(\partial_tB=0\) at launch since \(E\) vanishes in the initial collar. For the self-consistent nominal Maxwell launch, \(B=H\) initially in that collar and the charged wall populations are reversal-even. Hence \(\nabla\times B=0,\ j=0\) there at the wall, and Ampère–Maxwell gives exactly the required \(\partial_tE=0\). The evolving field can become nonzero or time-dependent after the initial instant. These electromagnetic hypotheses are also satisfied by the prescribed static guide with \(E=0\) throughout. In particular simply setting \(E(t_0,x)=0\) at a single material point would not justify removing its derivatives.

## Second boundary compatibility with a measured gain

Use N-373's signed-distance coordinates at fixed \(P>0\), \(\omega=\sqrt{1-u^2}\,v+un,\ |v|=1\), with \(Jv=n\times v\). On \(UW\), \(X,Y,Z\) denote the horizontal derivatives along \(v,Jv\) and positive azimuth derivative. Write \(V=V_e(P)\), \(g=q_e/P\), \(k=\mathrm{II}(v,v)\), \(l=\mathrm{II}(v,Jv)\), \(b=B\cdot Jv\), \(m=B\cdot v\), \(a=k+g b\), \(c=g m-l\), and \(D=V^{-1}\partial_t+X\). The outward normal derivative below holds the framed momentum fixed with its frame parallel along the normal. Write wall jets and source jets as
\[
 f|_W=h_0+u^2h_2+O(u^4),\quad f_n|_W=g_0+u g_1+O(u^2),\quad
 S(u)=\nu(G-f)/V=S_0+uS_1+u^2S_2+O(u^3).
\]
In the force-free-at-launch arclength calculation the first three wall equations are \(Dh_0=S_0,\ g_0=S_1-2ah_2-cZh_0,\ g_1=S_2-Dh_2+Xh_0/2\). The differentiated transport equation at \(u=0\) is
\[
 Dg_0+a g_1-kXh_0-lYh_0-g(\partial_n B_n)Zh_0=\partial_n S_0.
\]
The symbol \(\partial_n S_0\) means evaluating the actual gas-side normal derivative at grazing, not differentiating boundary values alone. Now \(D(Zh_0)=ZS_0-Yh_0\). Using stationarity of the field jet, Codazzi and \(\operatorname{div}B=0\) as in N-373 gives
\[
 3aDh_2+2(Xa)h_2=(a/2-k)Xh_0-(Za)Yh_0+(Ya)Zh_0
                       +DS_1+aS_2-cZS_0-\partial_nS_0 .                   \tag{1}
\]
For dynamical electric fields the arclength operator has the additional term \(q_e E\cdot\nabla_p/V\), including radial differentiation. Its launch value, its first normal derivative there and its first time derivative on the wall all vanish under the electromagnetic hypotheses above. The differentiation giving (1) uses no higher electric derivative; equivalently, apply the displayed wall equations with this term moved to their source and check that its indicated jets vanish. No conservation of radius at future times is needed. [Curved shell operator and unknown normal derivatives](shaped-wall-resonant-grazing-launch.md)

At a resonance \(a=0\) write the physical residual
\[
 {\cal R}=2(Xa)h_2+kXh_0+(Za)Yh_0-(Ya)Zh_0 ,                               \tag{2}
\]
where differentiation of \(a\) always holds the physical \(P\) and \(g\) fixed. Since \(S_1=0\) identically on the specular spacetime wall, \(DS_1=0\). Here \(g_0=-cZh_0\). Inserting the actual loss and gain into (1) therefore gives the exact cancellation
\[
                  V{\cal R}=\nu_n h_0-(\partial_n+cZ)(\nu G) .              \tag{3}
\]
Indeed the term \(c\nu Zh_0\) from \(-cZS_0\) cancels \(\nu g_0\) from \(-\partial_n S_0\). There is no derivative of the rate in time or along the wall in (3). For constant \(\nu\) the same result follows by replacing \(f\) by \(e^{\nu(t-t_0)}f\) and keeping the pure source \(\nu e^{\nu(t-t_0)}G/V\). At reversal-even launch, \(ZG=0\), reducing (3) to the simple gain normal derivative.

## Empty electrons at high energies calibrate the normal gain

Choose the hyperbolic open portion of the original sufficiently weak wall with \(k(\widehat b,\widehat b)<0\), \(\widehat b=B/|B|\), and a positive transverse principal curvature. Its existence follows from the first-order wall curvature and opposite signs of the actual nonzero Fourier coefficient \(-h_{\sigma\sigma}\). At every point of this patch, \(k(v,v)\), here denoted by \(k\), has four simple angular zeros in a full turn. For all sufficiently large finite \(P\), \(k+(q_e/P)b=0\) consequently still has four distinct directions. Indeed its signs at successive quarter-turns in the principal frame still alternate once $|q_e||B|/P<\min(k_+,-k_-)$, so the intermediate value theorem gives a separate root in each quadrant. This uses the high-energy directions of the actual device, regardless of how small its negative curvature is. [Curvature and real momentum resonances](shaped-wall-resonant-grazing-launch.md)

The compact cold ball and energetic bump of the actual launch have an exactly empty wall tail on a neighborhood of all momenta above some finite radius. There \(h_0,h_2,Xh_0,Yh_0,Zh_0=0\) at the prepared instant. No statement about the time derivative or neighboring gas distribution is needed. Thus (3) forces \((\partial_n+cZ)(\nu G)=0\) in the high resonant directions. For \(\xi=0\) at the wall, take \(\alpha=\log(\nu n_e/Z_e)\), using any fixed reference units for the logarithm. Strict positivity of \(\nu G\) gives
\[
         \alpha_n-K(P)\beta_n+P\,(\partial_n\xi)_T\cdot v=0 .
\]
At each of these large finite radii this affine function vanishes at three distinct directions of a Euclidean unit circle. These three points are not collinear, so both its tangent linear part and its constant part vanish. Now choose two radii with distinct \(K(P)\). It follows that \((\partial_n\xi)_T=0,\ \beta_n=0,\ \alpha_n=0\) pointwise on the hyperbolic patch. In particular \((\partial_n+cZ)(\nu G)=0\) there at **every** grazing momentum, including the prepared beam radii. The normal component of \(\partial_n\xi\) is not sampled or needed. For constant rate, a nonempty but spatially homogeneous isotropic high tail also calibrates the gain because \(\nu_n=0\) independently and all terms of (2) for such a tail vanish.

At a reversal-even launch exact emptiness can also be replaced by measured decay of the prepared tail. Fix a point on the hyperbolic patch and let $P\to\infty$ along each of its four resonance branches. Suppose $V\mathcal R/G\to0$ there and, when $\nu_n$ is unknown, $h_0/G\to0$ as well. These are measurements of the actual launch. For example it suffices that $h_2,Xh_0,Yh_0,Zh_0$ each be $o(G)$ on these branches, since their geometric coefficients stay bounded. Divide (3) by $\nu G$ and then by $P$. The four directions tend to the four distinct simple angular zeros of $k$, and $K(P)/P\to c_{\rm light}>0$. Therefore $-c_{\rm light}\beta_n+(\partial_n\xi)_T\cdot v=0$ at those four limiting directions. The same true-circle test forces both coefficients to vanish. The original, undivided limit then gives $\alpha_n=0$. This alternative is conditional on decay relative to the *actual* positive gain; ordinary decay without that comparison is insufficient.

For a varying rate, the actual cold ball supplies another test. Choose a radius below the energetic bump where the ball is positive and homogeneous in position and angles at the launch wall. Then \(h_0=C(P)>0\) and its derivatives in (2), including \(h_2\), vanish. At any such fixed \(P\) and every wall point of the chosen patch there is a physical direction with \(a=0,\ b\ne0\). Indeed \(a<0\) at \(\pm\widehat b\) while the sign of the positive principal direction may be chosen to make \(g b\ge0\). At this resonance (3) and the gain calibration give \(\nu_n C(P)=0\). Thus \(\nu_n=0\) on the patch is **necessary for smooth continuation**, even if no such normal-rate condition was prescribed. If it holds the physical residual (2) must vanish at all beam resonances there. If it fails, the cold shell already contradicts smooth continuation. [Cold ball and disjoint energetic shell](shaped-wall-grazing-pressure-collar.md)

### Tangential collective drift at launch

A separate calibration works if other species give a tangential matched tilt \(\xi\ne0\), subject to the same independently checked Maxwell jets. At fixed wall point and \(b k\ne0\), take \(P=-q_e b/k>0\). The logarithmic derivative of \(\nu G\) relevant to (3) is
\[
 \alpha_n-K(P)\beta_n+
  P\big[(\partial_n\xi)\cdot v+(g m-l)\xi\cdot Jv\big].                    \tag{4}
\]
This is a real analytic function of the tangent-circle angle on each connected physical arc where \(P>0\). The material and gas parameters in it are fixed numbers at this wall point. No spatial or time analyticity of those parameters is required. Each such arc reaches an endpoint where \(k=0,\ b\ne0\). In fact \(b\) has two antipodal zeros, at both of which \(k<0\), while each open semicircle between them contains two of the four simple zeros of \(k\). Thus successive zeros bounding a physical arc cannot both be zeros of \(b\). At its \(k=0\) end, \(P\to+\infty\). The high empty tail kills (4) on an open angular interval at this end. One-dimensional real analytic continuation kills (4) everywhere on the arc. This argument need not separate the individual gain-gradient components. It still gives exactly the zero of \((\partial_n+cZ)(\nu G)\) required at every physical resonance, so the radial cold-shell and variable-rate deductions also apply with a tangential collective drift.

## Return to the prepared shell and the finite pulse

On its occupied open band the repaired wall law is \(h_0=C(P)+A(P)H_0(y,v),\ h_2=A(P)H_2(y,v)\), with \(C(P)\) spatially homogeneous and \(A(P)>0\). The gain calibration and rate condition make \({\cal R}=0\) at every resonant phase based in the hyperbolic patch. For any such band the physical set \(b\ne0,\ -k/b\in q_e/\mathrm{band}\) contains a nonempty open subset of \(UW\) above the patch, by the same sign argument. Substitution of \(g=-k/b\) and division by \(A(P)\) give N-373's analytic identity (5) there. Its continuation uses only the prescribed launch angular data and the analytic guide. That identity cannot hold for the repaired two-lobe law: its zero would propagate along a complete material curve of fixed laboratory tangent, in conflict with compactness. This decides every finite \(L\ge1\), every orientation, and every uniform physical dilation of a sufficiently weak accepted device. None of the collision coefficients or unknown later angular laws undergo this spatial analytic continuation. [Complete two-lobe contradiction and guide direction coverage](shaped-wall-resonant-grazing-launch.md)

The same second-order conclusion applies to N-375. If \(H_0\) is constant, choose an open part of the physical resonances with \(Xa\ne0\) by N-375's nonzero analytic determinant. There (2) gives \(H_2=0\), hence analyticity of this launch coefficient forces it to vanish everywhere. If instead the fixed analytic template depends on position only through the material normal and has nonconstant grazing value, N-375's cylinder and meridian holonomy limit gives a contradiction for sufficiently weak shaping relative to that template. Positive fixed mixtures of repaired lobes fall under these two cases because their second coefficient has strictly positive tangent-azimuth average wherever some weight is active. Compact high-tail and cold-shell calibration conditions still apply as above. No collisional induction forcing higher-order pitch derivatives has been obtained: subsequent grazing evolution contains the nonzero gain and higher differentiated source terms. [Exact scope of the second-jet and meridian arguments](shaped-wall-grazing-launch-holonomy.md)

## A measured launch tolerance at one actual resonance

For the fixed repaired preparation, every open sub-band of the positive energetic shell contains a physical resonance on the chosen patch with \({\cal R}_*\ne0\). Otherwise the open-set and analytic continuation argument just given would produce the impossible N-373 identity. This locates a witness by existence, with neither its momentum and position nor a numerical margin evaluated. Perturbed traces need not be analytic or separable across energy. They need only retain an independent gain calibration, the requisite Maxwell launch jets and the specular smoothness. Keeping the high tail empty and the low radial calibration shell intact is sufficient for a varying rate.

At this fixed phase let \(L_0>0\) be a reference physical length and measure discrepancies between the actual preparation and any compatible perturbation by
\[
 \delta=\max\{|\Delta h_2|,\ L_0|\Delta Xh_0|,\ L_0|\Delta Yh_0|,\ |\Delta Zh_0|\}.
\]
The wall geometry and field at the tested phase are fixed. Formula (2) and the vanishing of its calibrated perturbed value imply
\[
       \delta\ \ge\
       \frac{|{\cal R}_*|}{2|Xa|+(|k|+|Za|)/L_0+|Ya|}>0 .
\]
The denominator is positive since \({\cal R}_*\ne0\), and each term has units of inverse length squared. This yields an excluded neighborhood controlling the two spatial derivatives, one azimuth derivative and second signed-pitch derivative at the physical witness. It gives no quantitative radius common to all shapes, degrees, or momenta.

**Verification manifest.** The module BGKGrazingLaunch proves the sourced compatibility (1), the normal loss cancellation (3), differentiation of the matched exponential, the affine calibration by three true unit directions, the two-energy test, calibration of a variable collision rate, the one-dimensional analytic extension, and the physical residual tolerance. Reflection of the matched boost, identification of the hyperbolic arcs, and the kinetic derivation from the moving-frame transport operator are manuscript arguments. The conclusion concerns the compact prepared angular law in the specified laboratory BGK model. A different collision operator, nonsmooth grazing trace, changed initial electromagnetic jets or unrestricted high- and low-energy tails can affect the calibration. [Lean module](../../PlasmaLean/Design/BGKGrazingLaunch.lean)
