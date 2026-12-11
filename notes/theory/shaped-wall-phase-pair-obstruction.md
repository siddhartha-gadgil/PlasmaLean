# Comparing two wall phases rules out bounded retuning of grazing profiles

| Field | Value |
| --- | --- |
| ID | N-378 |
| Kind | Uniform geometric obstruction for kinetic launch data |
| Addresses | G-1, G-2, G-8, Q-22, Q-39 |
| Depends on | N-220 for the physical finite packet, N-373 for the resonant launch equation, N-375 for its analytic continuation and meridian holonomy, N-377 for the calibrated Maxwell–BGK version |
| Requires | A common angular template on an occupied open momentum band of one charged species, depending on position through the laboratory normal. Actual member jets must satisfy the global cleared compatibility equation. Its two kinetic derivations have separate source and regularity hypotheses. |
| Produces | One weak-shaping threshold for compact families of grazing jets with a positive second-jet reserve, including normalized families of retuned repaired lobes. The global cleared residual has an order-\(\epsilon\) lower bound. |
| Difficulty | A first-order physical coefficient must vary at the fast cell scale after subtracting the slowly changing part of the unknown template. |
| Status | Complete mathematical proof below. Finite packet coefficient checked by outward integer bounds. Lean verifies the phase algebra, differential comparison, limit, and integrated uniform lobe reserve. |
| Lean evidence | [PhasePairObstruction.lean](../../PlasmaLean/Design/PhasePairObstruction.lean) |
| Last updated | 11 December 2026 |

An optimizer may change tilt angles, weights, or the distribution of tangent-axis lobes when it changes the vessel shape. On the actual sufficiently weak N-220 wall, **every such retuning fails** if its zeroth and second normal-pitch coefficients stay in a compact family as specified below and the second coefficient retains a nonzero angular signal. The result applies even if the later kinetic history is allowed arbitrary angular complexity. At the 25th fast harmonic the material meridian gives a coefficient of magnitude over \(4.02\times10^8\) in the one-cell normalization. Two phases in the same cell therefore see different compatibility conditions for essentially the same laboratory angular frame. [N-220 packet](../reasoning/2026-12-09-shaped-wall/packet-certificate.md) · [Fixed-template predecessor](shaped-wall-grazing-launch-holonomy.md)

## Physical hypotheses and uniform statement

Let \(n\) be the outward normal and \(v\) a unit tangent at the material boundary. Laboratory frames \(w=(n,v)\) belong to the compact manifold \(US^2\). Write \(\omega=\sqrt{1-u^2}\,v+un\). At launch the gas-side specular distribution on a nonempty open band of momentum magnitudes has the form \(C(P)+A(P)\mathcal H_\epsilon(n,v,u)\) with \(A>0\) and spatially homogeneous radial terms. Set \(h_\epsilon(w)=\mathcal H_\epsilon(w,0)\) and \(t_\epsilon(w)=\partial_u^2\mathcal H_\epsilon(w,0)/2\). The templates and the band can be chosen anew on each member. The field amplitude, physical minor-length unit and nonzero particle charge are fixed in the shape limit; below we use units with minor length one and axial normalization \(B_0>0\).

On the actual unit tangent bundle use the geodesic horizontal derivatives \(X,Y\) along \(v,Jv\), \(Jv=n\times v\), and the vertical angle derivative \(Z\). Put \(k=\langle\nabla_v n,v\rangle\), \(b=B\cdot Jv\). Pullbacks of the templates by the actual frame map are denoted by the same letters. The global cleared launch residual is

\[
\begin{split}
 R_\epsilon&=2F_\epsilon t_\epsilon+L_\epsilon h_\epsilon,\qquad F_\epsilon=bXk-kXb,\\
 L_\epsilon h&=bkXh+(bZk-kZb)Yh-(bYk-kYb)Zh.
\end{split}
\]

In N-373 and N-375 a smooth collisionless specular history through grazing, a source-free exterior gas collar, static tangent guide and zero electric field give \(R_\epsilon=0\). Real analyticity of the two actual launch jets permits continuation from the open set of physical resonances on the momentum band to the whole material unit tangent bundle. The limiting jets below need no analyticity. N-377 yields this same identity for the smooth conservative electron Maxwell–BGK channel under its launch and gain-calibration conditions: reversal-even launch, \(E=0\) in a collar, \(\partial_t E=0\) and actual harmonic trace on the wall, compact high-energy tails and the occupied homogeneous radial calibration when the common positive rate varies in space. Both derivations use launch compatibility for a pulse of positive duration. The geometric theorem can also be used when the global identity is supplied independently. A local compatibility relation for merely smooth jets on a restricted resonant set gives a different premise. [Collisionless resonance](shaped-wall-resonant-grazing-launch.md) · [Global continuation](shaped-wall-grazing-launch-holonomy.md) · [Maxwell–BGK calibration and assumptions](shaped-wall-bgk-grazing-launch.md)

Let \(\mathcal K\) have compact closure in \(C^2(US^2)\times C^0(US^2)\) for \((h,t)\). Use any fixed smooth metric and finite atlas. Suppose every limit pair has \(t\not\equiv0\). An equivalent compact-family condition is \(\inf_{\mathcal K}\|t\|_\infty>0\). There exist constants \(c,\epsilon_*>0\) depending on this family and the fixed normalization such that **every** accepted N-220 geometry with \(0<\epsilon<\epsilon_*\) and every pair in \(\mathcal K\) obey

\[
                       \|R_\epsilon\|_\infty\ge c\epsilon .                \tag{1}
\]

The norm ranges over the entire actual wall unit tangent bundle. Neither constant is evaluated. In particular there is no exact smooth pulse launch in either kinetic model under its stated hypotheses. An allowance applied only on the originally sampled physical resonances cannot directly be inserted into (1), because exact analytic continuation alone gives no quantitative extrapolation of small errors.

## Taking the difference within one cell

If (1) fails, choose \(\epsilon_j\downarrow0\) and a convergent subsequence of pairs \((h_j,t_j)\to(h_*,t_*)\) in the specified norms with \(\|R_j\|_\infty/\epsilon_j\to0\). At any chosen macroscopic longitude \(\phi\), take cells whose initial longitudes approach it within \(2\pi/N=O(\epsilon_j^2)\). Observe each at the same meridional angle \(\theta\) and local tangent angle \(\alpha\). In the limiting straight-cylinder frame \(v=\cos\alpha\,l+\sin\alpha\,m\), where \(l\) is axial and \(m=n\times l\) meridional. The one-cell geometry and normalization give \(F_0=0\). The limit of \(L_j h_j\) is \(-B_0\sin^2\!\alpha\) times the horizontal meridian derivative of \(h_*\) on the normal sphere. It vanishes for every macroscopic frame. Thus \(h_*\) is invariant under parallel transport along every meridian, first for \(\sin\alpha\ne0\) and then by continuity in the tangent direction. North-to-south transport reflects a horizontal direction angle \(\beta\) to \(2\phi+\pi-\beta\). Varying \(\phi\) makes the values at both poles direction-independent, and transport from a pole gives \(h_*=\text{constant}\) everywhere. In particular the first and second frame derivatives of \(h_j\) converge uniformly to zero. [Meridian calculation and pole reflection](shaped-wall-grazing-launch-holonomy.md)

Now observe that same cell at two fast longitudinal phases \(\sigma_1,\sigma_2\). Their true laboratory frames \(w_i\) differ by \(O(\epsilon_j)\). As \(L_j\) is a first-order operator on a pulled-back scalar function, write its two values as \(dh_j(w_i)V_i\) in one coordinate chart about the common limiting frame. The coefficient vectors remain bounded and \(V_1-V_2=O(\epsilon_j)\): each has the same cylinder limit plus \(O(\epsilon_j)\) at a common \(\phi,\theta,\alpha\), while the macroscopic change of longitude within the cell contributes \(O(1/N)\). These estimates use finite spatial derivatives of the true N-220 graph and guide. The mean value inequality gives

\[
 |dh_j(w_1)V_1-dh_j(w_2)V_2|
 \le C\epsilon_j\big(\|D^2h_j\|_\infty+\|Dh_j\|_\infty\big)=o(\epsilon_j).
\]

The coefficients \(Dh_j\) themselves need no \(O(\epsilon_j)\) convergence rate. Expanding \(F_j=\epsilon_j F_1+O(\epsilon_j^2)\) and subtracting the two residuals divided by \(\epsilon_j\) now gives at that limiting frame

\[
 [F_1(\theta,\alpha,\sigma_1)-F_1(\theta,\alpha,\sigma_2)]t_*(n,v)=0.   \tag{2}
\]

All fast phases are available inside a physical cell, with its endpoints identified in the expansion. \(t_j\to t_*\) uniformly gives the same limiting value at both observations. The argument uses no common derivative estimate on the future kinetic histories. [Physical graph and Neumann field](../reasoning/2026-12-09-shaped-wall/05_final_manuscript.md)

## An explicit phase coefficient for the actual wall

Take the actual unit meridian \(m=X_\theta/|X_\theta|\), \(l=-Jm\), and use \(v=m\). The graph is \(r=1+\epsilon h+O(\epsilon^2)\) in this section, where \(h\) now denotes the prescribed **wall graph coefficient**. The potential of the normalized guide is \(\sigma+\epsilon f+O(\epsilon^2)\). The bending parameter is \(O(\epsilon^2)\). In the straight-cylinder orthonormal frame, first variation of outward meridional curvature and of the longitudinal field at the material gives

\[
 k(m,m)=1-\epsilon(h+h_{\theta\theta})+O(\epsilon^2),\qquad
 b(m)=-B_0(1+\epsilon f_\sigma)+O(\epsilon^2).
\]

Indeed \(n=e_r-\epsilon h_\theta e_\theta-\epsilon h_\sigma e_\sigma+O(\epsilon^2)\), \(m=e_\theta+\epsilon h_\theta e_r+O(\epsilon^2)\), and \(l=e_\sigma+\epsilon h_\sigma e_r+O(\epsilon^2)\). The metric length factor \(|X_\theta|^{-1}=1-\epsilon h+O(\epsilon^2)\) enters the curvature. The intrinsic \(\nabla_m m\) is \(O(\epsilon)\) along \(l\), while \(\mathrm{II}(m,l)\) and \(B\cdot m\) are both \(O(\epsilon)\). Thus the connection corrections from differentiating the chosen meridian in \(Xk\) and \(Xb\) are \(O(\epsilon^2)\). Acting on their constant leading values also removes the first-order correction to \(m\cdot\nabla\). Consequently

\[
           F_1(\theta,\pi/2,\sigma)/B_0
             =\partial_\theta(h+h_{\theta\theta})+f_{\sigma\theta}(1,\theta,\sigma).
\]

At meridional frequency one the graph term vanishes identically. At the distinct fast frequency 25 the actual potential has the sole term \(u_{1,25}(r)\sin(\theta-25\sigma)\). The resulting real sine coefficient \(25u_{1,25}(1)\) lies strictly between \(-402881777\) and \(-402881776\). This exact interval follows from the existing N-220 checker in its [computations directory](../reasoning/2026-12-09-shaped-wall/computations/finite_packet.py).

```python
from fractions import Fraction
import finite_packet as packet

coefficients, _ = packet.device_coefficients()
radial_value, _ = packet.radial_values(1, 25, Fraction(1))
bound = (coefficients[1, 25] * radial_value).times_nonnegative_integer(25)
assert -402881777 * packet.SCALE < bound.lo <= bound.hi < -402881776 * packet.SCALE
```

The complex coefficient of a single fast sign has half this magnitude, independently of \(\theta\) and \(\phi\). At general tangent angle the fast coefficient is a trigonometric polynomial in \(\alpha\): \(b,Xk,k,Xb\) act as forms of tangent-direction degrees one, three, two and two, respectively, by parallel transport. Each product therefore has degree at most four, also after first variation in the smooth frame \((l,m)\). For every fixed \(\theta,\phi\) that polynomial is nonzero at the meridian. Its nonzero set is dense in that tangent circle. For each such direction there are two phases with a nonzero difference in (2) by Fourier orthogonality. Continuity of \(t_*\) in the directions proves that \(t_*=0\) on the entire circle. All normals, including the two poles, occur in the limiting cylinder frames as \(\theta,\phi\) vary. This contradicts the uniform second-jet reserve and proves (1).

## Positive repaired lobes and the adaptive parameters

For a tangent axis \(a\), repaired lobe \(B_L(y)=y^{2L}[1+L(2L+3)(1-y^2)]\) and integer \(L\ge1\), the angular mean of its second coefficient on the grazing tangent circle is independent of \(a\). With \(M_L=4^{-L}\binom{2L}{L}\), N-375 gives

\[
 c_L=\tfrac12 L(2L+1)M_L,\qquad c_1=\tfrac34,
 \qquad c_{L+1}/c_L=(2L+3)/(2L)>1.
\]

A normalized positive mixture has mean second coefficient at least \(3/4\) at every normal, regardless of how its axes or orders change. If only a fraction \(w\) of the angular normalization is assigned to repaired lobes and the rest is isotropic, the bound is \(3w/4\). A common positive lower bound on the integrated active fraction, or at one possibly varying normal, suffices for a uniform sup-norm reserve. These claims require finite moments and justified differentiation under any mixture integral. After subtracting a permitted homogeneous isotropic background, an overall positive shell amplitude can be absorbed into \(A(P)\). [Lobe construction](shaped-wall-rotation-orbits.md) · [Evaluation of the second pitch coefficient](shaped-wall-grazing-launch-holonomy.md)

For example the original two-axis formulas, with orders \(1\le L\le L_{\max}\), may use independently retuned laboratory axes provided their mutual angle stays uniformly away from both zero and \(\pi\). The denominator \(|e_1\times n|^{2L+2}+|e_2\times n|^{2L+2}\) then has a positive uniform lower bound by compactness, and the cleared numerator is polynomial in the axes, \(n\), and \(v\). These formulas give a compact family in every fixed finite derivative norm. The result also covers bounded orders and arbitrary positive mixing measures with scale-uniform derivative equicontinuity of the two resulting jets. For instance uniform \(C^{2,\gamma}\) bounds on \(h\) and \(C^{0,\gamma}\) bounds on \(t\), with fixed \(\gamma>0\), suffice by compact embedding. Raw angular degree alone leaves the possibility of increasingly rapid dependence of weights on the laboratory normal. An untracked change of radial band within a shell, arbitrary explicit fast-cell dependence, or a general uncalibrated kinetic source requires another test. No threshold for such data or unrestricted three-dimensional stellarators is inferred.

`first_meridian_mode`, `mode_contrast`, `first_order_pair`, `phase_pair_limit`, `zeroth_azimuth`, `repaired_order_floor`, `repaired_mixture_floor` and `compact_sequence_exclusion` verify the stated algebraic, norm, limit, moment and subsequence steps in Lean. The wall expansion, global compatibility under the named kinetic models, and physical frame sampling are manuscript arguments. [Lean implementation](../../PlasmaLean/Design/PhasePairObstruction.lean)
