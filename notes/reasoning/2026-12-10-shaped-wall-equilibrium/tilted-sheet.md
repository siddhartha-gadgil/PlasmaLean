# Prescribed pressure and a small toroidal plasma current remove the alignment

Fix an admissible N-220 device and its marked outer plasma torus. For **every sufficiently small prescribed pressure jump** \(\Delta p>0\), there are closed analytic exterior field traces with a strictly positive uniform angle between their field directions and the core field, measured by the absolute cross product. Their signed enclosed toroidal currents can be chosen from a positive-measure subset of a prescribed small interval proportional to \(\Delta p\), of either sign. The excluded fraction tends to zero. The core field, its two windings, and the material vessel are those of N-220. The intervening supported winding closes the new exterior field. This conclusion uses the manuscript-level KAM construction of N-236. [Pressure-jump Hamiltonian](moving-sheet-extension.md) · [Closure against the original wall](original-wall-winding.md)

## Two independent action parameters

Choose \(2\pi\)-periodic physical-flow linearizing angles preserving the marking, with meridian in coordinate 1. The core flow is \(\omega=(\omega_1,\omega_2)\), \(\omega_2>0,\ \iota=\omega_1/\omega_2\); \(\alpha=G\omega\) is its metric covector and \(a=[\alpha]\) its constant period representative. For a translated external graph write its divided-by-\(2\pi\) action as \(c=(j,c_2)\), its one-form as \(\beta=\alpha+I_c\), and
\[
 e=\mu_0\Delta p,\qquad j=\frac{\mu_0 I_{\rm tor}}{2\pi},\qquad
 b=(1,-\iota),\quad v_0=(0,1/\omega_2)=a/(\omega\cdot a).
\]
The Hamiltonian is \(K=\omega\cdot I+I^TG^{-1}I/2\). EFK supplies a smooth candidate family and smooth frequencies \(\Omega(c)\). Where these frequencies are uniformly Diophantine the graphs are exact invariant pressure solutions. In fixed-device \(C^1\) norms the candidates satisfy \(I_c=c+O(|c|^2)\). One way to see the derivative directly is to perform the finite Birkhoff normalization using generating functions starting in degree two in momenta: they change momenta by \(O(|c|^2)\), even when they change angles to first order. The subsequent generating function in EFK Proposition 4.2 is \(O_2(r,c)\), uniformly on narrower angular strips with smooth frequency dependence. The constant section \(r=c\) has the stated momentum expansion under both transformations. All candidate graphs are Lagrangian and carry the same preserved actions, including away from accepted frequencies. [Eliasson, Fayad and Krikorian, Proposition 4.2 and Corollaries 4.3–4.4](https://arxiv.org/pdf/1311.7334#page=17)

Define the extended energy \(E(c)=\langle K(\phi,I_c(\phi))\rangle_\phi\). It equals the actual pressure energy on good graphs. Because \(\langle I_c\rangle=c\),
\[
 E(c)=\omega\cdot c+\tfrac12 c^TA c+O(|c|^3),\qquad
 \Omega(c)=\omega+A c+O(|c|^2),\qquad A=\langle G^{-1}\rangle>0.
\]
The second formula follows from the quadratic Birkhoff coefficient and EFK. Since \(\partial_{c_2}E(0)=\omega_2\ne0\), the variables \((e,j)=(E(c),c_1)\) are smooth coordinates. On their local inverse, \(c=e v_0+j b+O((|e|+|j|)^2)\). At constant \(e\), the derivative at zero of \(r=\Omega_1/\Omega_2\) with respect to \(j\) is \(b^TAb/\omega_2>0\). It stays bounded above and away from zero on a fixed smaller chart. This is the transversality needed on each actual pressure slice.

In these angles the coefficient of \(\alpha\wedge(e v_0+j b)\) equals \((e\alpha_1-j|H|^2)/\omega_2\). Compactness and \(\min|H|>0\) give an open cone of values of \(j/e\) of either sign with a uniform first-order determinant margin. In particular a fixed action ray \(t(a+s b)\) with sufficiently large \(|s|\) gives uniform noncollinearity on its accepted actions and \(e=t\,\omega\cdot a+O(t^2)>0\). Allowing the second parameter to vary also fills every sufficiently small pressure.

## How much freedom is left at a fixed pressure?

For example, choose a closed interval \(s_1\le j/e\le s_2\), \(s_1<s_2\), strictly inside either separation cone. For each small \(e>0\), its exterior frequency ratios occupy an interval of length comparable to \(e\), within \(O(e)\) of the bounded-type number \(\iota\). For fixed \(\tau>2\) and a sufficiently small fixed \(\gamma>0\), delete intervals \(|r-p/q|<\gamma q^{-\tau-1}\). Since \(|\iota-p/q|\ge d_0 q^{-2}\), a deleted interval reaching this window must have \(q\gtrsim e^{-1/2}\). Each such denominator contributes at most \(O(eq+1)\) numerators. The total removed length is at most \(C(e^{(\tau+1)/2}+e^{\tau/2})=o(e)\). The uniformly bounded inverse derivative transfers this estimate to currents. Lowering the vector Diophantine constant to account for the positive lower bound on \(\Omega_2\) makes the retained graphs admitted by EFK. This works for each sufficiently small \(e\), without selecting a subsequence of pressures.

For independent tolerances, fix \(J>0\) sufficiently small and prescribe \(j\in[J,2J]\) or \(j\in[-2J,-J]\). Every prescribed \(0<e<c_*J\), for a sufficiently small device-dependent \(c_*>0\), has good separated currents in that window with excluded fraction \(O(J^{\tau/2-1})\) uniformly in \(e\). Indeed the frequency range has length comparable to \(J\) and distance \(O(J)\) from \(\iota\), and the \(j\,b\) term uniformly dominates \(e v_0\). Consequently any positive absolute current cap permits positive pressures while the required net plasma current tends to zero. A single prescribed pair \((e,j)\) fixes both actions, and its frequency can fall in a resonance gap of this argument.

The exterior winding cannot itself equal the original \(\iota\) on a uniformly separated trace. Indeed \(b(V)\), \(V=\beta^\sharp\), then has fixed strict sign because \(\alpha\wedge\beta=-\omega_2\,\det G\,b(V)\) in the marked chart. Its mean against the positive invariant probability of the exterior flow is \(\Omega_1-\iota\Omega_2\), computed by integrating the derivatives of the periodic part of its degree-one conjugacy. Hence that mean cannot vanish. Both original target transforms refer to the plasma side.

## Current scale on the actual marked torus

In the physical cell coordinates \((u,s)\) of the [return-time calculation](shaped-sheet-curvature.md), \(b=du\) exactly. It kills \(H\), is closed and has meridional period \(2\pi\); its section pullback is invariant under irrational rotation, so it is precisely \(du\) there and throughout the suspended cell. The physical representative of \(v_0\) is the clock covector \(b_\epsilon/c_\epsilon\) in that calculation. Consequently, for a bounded interval of \(j/e\), the \(du\wedge ds\) coefficient obeys
\[
 \frac{\alpha\wedge\beta}{e}
 =-\frac{j}{e}-\frac{2A_*}{\iota}\cos u+o_\epsilon(1)+o_{e;\epsilon}(1)
\]
in a fixed cell, with \(A_*\) the limiting marked radius. Here the device is taken sufficiently small first, then the pressure at that fixed device. An accepted trace repeats in every cell by uniqueness at fixed periods, so a strict separation margin in the formula holds on the entire physical interface.

When \(|j/e|>2A_*/|\iota|\) by a fixed margin the sheet is uniformly noncollinear. When the ratio lies below this threshold by a fixed margin, collinear points persist. For ratios sufficiently close to zero their locations remain in the previously certified adverse-curvature patch, so simply taking an arbitrarily tiny nonzero current at a fixed pressure cannot cure that instability. The equality case requires higher terms. In units of minor radius \(a_*\) metres and seed strength \(B_*\) tesla, the limiting current per pressure boundary is
\[
 \frac{|I_{\rm tor}|}{\Delta p}=\frac{4\pi A_*}{|\iota|}\,\frac{a_*}{B_*}.
\]
For the outer marked torus the dimensionless factor is approximately \(9.27\). This is an asymptotic boundary between aligned and separated traces, with an explicit margin required on either side. It supplies no numerical amplitude threshold or assessment at nominal fusion pressure.

## Physical boundary and stability

Ampère current here is measured on the vacuum side of the plasma sheet and excludes impressed windings beyond that cut. The supported winding can compensate both period changes to restore the original outer drive. A continuously distributed winding permits both independent periods. A single circle-valued current potential requires commensurate periods. For general periods decompose the winding form as \((du+h_1\,d\phi_1)+h_2\,d\phi_2\) in a marked chart. Each summand separately has at most one period, so the two contour approximations in the original winding estimate can be made independently and their absolute field errors added. Realizing both families with insulated, finite-clearance wires is a further engineering condition.

Uniform noncollinearity enforces ellipticity of the free-interface symbol for each fixed tilted state. Secchi–Trakhinin's local well-posedness result also assumes their compressible plasma, pre-Maxwell vacuum, regularity, compatibility and boundary conditions. Margins shrink as the currents and pressures vanish. The tilted trace alone supplies neither positive ideal potential energy for the existing vessel nor an operating-pulse growth bound. A rigid perfect conductor placed at additional small standoff changes the perturbation problem and can furnish a separate energy proof. [Secchi and Trakhinin, Nonlinearity 27 (2014)](https://doi.org/10.1088/0951-7715/27/1/105) · [Original pressure-sheet energy test](adverse-sheet-stability.md)
