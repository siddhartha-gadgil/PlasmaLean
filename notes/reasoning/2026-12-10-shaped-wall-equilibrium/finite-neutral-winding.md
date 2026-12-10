# Centered two-sheet winding and the marked particle well at 320 kPa

At the 5 T reference pressure, the **finite-thickness** centered two-sheet response still brackets both prescribed rotations, on the disjoint radii \([3/4,49/64]\) and \([25/32,13/16]\). The original marked Morse well fails this centered test: the leading magnetic-strength gradient at its probe is strictly positive in the outward direction. The undeformed straight axial core itself has zero transverse winding; the numbers below concern the centered, wall-forced first-order potential and its second-order averaged rotation. A bent finite-pressure device must also select an eccentric equilibrium center and verify its own winding and strength. [Neutral straight equilibrium](neutralized-sheets.md) · [Original wall and probe conditions](../2026-12-09-shaped-wall/05_final_manuscript.md)

## Set the thickness from pressure

Take \(R=1,\ b=999/1000,\ A_c=A_o=1,\ A_s=0,\ K^2=10\delta,\ a=b-\delta\), in wall-radius and 5 T guide-field units. For fully ionized, equimolar D–T with \(T_i=T_e=10\,\mathrm{keV}\), \(n_e=10^{20}\,\mathrm{m}^{-3}\), the prescribed core pressure is exactly \(p_c=320435.3268\,\mathrm{Pa}\) for the nominal inputs. The positive solution is determined by
\[
 10\delta[(b-\delta)^{-2}-b^{-2}]=2\mu_0 p_c/(5\,\mathrm T)^2 .
\]
The left side increases strictly from zero to infinity on \(0<\delta<b\). Rational bisection, allowing \(\mu_0\in[1.256637060,1.256637063]\,10^{-6}\) in SI units, gives
\[
 0.960106589585<a<0.960106589632,\qquad
 0.388934103689<K^2<0.388934104143.
\]
The middle thickness is about \(0.03889341\) wall radii, while the outer vacuum gap stays \(0.001\). This parameter also satisfies the straight ideal-energy sufficient inequality \(K^2 b^2<a^4\). [SI reference and units](thermal-window.md)

## Mode-by-mode finite-thickness solution

Use potential \(u(r)\sin(j\theta-nz)\) and interface displacement \(v\cos(j\theta-nz)\). Start with a unit incident **core** amplitude \(u=U_j(n,r)=2^j j!I_j(nr)/n^j\). In each annulus the potential solves \(u''+u'/r-(j^2/r^2+n^2)u=0\). Write \(w=-K\phi_s\) in the middle. Tangency of both adjacent fields to the moving interface and continuity of total pressure, including the radial derivative of \(K^2/(2r^2)\), give the following exact shooting data:
\[
\begin{aligned}
 v_a&=U_j'(n,a)/n,\\
 w(a)&=(a^2/j)[n U_j(n,a)-K^2v_a/a^3],&
 w'(a)&=jK^2v_a/a^2,\\
 v_b&=b^2w'(b)/(jK^2),&
 \phi_o(b)&=[jw(b)/b^2+K^2v_b/b^3]/n,&
 \phi'_o(b)&=nv_b .
\end{aligned}
\]
Here primes on \(U_j\) are radial derivatives. Propagate first from \(a\) to \(b\), then from \(b\) to \(R=1\). The real wall derivative for the original unit packet is \(U_j'(n,1)\); hence the multiplier on its actual incident coefficient is \(t_{jn}=U_j'(n,1)/\phi_o'(1)\). It is independent of the sign of \(K\). For the 26 prescribed modes every multiplier lies in \([0.0016108527,0.9259240356]\).

An independent variational formula checks the interface signs. In the state \((u,ru')\) let \((A,C,D)\) denote the two diagonal entries \(A,D\) and lower-left entry \(C\) of the middle transfer matrix, with \(C_o,D_o\) the corresponding outer entries. For radial endpoint derivatives \(h_-=r_-u'(r_-),h_+=r_+u'(r_+)\), the annular energy is \((A h_+^2+D h_-^2-2h_+h_-)/C\), since the determinant is one. Put
\[
\begin{aligned}
 l_{11}&=a n^2U_j(n,a)/U_j'(n,a)+(K^2/a^2)(j^2D/C-1),\\
 l_{22}&=b^2n^2 D_o/C_o+(K^2/b^2)(j^2A/C+1),\qquad
 g=j^2K^2/(abC).
\end{aligned}
\]
The off-diagonal displacement stiffness is \(-g\). Minimization with the prescribed outer derivative gives \(t_{jn}=n^2b U_j'(n,1)g/[U'_j(n,a)C_o(l_{11}l_{22}-g^2)]\). The checker verifies positive determinants and intersects the shooting and variational enclosures in every mode.

The separately implemented impedance method eliminates the inner displacement first, obtains a Robin trace at the outer plasma face, and bounds the intervening annular ODE by an ordered product of positive matrices on 64 radial slices. All 26 shooting intervals lie inside its independent nominal enclosures. For example the direct enclosures at \(r=4/5,33/40\) are respectively \([0.8204113,0.8204114]\), \([1.9232374,1.9232375]\), inside the Robin results \([0.818823,0.821996]\), \([1.919480,1.926986]\). The containment compares two computational enclosures at the common nominal permeability; the direct method additionally includes the entire stated permeability band. [Independent impedance checker](computations/nominal_eccentric.py)

## Winding and the particle probe

Multiply the actual N-220 coefficients by \(t_{jn}\) before applying its square formula for \(2^{-37}\Omega(r)\), in turns per full toroidal circuit. Distinct positive longitudinal frequencies occur only once, so all surviving mean quadratic products have zero angular index in the centered configuration; the mean transverse gradient of the second-order core harmonic potential vanishes. The positive Bessel series imply the resulting rotation increases and is convex in the action \(r^2/2\). [Centered averaging and square formula](finite-pressure-winding.md)

| Radius | Enclosure in turns |
| --- | --- |
| \(1/2\) | \([0.000118,0.000119]\) |
| \(17/32\) | \([0.000260,0.000261]\) |
| \(47/64\) | \([0.094759,0.094760]\) |
| \(3/4\) | \([0.156768,0.156769]\) |
| \(49/64\) | \([0.261080,0.261081]\) |
| \(25/32\) | \([0.437649,0.437650]\) |
| \(13/16\) | \([1.253620,1.253621]\) |

Squared endpoint comparisons place \(\sqrt2/8\) and \(\sqrt2/2\) strictly inside the two new rotation ranges. Backward secants give shear greater than \(5.3471\) and \(14.6106\) throughout the respective collars. Both old collars end at or below \(17/32\), far below the first target.

At the old marked probe \(p=(r,\theta,z)=(1/2,0,0)\) the guide-normalized field strength has leading perturbation \(\epsilon f_z\). For the transmitted packet,
\[
 f_z(p)=-\sum n c_{jn}t_{jn}U_j(n,1/2)\in[-0.048532035,-0.048471052],\qquad
 \partial_r f_z(p)=-\sum n c_{jn}t_{jn}U'_j(n,1/2)\in[0.188648575,0.189549651].
\]
The derivative matters: it excludes **any critical point tending to this probe** in a centered expansion with bounded \(C^1\) order-\(\epsilon^2\) remainder. Continuity keeps the leading radial derivative positive on a fixed neighborhood and the order-\(\epsilon^2\) field cannot cancel it there at small \(\epsilon\). In particular the previously specified order-\(\epsilon\)-near-probe three-dimensional magnetic minimum and its all-time pocket mechanism cannot be transferred unchanged. The probe is also interior to both of the new winding collars. This calculation leaves other locations and eccentric configurations open. At fixed \(r>0\) in the centered core the leading strength varies with \(z\), since every forced frequency is distinct and at least one \(c_{jn}t_{jn}\) is nonzero. Such along-field mirror variation is weaker than a three-dimensional energy pocket.

## Checking the enclosures

Run the standard-library checker from the research repository root:

~~~sh
python3 -B notes/reasoning/2026-12-10-shaped-wall-equilibrium/computations/finite_neutral_winding.py --compare-impedance
~~~

The original packet coefficients and regular Bessel values use the original 384-bit outward dyadic bounds. For each finite annulus the checker propagates unit columns of \((u,v)=(u,ru'/n)\) in \(x=(r-r_-)/r_-\), retaining coefficients of orders \(0\) through \(95\). The differential equations are
\[
 (1+x)u_x=nv,\qquad
 (1+x)v_x=[j^2+n^2r_-^2(1+x)^2]u/n .
\]
For complex \(|x|\le1/2\), the coefficient matrix has maximum row sum at most \(6.5n\le169\), since \(j\le n,\ r_-\le1\). Along any radial segment its fundamental matrix has norm at most \(e^{169/2}<2^{128}\). Cauchy's coefficient bound and the checked \(|x|\le1/20\) therefore bound each omitted tail by \(2^{128}10^{-96}/(1-1/10)<2^{-185}\), added to both ends before forming the variational and shooting solutions. The trace-zero ODE preserves determinant one; the checker also tests this identity for every annular matrix. Bounds include the pressure-root box throughout. The finite arithmetic and the shape-to-dynamics implication have distinct scopes; neither has been formalized in Lean in this file. [Checker](computations/finite_neutral_winding.py) · [Original Bessel enclosure](../2026-12-09-shaped-wall/packet-certificate.md)
