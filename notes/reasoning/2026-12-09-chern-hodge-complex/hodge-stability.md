# Sharp sensitivity of a projected harmonic field to fibre area

The [projective-bundle calculation](chern-weil.md) reduces one flexible Chern–Weil construction to a physical weighted Hodge problem. How much can its field actually change if the fibre area is allowed to vary? The following sharp estimate uses a **fixed meridian flux** on a smooth bounded Euclidean solid torus \(\Omega\). It applies more generally to the corresponding harmonic projections for fixed relative cohomology class.

Let \(H\) be the usual vacuum minimizer of \(\int |B|^2\) among solenoidal tangent fields in this flux class. For smooth \(0<m\le w(x)\le M\), let \(B_w\) minimize \(\int |B|^2/w\) in the same class. The Euler equations are \(\operatorname{curl}H=0\) and \(\operatorname{curl}(B_w/w)=0\). In both minimizations smooth flux-preserving differences are allowed, or one can take their closed \(L^2\) completion. Then
\[
 \frac{\|B_w-H\|_2}{\|H\|_2}\le\frac{M-m}{2\sqrt{mM}}
 \quad\text{for nonzero flux}.
\]
Set \(D=B_w-H\), \(T=1/w\), and use the unweighted inner product. Stationarity gives \(D\perp H\), \(D\perp TB_w\). For \(c=2/(1/m+1/M)\), multiplication by \(1-cT\) has operator norm at most \(a=(M-m)/(M+m)\). Hence
\(\|D\|^2=\langle D,(1-cT)B_w\rangle\le a\|D\|\|B_w\|\).
Substitute \(\|B_w\|^2=\|H\|^2+\|D\|^2\) and solve. At \(m=M\) the two fields coincide.

**Sharpness on an actual Euclidean torus.** On a circular solid torus away from the cylindrical axis take \(H=C\nabla\varphi\). For any axisymmetric \(w\), set \(B_w=wH/\bar w\), with \(\bar w=\int w|H|^2/\int |H|^2\). This is tangent and divergence free, has the required meridian flux (the disk weight is proportional to \(dR\,dz/R\)), and \(B_w/w\) is vacuum. The ratio on the left is the standard deviation of \(w\) divided by its mean in the probability measure proportional to \(|H|^2\,d^3x\). Take value \(M\) on a fraction \(m/(m+M)\) of that measure and \(m\) elsewhere. The ratio is exactly the right side. Smooth axisymmetric approximations retaining the same bounds approach this value. This constant therefore cannot be improved for smooth fibre weights on the family.

It is an energy-norm bound on changing the **field**. It does not bound curl, for which derivatives of \(w\) matter. For example, weights \(1+\delta\sin(kz)\) on the same round torus have uniformly small contrast for small \(\delta\), but the supremum of the curl of \(wH/\bar w\) grows with \(k\delta\). It also gives no pointwise torus or particle stability from \(L^2\) closeness alone. The test is useful before a weighted projected field is accepted as a new exact Euclidean vacuum design.
