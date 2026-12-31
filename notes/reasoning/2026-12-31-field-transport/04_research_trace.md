# Excursions at prescribed rates

The relevant files are in `PlasmaLean/Design` with prefix `CircularMovingGraphRelResolvedWallGyro`. The namespace ends in `WallDiffusion.Gyro`.

## What is proved

For a thermal history measure and an admissible scalar test differing from the height \(\chi\) by at most \(C\), the mass reaching a displacement greater than \(2C+L+t\) from the history's first mark is bounded by
\[
 \frac{\int |\mathrm{drift}|\,d\mathrm{Occ}}{L}
 +\frac{\int \mathrm{rateCov}\,d\mathrm{Occ}}{t^2},\qquad L,t>0.
\]
This is a first excursion during the pulse, including histories born after launch and paths which return. See `magnetic`, `magnetic_group`, `occupation`, `finite` and `pair_estimate`. The bound is in history mass. A probability for a subgroup requires normalization.

Write \(d=2\nu\), \(a=c/H\), \(b=\kappa B\), \(n=\nabla\chi\), \(0<k\le |b|\). The frame estimates use
\[
 R^2=\frac{|v|^2|n|^2}{d^2+(a|b|)^2}.
\]
`Frame.endpoint` bounds the squared endpoint correction by \(R^2\). `Frame.angular` bounds the angular price by \(|d|R^2\). These are pointwise bounds. `Frame.unmatched` and `Frame.soft_error` keep the parallel, magnitude, field mismatch and low momentum errors visible.

For inverse cube scattering with positive coefficient \(\alpha\), a smooth momentum pair uses
\[
 w=\frac{k a |p|^4}{2\alpha H_r(p)},\quad
 X=\frac{k n}{|b|^2},\quad Y=\frac{b\times n}{|b|^2},\quad
 V=\frac{wX+w^2Y}{1+w^2}.
\]
`pair_electric` controls the joint radial derivative cost of the two scalar weights along the Lorentz force by \(4(|\kappa||E|)^2\) after multiplication by \(|p|^2\).

## Remaining implication

Combine the frame estimates with the stochastic pair test, retaining spatial derivatives, parallel leakage and actual electric and magnetic errors. A small endpoint correction alone cannot bound an excursion. A fixed-rate transport estimate for given histories would still require separate continuation and reaction estimates to give a fixed-rate burn theorem.
