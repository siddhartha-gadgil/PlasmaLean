# How much winding can a small wall deformation produce?

Consider the same repeated circular cell with metric \(dx^2+dy^2+(1+\kappa x)^2ds^2\), \(s\bmod 2\pi\), \(0\le\kappa\le\kappa_0<1/a\). The undeformed disk has radius \(a\). Deform its wall by a normal graph of small norm \(\delta\), controlling a fixed sufficiently high Hölder norm on the **one-cell** surface. Hold the cell circulation fixed. The following obstruction is uniform in the number of cells. It also applies to any smooth family of shapes with uniformly bounded first two shape derivatives. The angular statement uses the circular untwisted frame at a fixed positive distance from the central circle.

**First variation in the interior.** At every curvature the background potential is \(s\). It is harmonic, tangent on the round cylinder and period-normalized. For a wall speed \(h(\theta,s)\), the first shape scalar \(u\) has the metric Laplace equation and boundary derivative

\[
 \partial_r u=(1+\kappa a\cos\theta)^{-2}\partial_s h .
\]

The coefficients and the disk are independent of \(s\). Averaging therefore gives a two-dimensional uniformly elliptic homogeneous Neumann problem for \(\bar u\). Its energy identity shows \(\bar u\) is constant. In the interior, the first variation of the transverse velocity, with \(s\) as clock, is \((1+\kappa x)^2\nabla_\perp u\). Its integral over a cell is zero on **every fixed interior disk**. The background transverse velocity is identically zero, so the first variation of the one-cell return is identically zero there. This extends the boundary first-variation observation to the directional estimate needed in the interior. [Roussel’s shape derivative and boundary result](https://arxiv.org/abs/2406.08178)

**Quantitative bound.** On any fixed smaller disk the true one-cell transverse displacement is at most \(C\delta^2\). Indeed the pullback of the mean-zero Neumann inverse to the reference cell and the finite-time field-line flow have bounded second derivatives with respect to the wall near zero. This follows by twice differentiating the coercive variational problem, with uniform elliptic and trace estimates, taking interior derivatives, then differentiating the ODE. Constants are uniform on the compact range of curvatures above. Apply Taylor along the line from zero graph to the specified graph. During a partial cell the transverse displacement is at most \(C'\delta\). On a magnetic torus for which each section remains in a fixed annulus \(r_-\le r\le r_+<a\), \(r_->0\), the lifted angular advance per cell is at most \(C''\delta^2\) in absolute value. The small partial paths fix the lift, excluding hidden full turns inside a cell. Summing through the physical period and then through arbitrarily many periods yields

\[
 |\iota|\le C_{a,r_-,r_+,\kappa_0}\,N\delta^2 .
\]

An order-one lower bound on transform on such a surface therefore requires \(N\ge c\delta^{-2}\). The [prescribed-wall family](05_final_manuscript.md) attains this inverse-square order. Its fixed nonzero leading wall has norm proportional to \(\epsilon\) for small \(\epsilon\). This is an exponent comparison for near-round repeated cells, fixed normalized wavelength, fixed interior annuli and bounded shape norms. It is not a bound on arbitrary stellarator aspect ratios. Allowing the minor radius, angular reference frame, wavelength or derivative norm to vary changes the hypotheses.
