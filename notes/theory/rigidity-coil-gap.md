# A finite winding test and a uniform quasisymmetry gap for bounded coils

## Metadata

| Field | Value |
|---|---|
| ID | N-rigidity-coil-gap |
| Title | From one relative turn to a regional lower bound |
| Kind | Proof, design obstruction |
| Addresses | G-1, G-10, Q-16, Q-25, Q-40 |
| Depends on | [N-219](period-rigidity-assessment.md), [N-220](plasmalean-proofs-assessment.md) for context |
| Dependency requirement | Exterior rank rigidity in a connected unbounded vacuum, plus the elementary adjugate inequality |
| Produces | Finite trajectory obstruction, uniform family separation, local integral and supremum bounds, computable search for a lower bound |
| Difficulty | Research, especially closure of the transform condition |
| Status | Proved informally, conditional on the stated exterior theorem. No novelty or device claim. |
| Lean evidence | No new declaration. Inputs inspected in [ExteriorRigidityFull](../../PlasmaLean/Theory/Fields/ExteriorRigidityFull.lean) (on demand, VacuumField.rank_rigidity) and [QSRankIdentity](../../PlasmaLean/Theory/Fields/QSRankIdentity.lean) (QSRank.abs_rankForm_mul_norm_le_max). No rebuild here. |
| Audit evidence | Not audited |
| Last updated | 21 December 2026 |

## 1. What can be concluded

Consider a family of vacuum fields from a bounded number of closed filamentary coils, with bounded length, bounded current times length, and fixed clearance. Require two separated field lines to execute one full turn **relative to each other** in a bounded interval of geometric toroidal angle, with a uniform lower bound on toroidal field. Then on *any* fixed observation ball away from the coils there is a strictly positive, family-wide lower bound on the maximum absolute rank determinant. For normalized generators of bounded Lipschitz constant there is also a positive regional lower bound on the integral of the original weak quasisymmetry errors. All variables below are nondimensionalized with fixed scales across the family.

There is no need to take a limit of flux coordinates, rotational transforms, invariant tori or angle conjugacies. In particular, the test still works for finite pieces of field lines that later leave the plasma. It excludes arbitrarily accurate weak QS under explicit restrictions. It places no lower bound on heat losses or on deviations from selective omnigeneity.

## 2. The finite test

Write $X(R,\phi,z)=(R\cos\phi,R\sin\phi,z)$, $R>0$. A field segment is a curve $X_i(\phi)$ of this form with
$$
X_i' = R_i B(X_i)/B_\phi(X_i),\qquad B_\phi=B\cdot e_\phi\ne0 .
$$
Take two such segments on the same interval $[0,T]$, $T\ge2\pi$. Suppose
$u=(R_2-R_1,z_2-z_1)$ never vanishes. Define the relative angle change
$$
A=\int_0^T \frac{u_1 u_2'-u_2 u_1'}{|u|^2}\,d\phi .
$$
This equals the change of any continuous argument of $u$. A useful weaker test than $|A|\ge2\pi$ is simply that $u/|u|$ attains both vertical directions during the interval.

**Lemma.** Let $D$ be a connected open vacuum domain containing the exterior of a ball and both segments. Assume $B=O(|x|^{-3})$ at infinity. Put $P=B\cdot\nabla$, $q=|B|^2$, $p=Pq$, $w=Pp$ and
$\mathcal R=\det(\nabla q,\nabla p,\nabla w)$. If the weaker test holds, every nonempty open subset of $D$ contains a point of nonzero $\mathcal R$.

**Proof.** If the determinant vanishes on an open subset, analyticity and nonzero toroidal field ensure the nontriviality hypothesis at arbitrarily large radii. Apply exterior rank rigidity. For a line $L=c+\mathbb R a$, $a\ne0$, the generator $K=a\times(x-c)$ satisfies $[K,B]=0$ and $K\cdot B=0$ throughout $D$. On $L$ this forces $B$ parallel to $a$. By ODE uniqueness a segment meeting $L$ would stay on it for the full interval (the intersection times are relatively open and closed). The horizontal projection of a line lies in an affine line, which misses a ray at positive radius, so this contradicts a full toroidal turn.

Off $L$, orthogonality gives constant azimuth about $L$ along each segment. Thus each lies in a plane through $L$. Neither plane is vertical by the same ray argument. The first plane has equation $z=b+sx+ty$. If the planes differ, the second segment never meets the first plane, since their intersection is $L$. Consequently
$$
u_2-(s\cos\phi+t\sin\phi)u_1
$$
has fixed strict sign. At times $u_1=0$ this fixes the sign of $u_2$. If the planes coincide, the expression vanishes identically and $u_1=0$ is impossible. Both cases contradict the test. Finally a lift changing by at least $2\pi$ takes both vertical directions by continuity. $\square$

The distinction between two actual field lines and an arbitrary moving reference is essential. An artificially rotating reference can wind around even a stationary point in the section.

## 3. Obtaining the test from transform

Suppose there is a closed magnetic axis given by a single-valued graph over $\phi$, and a field torus as in the [contract](../../PlasmaLean/Theory/Contract/StellaratorContract.lean) using **that axis** as the poloidal reference. Suppose throughout that the axis and torus have separation at least $s_0>0$ in each section. Write the continuous polar lift as $\Theta(\theta,\phi)=\theta+h(\theta,\phi)$ with $h$ doubly periodic. For $T=2\pi n$, the angle change between the axis and the line starting at $\theta$ is
$$
A(\theta)=2\pi n\iota+h(\theta+2\pi n\iota,0)-h(\theta,0).
$$
Its average over $\theta$ is $2\pi n\iota$. Thus some starting point gives $|A|\ge 2\pi n|\iota|$. Given $|\iota|\ge i_*>0$, take $n=\lceil 1/i_*\rceil$. No uniform bound on $h$, no ergodicity and no irrationality hypothesis are needed. For example $i_*=1/4$ takes at most four turns. The bare existential reference in IotaOnTorus need not be a field line. This corollary requires the additional axis hypothesis or an independently checked finite test.

### Axis-free alternative for embedded sections

Suppose the torus has smooth, regularly embedded section curves $F(\theta,\phi)=(R,z)$ and the poloidal convention of the contract, with any continuous reference $c(\phi)$. Assume a uniform lower bound $s_*$ on distances between $F(\theta,\phi)$ and $F(\theta+\pi,\phi)$. These are opposite **parameters**, without any assumption about geometric antipodes. Then the same $n$ works with these two trajectories. The reference need not solve a field-line equation.

Indeed the secant $F(\theta,\phi)-F(\theta+\pi,\phi)$ has the same two winding numbers as $F(\theta,\phi)-c(\phi)$. To see this, the reference lies inside each Jordan curve by winding one. Move the second endpoint a small uniform distance along the inward unit normal. Regular embeddedness and compactness permit this, by local invertibility of normal coordinates and positive separation away from the diagonal. The difference never vanishes. For the $\theta$ cycle at fixed $\phi$, contract that inward endpoint to the reference inside the open Jordan disk. For the $\phi$ cycle at fixed $\theta$, choose a path inside each open disk from the inward endpoint to the reference, continuously and periodically in $\phi$. Here are details of this latter choice. Over $[0,2\pi]$ extend the boundary velocity $\partial_\phi F$ smoothly into the plane by a cutoff in the uniform normal collar. Its time-dependent flow carries the initial disk to each moving disk by uniqueness and bounded support. Pull the two endpoint paths back to the initial disk. Join them at time zero by any interior arc and use the inverse final flow on that same arc at time $2\pi$. These four sides define a continuous boundary map of a rectangle into the initial open disk. It extends over the rectangle because a Jordan disk is contractible (Jordan–Schoenflies). Pushing forward recovers the required periodic family. This proves equality of winding numbers on both cycles.

The normalized secant therefore admits an argument on the universal cover of the form $\theta+\tilde h(\theta,\phi)$ with $\tilde h$ doubly periodic. Apply the same averaging identity to the pair with parameters differing by $\pi$, which stay separated and both solve the field equation. No uniform smoothness bounds on the family of sections are used in compactness below. The uniform separation of opposite parameters remains a real restriction.

## 4. Compact family theorem

Fix a closed observation ball $U$ of positive radius with concentric half-radius ball $V$ (also closed), a bounded closed box of section coordinates with $R\ge r_*>0$, and positive $T\ge2\pi$, $b_*,s_*,d$. Fix $N,H,\ell,M>0$. Take at most $N$ closed rectifiable filaments in $|y|\le H$, each of length at most $\ell$, with $\sum |I_j|\ell_j\le M$. Require each filament to stay at distance at least $d$ from $U$ and from the two segments, which stay in the box and satisfy $|B_\phi|\ge b_*$, $|u|\ge s_*$ and the weaker vertical test. For a fixed positive factor $\kappa$ use
$$
B(x)=\kappa\sum_j I_j\oint_{\gamma_j}dy\times\frac{x-y}{|x-y|^3}.
$$

**Theorem.** For a nonempty class there is $\lambda>0$, depending only on these data, such that
$\max_V|\mathcal R|\ge\lambda$ for every member.

**Proof.** Take a sequence approaching infimum zero. Pass to a fixed count and constant-speed parametrizations on $[0,1]$. By equicontinuity and boundedness, a subsequence converges uniformly to Lipschitz loops, whose union is $S$. Vector current measures have bounded variation $M$, hence have a weak-star convergent subsequence on the closed source ball. The limit is supported on $S$ by uniform convergence and is divergence-free by testing gradients. It also has zero total vector integral, by closure of each loop. This argument even allows unbounded currents on shrinking coils.

On $D=\mathbb R^3\setminus S$ the limit Biot–Savart integral is smooth. It has zero divergence by the curl-free kernel, and zero curl by harmonicity of the Newtonian potential off the source and distributional current conservation (insert a cutoff constant near $S$). The vanishing total vector integral cancels the order $|x|^{-2}$ term by the mean value theorem. The fields converge there in every local $C^k$ norm. Indeed on any compact subset the differentiated kernels can be cut off away from the diagonal with no change for large indices, and form compact families of continuous functions of the source variable, so finite nets upgrade weak-star convergence to uniform convergence. The domain is connected. From either of two points the set of intermediate vertices whose straight segment hits a loop lies in a countable union of Lipschitz images of bounded two-dimensional rectangles (rays through a loop), hence has volume zero. Choose a common vertex outside both sets.

The paths have uniformly bounded derivatives by $|B|\le\kappa M/d^2$, the box and $b_*$. Pass to uniformly converging subsequences. The limits retain clearance and separation. Local convergence of fields gives the same lower bound on $|B_\phi|$ and convergence of the right sides of their ODEs, hence the limits are field segments. The test persists by passing to subsequences of the two witnessing times in $[0,T]$. Now $\mathcal R$ vanishes on $V$ by local $C^3$ convergence, contradicting the lemma. $\square$

A useful extension replaces all filament constraints with bounded total variation of divergence-free current measures supported on a fixed compact set whose unbounded complementary component contains $U$ and all allowed paths with uniform clearance. One must keep the limiting paths in that component, automatic by clearance and convergence. The same proof then allows arbitrarily many coils. A closed winding surface separating the plasma from infinity fails this condition. For a finite filament class no fixed connecting corridor was assumed.

## 5. Explicit transfer to physical equations in model units

Here is an integral estimate that takes any certified lower bound $\lambda$ for a witness in $V$, including one obtained by direct jet evaluation on just one field. Use Euclidean operator norms and choose $H_1\ge1$ bounding the following on $U$:
$$
B,\ DB,\ p,\ w,\quad Df,\ D^2 f \quad(f=q,p,w).
$$
Explicit choices come from
$$
M_k=\kappa M d^{-2-k}\prod_{j=0}^{k-1}(3j+4),\quad
Q_k=\sum_{i=0}^k {k\choose i} M_i M_{k-i},\quad
P_k=\sum_{i=0}^k{k\choose i} M_i Q_{k-i+1},\quad
W_k=\sum_{i=0}^k{k\choose i} M_i P_{k-i+1}.
$$
Use $M$ through index 4, $Q$ through 4, $P$ through 3 and $W$ through 2. Take the maximum of all entries and 1. Indeed after $j$ directional derivatives the kernel is a homogeneous numerator of degree $j+1$ over $|x-y|^{3+2j}$. Expand the numerator in products of linear factors, dot products and powers of $|x-y|^2$ on unit directions. Differentiating the numerator costs at most $j+1$ in coefficient sum (count a squared norm twice), and differentiating the denominator costs $3+2j$. The other bounds follow by Leibniz. These constants are deliberately conservative.

Let $\xi,\psi$ be $C^1$ near $U$, with $|\xi|\ge m>0$ on $V$ and Lipschitz constant at most $L$ on $U$. Define
$$
E=B\times\xi+\nabla\psi,\qquad D_0=\operatorname{div}\xi,\qquad
F=\max\{|E|,|D_0|,|\xi q|/(2|B|)\},
$$
setting the quotient to zero at zeros of $B$. Here $\xi q$ is a directional derivative, so the quotient in absolute value agrees with the field-strength residual wherever $B\ne0$. For $a$ the radius of $U$, set
$$
r=\min\left\{1,\frac a2,\frac{\lambda}{6H_1^3(1+L/m)}\right\}.
$$
Then at a witness $x\in V$ with $|\mathcal R(x)|\ge\lambda$,
$$
\boxed{\displaystyle
\int_{\operatorname{ball}(x,r)}F\ \ge\ \frac{m\lambda r^5}{1500 H_1^5},
\qquad
\sup_U F\ \ge\ \frac{m\lambda r^2}{2000\pi H_1^5}.}
$$

**Proof.** Put $\eta(y)=315(1-|y-x|^2/r^2)_+^3/(64\pi r^3)$. This has mass one by radial integration and its value, gradient and Hessian have bounds $2r^{-3},12r^{-4},60r^{-5}$ by differentiating. For any compactly supported test $g$ in the interior of $U$ write $J_f(g)=\int g\,\xi f$. The identity
$[\xi,B]=\operatorname{curl} E-BD_0$
and integration by parts give
$$
J_{Pf}(g)=-J_f(Pg)+\int E\cdot(\nabla g\times\nabla f)-\int g D_0 Pf .
$$
The gradient of $\psi$ drops out distributionally. The formula holds for $C^1$ tests by smoothing and applies to $\eta$ and $P\eta$.

Writing $I=\int_{\operatorname{ball}(x,r)} F$, one obtains
$$
|J_q(\eta)|\le4H_1r^{-3}I,\quad
|J_p(\eta)|\le38H_1^2r^{-4}I,\quad
|J_w(\eta)|\le250H_1^3r^{-5}I .
$$
Indeed $|P\eta|\le12H_1r^{-4}$, $|\nabla P\eta|\le72H_1r^{-5}$, $|P^2\eta|\le72H_1^2r^{-5}$. The second bound uses $24+12+2=38$. The third uses the identity twice with coefficients at most $144+72+12+12+2=242$. All supports stay inside the integration ball up to its null boundary.

For $v=\xi(x)/|\xi(x)|$, the adjugate inequality gives
$\max_f|v\cdot\nabla f(x)|\ge\lambda/(3H_1^2)$.
Replacing this pairing by $J_f(\eta)/|\xi(x)|$ costs at most $H_1(1+L/m)r$ by freezing one factor at a time. By choice of $r$ the largest absolute moment is therefore at least $m\lambda/(6H_1^2)$. Combining with the three bounds yields the integral estimate and division by the ball volume yields the supremum estimate. $\square$

A separate useful consequence for the determinant itself is
$|\nabla\mathcal R|\le3H_1^3$ by differentiating its three columns. A spatial mesh of covering radius $\delta$ in $V$ loses at most $3H_1^3\delta$ in estimating the maximum from below. The bound on a ball of radius $r$ around the witness is $|\mathcal R|\ge\lambda/2$. These estimates make no assumption on the location of the witnessing field trajectories relative to $U$ beyond sharing the vacuum component.

## 6. Making the family constant effective

The compactness argument alone does not give a good number. There is a terminating exhaustive search for a positive rational $\lambda$ in the subclass with an additional fixed bound on individual currents. It is a proof of computability, not a recommended large calculation. Use computable positive data and fixed computable $T$ (in particular $2\pi n$). The following details specify how to avoid assuming decidability of equality.

* Enlarge to $N$ possibly degenerate periodic Lipschitz loops on $[0,1]$ with Lipschitz constant $\ell$ and fixed bounded currents. Ignore the original current-length constraint and replace $M$ by $N\ell$ times the individual current bound for this search. Shorter lists can be padded by duplicating a loop at zero current. Parameterize both section paths on $[0,1]$ by $\phi=Tt$. Bound their Lipschitz constants by $T R_{\max}\kappa M/(b_*d^2)$ since the section components are the radial and vertical projections. Include two times in $[0,1]$ witnessing the signed vertical directions.
* Work in closed bounded boxes with these Lipschitz bounds (use rational upper bounds for the enclosing boxes and Lipschitz bounds). These spaces admit effective finite covers of arbitrarily small radius in sup norm. Sample on a grid of spacing $1/k$, round coordinates within $1/k^2$ and interpolate linearly. Grid steps are bounded by the prescribed Lipschitz bound divided by $k$ plus $2/k^2$. Allow a further $1/k^2$ arithmetic slack in the filter. The covering error is at most the Lipschitz bound divided by $k$ plus $1/k^2$. All sequences of centers as $k\to\infty$ thus have subsequences converging to admissible Lipschitz functions in the enclosing boxes. Loop endpoints are identified in the grid.
* Test all constraints as nonnegative violations, including clearance, section bounds, transverse speed, separation, endpoint witnesses ($u_1=0$, signed $u_2\ge s_*$), and the sup norm of the defect in the **integral** equation for each section path. For sections the right side is $T R(B_R,B_z)/B_\phi$. Regularize the reciprocal by $v/\max(v^2,b_*^2)$ and kernels by a smooth cutoff zero below distance $d/2$ and one above $d$. Evaluate the derivatives entering rank by cutting off each differentiated kernel. The constraints force the unregularized expressions on every feasible tuple.
* Each test and the objective $\max_V|\mathcal R|$ is uniformly computable with an effective modulus on the enlarged covers. In particular for a regularized matrix kernel $K$ the change of the line integral under a sup perturbation $\epsilon$ of the loop is at most $\|D K\|_\infty\epsilon$ times the sum of the loop lengths. Split the integrals and integrate the differential of the path difference by parts on a closed loop. Thus no sup estimate of the tangent error is needed. Time integrals and maxima can use mesh bounds from the Lipschitz constants, including the uniform bounds on kernel derivatives. A piecewise polynomial $C^1$ cutoff with explicit derivative bound suffices for these continuity tests.
* For increasing $k$ compute outward intervals over each covering cell with errors tending uniformly to zero by these moduli. Discard any cell with a strictly positive lower bound on a violation. Stop if all remaining cells have strictly positive objective lower bounds, taking the minimum rounded down to a still positive rational. If none remain, the class is empty. Failure to stop would produce a subsequence of surviving centers converging to a tuple with every violation zero and objective zero, impossible by the finite test. An empty class may also terminate with a vacuously valid positive lower bound, so success does not certify existence.

## 7. Stress tests, prior work and remaining questions

* Without a toroidal field floor, scaling a feasible configuration by $t\downarrow0$ leaves the trajectories unchanged but multiplies the determinant by $t^9$ (degrees $2,3,4$). Taking $\psi=0$ and a constant unit generator gives weak errors tending to zero as well. Without a generator normalization the zero pair always works. Collapsing separation can destroy the vertical-direction witnesses in the limit.
* The argument needs neither full field-line recurrence nor a nested surface. It allows the observation ball to be far from the winding. Analytic continuation provides no useful size estimate over such a distance here. There is no assertion that this rules out the error levels needed in a reactor.
* The local source [ExteriorRigidity-illustrated-tagged.tex](../../sources/ExteriorRigidity-illustrated-tagged.tex), especially “What the plane of a field line tells us”, treats a full magnetic torus using plane sections. The finite test instead uses two field segments and their signed vertical crossings. The adjugate and regional estimates in [QSBallScaling](../../PlasmaLean/Theory/Fields/QSBallScaling.lean) motivate the transfer above. The explicit integral estimate here is a separate calculation.
* [Rodríguez, Paul and Bhattacharjee, Measures of quasisymmetry for stellarators](https://arxiv.org/abs/2109.13080), §3, especially (3.3), compares spectral and differential errors. Their triple product and the rank determinant here are different diagnostics. No equivalence to a Boozer spectrum, transport coefficient or effective ripple was invoked.
* [Privat, Robin and Sigalotti, Optimal shape of stellarators for magnetic confinement fusion](https://arxiv.org/abs/2112.05049), §2 and the optimal shape existence argument, concerns a winding surface and surface currents with geometric constraints. Our compactness step tracks support of bounded-length filaments because the exterior vacuum must survive passage to the limit.
* The immediate formalization targets are the signed-crossing test for two planes and the scalar moment-to-integral transfer. A realistic numerical bound should begin on a specified coil family by enclosing the jets at a few test points. Optimizing constants, proving sharpness over coil families, and removing the uniform separation hypothesis remain open. In particular this argument does not rule out a sequence of designs whose number of coils grows without a common exterior corridor.
