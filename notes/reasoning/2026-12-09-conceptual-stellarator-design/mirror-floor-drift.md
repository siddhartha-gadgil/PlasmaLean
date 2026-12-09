# Following the well floor gives a deterministic bounce count

The whole-device [Maxwellian bound](thermal-scaling.md) gives a cohort of probability at least \(c\epsilon^5\). The drift of a different scalar, the minimum of strength along the local frozen field line, controls the **number of reversals for every birth in that cohort**. This gives a direct answer to the difficulty that a positive energy margin alone permits very long intervals between reversals.

Use a length unit \(\ell\), field unit \(B_*>0\), species thermal energy \(\mathcal T_s>0\) and velocity unit \(v_s=\sqrt{\mathcal T_s/m_s}\). Put \(\rho_s=m_sv_s/(|q_s|B_*)\), \(\delta_g=\rho_s/\ell\), and use units \(\ell/v_s\) for time and \(\mathcal T_s/B_*\) for moment. In the proof all variables are dimensionless, \(S=|B|/B_*\), and \(b\) is the unit field. Keep \(\mu\) between fixed positive constants.

**Claim.** There are constants \(c,C>0\) such that every specified birth completes \(k\) negative excursions and returns to positive parallel velocity by dimensional time \(Ck\ell/(\epsilon v_s)\) whenever \(k\delta_g\epsilon\le c\), \(k\ge1\). Its change in distance to the geometric circular axis over this horizon is at most \(Ck(\ell\epsilon^3+\rho_s\epsilon^2)\). The construction takes \(N\) sufficiently large after fixing \(\epsilon\). For longer horizons, the all-time spatial barrier and the [population bound for any bounce count](bounce-count.md) still apply.

**The floor is an approximate integral.** In the compact cap of the strength well let \(G=b\cdot\nabla S\). The estimates already established give
\[
 |\nabla S|\le C\epsilon^3,\quad |\nabla G|\le C\epsilon^2,\quad
 c\epsilon^2\le b\cdot\nabla G\le C\epsilon^2.
\]
For each spatial point of the cap follow the frozen line in both directions to the boundary of the larger trapping ball. The axial component of \(b\) gives an arclength \(O(\epsilon)\) in each direction. The boundary strength exceeds the cap height, so there is a unique interior minimum on this arc. Define \(F(X)\) as the strength there. The hitting surface is \(G=0\). The implicit derivative of its hitting time is bounded by \(C\): the numerator is bounded by \(C\epsilon^2\) times the bounded finite-arclength flow derivative and the denominator is at least \(c\epsilon^2\). This works on a neighborhood of the compact cap with strict boundary clearance. Thus \(b\cdot\nabla F=0\) and \(|\nabla F|\le C\epsilon^3\). Integrating the two-sided curvature bound from the minimum gives
\[
 cG^2/\epsilon^2\ \le\ S-F\ \le\ CG^2/\epsilon^2 .
\]
In vacuum the Littlejohn velocity orthogonal to \(b\) is bounded by \(C\delta_g\epsilon^3\) on the cap. Hence \(|\dot F|\le C\delta_g\epsilon^6\). The scalar \(h=S+v^2/(2\mu)\) is constant, and at birth \(h-F\ge c\epsilon^4\) since \(v\ge v_1\epsilon^2\). Up to time \(Lk/\epsilon\), with \(L\) a fixed large constant, the loss in this clearance is at most \(CLk\delta_g\epsilon^5\).

**A rotating pair of observables.** In time \(\tau=\epsilon t\) set \(V=v/\epsilon^2,\ Y=G/\epsilon^3\). Uniformly on the cap,
\[
 V'=-\mu Y,\qquad Y'=a(\tau)V+R(\tau),\quad
 0<c\le a=(b\cdot\nabla G)/\epsilon^2\le C,\quad |R|\le C\delta_g\epsilon .
\]
Here the last estimate uses \(\nabla G\) on the transverse drift. The preceding clearance and the upper bound on \(S-F\) give \(V^2+Y^2\ge c'\) over the required interval when \(k\delta_g\epsilon\) is sufficiently small. The argument of \(V+iY\) then has derivative at least \(\min(c,\inf\mu)-C\delta_g\epsilon/\sqrt{c'}>0\) with a fixed margin. Choose \(L\) long enough for \(k+1\) phase turns in time \(Lk\). Each zero of \(V\) is transverse since \(Y\ne0\) there. The sign changes give the claimed complete bounce cycles. This estimate improves the exponential smallness condition from the elementary oscillator proof.

**Physical excursion.** In the unbent trap the transverse component of the unit field in meridian coordinates is \(O(\epsilon r)=O(\epsilon^2)\) by the harmonic expansion on the \(O(\epsilon)\) ball. Choose the Neumann error after bending smaller than that scale. Since \(v=O(\epsilon^2)\), the parallel velocity contributes at most \(Cv_s\epsilon^4\) to the meridian speed. The perpendicular drift contributes at most \(Cv_s\delta_g\epsilon^3\). In the circular bending coordinates \((R-N\ell,Z)\), the norm of the coordinate velocity is precisely the magnitude of the meridian projection. Integration bounds the change in these coordinates, and hence in their Euclidean norm, by the asserted expression. At the probabilistic horizon \(Ck\ell/(\eta\epsilon v_s)\) the bound has the additional factor \(1/\eta\) and holds for the excursion of every admitted orbit. The straight-axis linear bounce period at the well bottom is \(4\pi\ell/(\epsilon\sqrt{\mu_{\rm phys}B_*/m_s})\). The gyro-radius and the radial width of a bounce orbit are different physical quantities. A numerical comparison with a design tolerance needs the field scale, length scale, species and effective constants. [Field and Hessian](helical-mirror-transfer.md)

The [standalone Lean clock lemmas](lean/MirrorClock.lean) prove scalar derivative-to-clearance transfer, a forced-oscillator angular-speed inequality and crossing of prescribed levels for a supplied angle lift. The field and guiding-centre estimates that supply their hypotheses remain informal.
