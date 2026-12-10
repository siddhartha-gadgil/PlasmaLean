# A local Maxwell exclusion for the exact decoded field

**Any positive duration suffices.** There is no regular-current Maxwell history whose time-averaged magnetic field equals the literal two-sheet equilibrium on a neighborhood of either nonzero sheet, with finite electric energy at both endpoints. This result needs no particle trace, isotropic pressure, collision or orbit model, or pointwise-in-time current bound. It also excludes a history holding that field fixed throughout the pulse.

## Proof on one patch

Let \(U\) be a relatively compact interior patch crossing one stationary \(C^1\) interface \(\Sigma\), with no other sheet. The one-sided \(C^1\) fields \(B_0^\pm\) have classical curl locally integrable up to the interface and nonzero tangential jump there on a set of positive surface area. With \(n\) pointing from minus to plus,

\[
 \mu_0^{-1}\operatorname{curl} B_0
 =j_{\rm bulk}\,dx+K\,dS_\Sigma,\qquad K=\mu_0^{-1}n\times(B_0^+-B_0^-).
\]

This is distributional integration by parts on both sides, independent of the assigned value on the surface. Here \(j_{\rm bulk}=0\) for the harmonic pressure plateaux. In the straight reference the axial guide changes by magnitude \(B_*\) at each interface, so each has an azimuthal current component of magnitude \(B_*/\mu_0\). The small continuation keeps a nonzero jump, also directly implied at the outer interface by positive pressure and the static total-pressure law. Opposite toroidal currents on separate sheets cannot cancel on this patch. [Equilibrium parameters](eccentric-response.md), [electromagnetic jump conditions](https://doi.org/10.1016/j.aop.2011.09.005).

Suppose \(T>0\), \(B\in L^1_{\rm loc}(U\times[0,T])\), \(j\in L^1_{\rm loc}\) in space and time up to the endpoints, and \(E(0),E(T)\in L^2_{\rm loc}(U)\). Require the endpoint values to be genuine weak time traces in the integrated Ampère–Maxwell law. For ordinary kinetic densities \(f_s\), finite local space–time integrals of particle number and uncentered kinetic energy imply the required absolute current integrability by Cauchy–Schwarz. Singular charged populations supported on \(\Sigma\) are a different hypothesis, even if their total mass is finite. Write \(\bar B=T^{-1}\int_0^T B(t)\,dt\). Testing Ampère–Maxwell on \(U\) gives the vector distribution identity

\[
 \frac{T}{\mu_0}\operatorname{curl}\bar B
       =\int_0^T j(t)\,dt+\epsilon_0\big(E(T)-E(0)\big).
\]

The right side is an \(L^1_{\rm loc}\) density. If \(\bar B=B_0\) almost everywhere on \(U\), the left side contains the nonzero singular measure \(TK\,dS_\Sigma\). Uniqueness of the Lebesgue decomposition is the contradiction. In fact locally \(L^1\) endpoint electric fields suffice. Equivalently, if \(B(t)=B_0\) throughout the interval and \(E\) is only locally integrable in open spacetime, test against an interior smooth time function of integral one. The displacement term is then the ordinary density \(-\epsilon_0\int E(t)\psi'(t)\,dt\), with no endpoint assumption.

**A check with data tolerances.** For a smooth sheet patch with continuous nonzero \(K\), choose tests \(X_\ell\) supported in a tube of width \(\ell\), with common tangential value giving \(\int_\Sigma K\cdot X_\ell=S>0\). A smooth normal cutoff gives \(\|X_\ell\|_1\le c_1\ell,\ \|X_\ell\|_2\le c_2\sqrt\ell,\ \|\operatorname{curl}X_\ell\|_2\le c_3/\sqrt\ell\), for all sufficiently small \(\ell\). If the time-averaged current magnitude has pointwise bound \(J_*\) in the patch, then

\[
 \|\bar B-B_0\|_{L^2(U)}
 \ \ge\ \frac{\mu_0\sqrt\ell}{c_3}
 \left[S-c_1J_*\ell-
 \frac{\epsilon_0 c_2}{T}\|E(T)-E(0)\|_{L^2(U)}\sqrt\ell\right]_+ .
\]

This version uses \(j_{\rm bulk}=0\). It gives a strictly positive field-error floor for fixed finite budgets by choosing \(\ell\) small enough. If only ordinary finite moments are available the exact exclusion still holds, with no uniform numerical error floor over histories that can concentrate their currents arbitrarily. Changing the field during the pulse but matching its endpoints alone need not match its time average. Motion of a sheet can also spread its time-averaged surface measure.

## Which project predicate is contradicted?

The [stellarator plan](../../implementation-plan.md) and [model contract](../../formalization/00-model-contracts.md) require common field, equilibrium and surface witnesses. The checked definition in [FinitePulse.lean](../../../PlasmaLean/Theory/Contract/FinitePulse.lean) makes its quantifiers explicit in \(\texttt{robust_withFinitePulse_iff}\): at each admissible operating input there must exist a single equilibrium \(e\) and history \(h\) satisfying the equilibrium and stability predicates for \(e\), the supplied relation \(\texttt{realizes}(d,\theta,e,h)\), the kinetic flux relation for \(e,h\), the performance ledger, and the component conditions for \(e\).

* If the decoder identifies \(e\)'s actual field with \(B_0\), and its physical realization requires Maxwell's law with ordinary total currents on the material-free patch, finite endpoint electric energy and this same fixed field (or same time average), then **no \(h\) realizes this \(e\)**. This excludes the exact candidate for that operational claim regardless of any favorable transport ledger or thermal target. A history on a smoothed field cannot be combined with ideal stability and winding proved only on \(B_0\) to prove an exact same-field claim.
* \(\texttt{FinitePulsePerformance}\) constrains profiles, particle and energy budgets, machine limits and the chosen output goal. It has no field argument. \(\texttt{PulseKinetics.Matches}\) uses the supplied radial field law and allowable fluxes. The bridge accepts the parameter \(\texttt{realizes}\); it does not impose a universal kinetic Maxwell source equation in Lean. A documented reduced MHD/transport model can instead include the current sheet as an ideal source and compute a conditional performance result. Physical adequacy of that idealization needs a carrier/layer or model-error estimate. The project explicitly allows supplied transport closures. The kinetic/coil brief's self-consistent finite-horizon design is recorded as a proposed stronger goal. [Adopted checklist and proposed extension](../../goals/README.md).
* A separately stipulated globally continuous, \(C^1\), or \(C^2\) magnetic field on an open region crossing \(\Sigma\) excludes \(B_0\) already. The generic formal interfaces impose different regional conditions. \(\texttt{VacuumField}\) is \(C^2\) on its named open vacuum region. \(\texttt{MeetsBand}\) asks for an open \(C^2\) field region containing all relevant partial orbits from the covered births. Such a region can lie strictly inside the core. The C1 circulation uses field continuity on the selected loop, and the \(C^2\) embedding condition concerns the torus parametrization. Thus smooth core diagnostics and a distributional MHD transmission equilibrium can coexist with the exact Maxwell exclusion across the internal sheet. [Vacuum.lean](../../../PlasmaLean/Kernel/Vacuum.lean), [BandSpec.lean](../../../PlasmaLean/Theory/Contract/BandSpec.lean), [StellaratorContract.lean](../../../PlasmaLean/Theory/Contract/StellaratorContract.lean).

Finally the bridge's existential \(e\) can range over several fields on one wall. Excluding the sharp witness rules out a whole design only if the decoder or another theorem forces *every* allowed witness at some operating input to have the obstructing jump. A smooth current-carrying equilibrium, a controlled regularization with transferred performance bounds, or another field on the same wall is a separate existence problem.
