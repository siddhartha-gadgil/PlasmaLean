# Smoothing costs and a density test for the heating budget

| Field | Value |
| --- | --- |
| ID | `N-554` |
| Title | Smoothing costs and a density test for the heating budget |
| Kind | Proof and design test |
| Addresses | G-2, G-7, G-8, G-10, Q-43 |
| Depends on | [N-553](circular-sufficient-width.md), [N-551](circular-minimum-width.md), [N-545](circular-charged-pulse.md), N-circular-formal |
| Dependency requirement | The matched launch, fixed radius, sharp electron support and comparison with a local kinetic solution |
| Produces | A uniform sufficient length, a lower inventory correction, a revised edge profile and a local heat budget |
| Difficulty | Research. A thick conducting layer helps support the current and also changes the cost of loading the gas. |
| Status | Compiled Lean theorems with a finite test. No specific winding or physical scattering rates are certified. |
| Lean evidence | [Width.Fixed.absolute_sharp](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdSI.lean), [Virial.margin](../../PlasmaLean/Design/CircularMovingGraphRelMatchedVirialRelative.lean), [Width.gate_eventually](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthGateExterior.lean), [Controlled.fuel_paid](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelPaid.lean) |
| Audit evidence | [Circular audit](../../scripts/check_circular.lean) and [project audit](../../scripts/check_axioms.lean) |
| Last updated | 31 December 2026 |

## The new edge profile

In this revision the [momentum scale](../../PlasmaLean/Design/CircularMovingGraphRelMatchedCooling.lean) in the actual preparation is
\[
 \lambda(\theta)=\bigl(1-\tfrac{1}{30}\chi(\theta)\log\theta\bigr)^{-6},
 \qquad 0<\theta\le1.
\]
Here \(\theta\) is the mollified fraction of the outer region \(O\). The smooth switch is one up to \(1/4\) and zero from \(1/2\) on. At zero fraction there are no particles. The division by 30 is a choice of launch distribution. The reaction law and angular scattering rate are unchanged.

Using \(\log(1+x)\le x\) gives the [pointwise bounds](../../PlasmaLean/Design/CircularMovingGraphRelMatchedCoolingCap.lean)
\[
 \theta/\lambda^5\le 1,\qquad
 (\theta/\lambda^2)^5\le\theta^3 .
\]
The first controls a weight entering the bounds on the phase density. The second limits the increase of particle density due to cooling. The [stronger threshold estimate](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthGateScale.lean) gives \(\theta/\lambda^2\le 0.6\) on \(\theta\le 0.6\). In particular these bounds are independent of how small the fraction becomes. [N-552](circular-magnetic-energy.md) and [N-553](circular-sufficient-width.md) describe the old and comparison profiles at their respective revisions.

## Supporting the sheet currents

Let \(r=w/\Lambda\) be the relative smoothing radius. The sharp launch has a [sufficient physical radius](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdSI.lean) of **85.3 mm** at vacuum permittivity for all sufficiently small \(r>0\). The numerical constant is independent of the jump bound. The interval of admitted relative radii can depend on the geometry, traces and correction. The earlier bound proportional to the jump remains useful when the jump is small.

The [current test](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdModulus.lean) bounds \(r\lambda |J_r|/\sigma_r\) wherever the trial pressure is positive, with \(\sigma_r\) the trial pressure. A large jump increases the local trial pressure quadratically. Controlling this term while comparing normal averages gives the bound \(9.54\) under the stated patch conditions. At a fixed non-asymptotic radius, [a separate sufficient test](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastColdTwenty.lean) for 2 mm at 20 m requires this quotient to be at most \(0.223\), relative stress constant at most \(78.125\), and admission of \(r=10^{-4}\) by the family. The 85.3 mm estimate alone does not establish any of these three tests.

## Inventory price of the same layer

Write \(P\) for the pressure including the one-third trace correction, \(V\) for the nominal weighted volume (weights 1 and 0.9), and \(D_B=\|B_{\rm self}\|_2^2-\|B_{\rm self}*\phi_r\|_2^2\). Integrating the divergence-free stress difference against the position vector gives the [exact identity](../../PlasmaLean/Design/CircularMovingGraphRelMatchedVirialGain.lean)
\[
 \int P=32V+D_B/6 .
\]
The winding field cancels in this calculation. The essential point is the [orthogonality of the smoothing difference to the coil field](../../PlasmaLean/Design/CircularMovingGraphRelMatchedVirialWinding.lean), obtained by averaging the harmonic kernel at each winding source. The self-field has finite energy. The [strict inequality](../../PlasmaLean/Design/CircularMovingGraphRelMatchedVirialStrict.lean) \(D_B>0\) follows from the equality case of the averaging inequality and the nonzero sheet current.

The [number bounds](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthCooling.lean) sandwich the electron count density \(n\) between \(P/(32\lambda)\) and \(P/(32\lambda^2)\). Thus
\[
 N=\int n=V+D_B/192+\int(n-P/32).
\]
With \(R_b\) the launch family's enclosing radius in reference units, [the last term](../../PlasmaLean/Design/CircularMovingGraphRelMatchedVirialRelative.lean) is at least \(r|O|/(8r+1050R_b)\). On \(0\le\theta\le1/4\) the excess is at least \(0.14\theta\). To see how much of this layer must be present, integrate the divergence of \(x\psi(\theta)\) with \(\psi(0)=0\) and \(\psi'(\theta)=96\theta(1-4\theta)_+\). The function reaches one at \(1/4\), so the derivative term is supported where the excess estimate applies. The [physical count](../../PlasmaLean/Design/CircularMovingGraphRelMatchedVirialSI.lean) strictly exceeds the nominal count times \(1+r/(8r+1050R_b)\). The lower bound increases with \(r\) at fixed \(R_b\). This argument leaves the monotonicity of the actual count open.

## The exterior and heating

Suppose \(O\) has interior and exterior tangent balls of radius \(R_t\). For \(200r\le R_t\) and at points outside \(O\), [the outer gas fraction is at most 0.6](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthTangent.lean). Moving the centre by at most \(r/200\) into an exterior ball lets us pair opposite mollifier samples so that at most one belongs to \(O\). The change of fraction costs at most \((20/r)(r/200)\).

If the two fronts are separated at scale \(2r\), at most one pressure correction contributes. Suppose the squared jump extensions on the respective \(2r\) neighbourhoods are bounded by 6.4 on the inner face and 5.9 on the outer. The [trial pressure](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthGatePressure.lean) is at most \(32\theta\) everywhere and \(31.75\theta\) outside \(O\). With stress constant \(M\) satisfying \(Mr\le1/128\), the [launch count test](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthGateCount.lean) gives \(n_e\le0.6\) outside and each fuel density at most \(N_f/2\) globally, with \(N_f=129/128\). [Strict bounds on the two faces](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalWidthGateExterior.lean) imply the result for all sufficiently small relative radii. These particular jump bounds are sufficient hypotheses.

In a measurable region \(A\) with launch density \(n_e\le0.6\), the local radial comparison [stays frozen](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeLimit.lean). For the actual coupled pulse, take any finite measurable window \(D\) in the expanded region. Under the control and cap conditions, [instantaneous rates](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeRate.lean) for events and modelled alpha deposition are bounded by \(C\min(t,\eta)\sqrt{|D|}\) and their time integrals by \(Ct\min(t,\eta)\sqrt{|D|}\), provided every charged angular coefficient is at least \(H/\eta^2\). This does not force zero transport in the coupled pulse.

The [heating reserve test](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelPaid.lean) replaces the earlier collar cost by
\[
 (N_f/4)^2\bigl(270.4 |(W\cap O)\setminus A|+
                     2636.4 |(W\setminus O)\setminus A|\bigr)
\]
in reference volume units. Here \(W\) is the correction region and both launch fuel counts are at most \(N_f/2\). The corresponding radial fuel counts are [nonincreasing](../../PlasmaLean/Design/CircularMovingGraphRelResolvedWallPhysicalFastFreezeFuelDecay.lean). For \(A=O^c\) the exterior volume disappears from the leading cost. The strict reserve margin still has to absorb the finite-rate error and the yield condition still uses the full electron inventory. This estimate concerns energy from fusion products in the specified model. Angular scattering by itself preserves kinetic energy.
