# A kinetic-energy floor requires a measured wall-force moment over a finite pulse

| Field | Value |
| --- | --- |
| ID | N-246 |
| Title | A finite-pulse virial test using total stress and measured cut flux |
| Kind | Proof and partial formalization |
| Addresses | G-2, G-4, G-8, Q-22 |
| Depends on | N-221, N-228, N-242 |
| Dependency requirement | Both local balances hold for the supplied history including all represented species, fields, sources and surface fluxes |
| Produces | A signed wall-load lower bound and rejection horizon for a sealed pulse, and a measured-flow correction for an open pulse |
| Difficulty | Moderate. The endpoint storage estimate and flux normalization determine which measurement can reject a pulse. |
| Status | Time integral, wall inequality, storage and Hilbert-space identities verified in Lean; physical reduction proved below |
| Lean evidence | PlasmaLean.Design.FinitePulseVirial |
| Audit evidence | Individual module checked with warnings as errors and standard axioms |
| Last updated | 2026-12-10, initial derivation and formalization |

Consider a fixed smooth Euclidean solid torus \(D\) with outward normal \(n\). Choose a laboratory origin \(o\), \(X=x-o\), \(F=|X|^2/2\), and \(h=\sup_D F-\inf_D F\) in m². Write \(T>0\) for pulse duration in seconds and \(\langle z\rangle_w=(4/T^2)\int_0^T\min(t,T-t)z(t)\,dt\). For a sealed pulse with stored total energy bounded by \(E_*\) joules, sustaining \(W_{\rm kin}\ge W_{\min}\) joules throughout requires

\[
  \boxed{\quad \langle\mathcal R\rangle_w
       \ \ge\ W_{\min}-\frac{8E_*h}{c^2T^2} .\quad}                  \tag{1}
\]

Here \(\mathcal R\) is the *signed moment of the excess traction from the inside*, in N·m or joules. If its measured weighted average is bounded by \(R_{\max}<W_{\min}\), the history is impossible when \(T^2>8E_*h/[c^2(W_{\min}-R_{\max})]\). Both sides refer to the same interval, control volume and origin. For a round torus of major radius \(R\) and minor radius \(a<R\), choosing the origin at its centre gives \(h=2Ra\). For a shaped torus use extrema of the actual distances to the chosen origin.

## The reference flux and the measured load

Assume \(B\cdot n=0\) initially and \(n\times E=0\) on the stationary perfectly conducting boundary. Faraday's law preserves the zero normal field and the flux \(\Phi\) through a fixed oriented meridional cut, whose boundary lies on the conductor. Normalize the tangent, divergence-free, curl-free filled vacuum field \(H_\Phi\) by that **actual cut flux in webers**. Sources of the guide lie outside \(D\). At every time,
\[
 \int_D (B-H_\Phi)\cdot H_\Phi\,dx=0,\qquad
 \int_D(|B|^2-|H_\Phi|^2)\,dx=\|B-H_\Phi\|_2^2.
\]
Indeed \(H_\Phi\) has a potential after cutting. In Green's formula the physical wall term vanishes and the constant potential jump multiplies the difference of cut fluxes. This works even when the design's nominal vacuum guide has a different circulation. A changing cut flux or nonzero wall-normal field requires a different comparison or retention of the cross term. [Static cut-flux and traction calculation](../reasoning/2026-12-10-shaped-wall-equilibrium/wall-stress-virial.md)

Use the momentum-flux convention \(\partial_t g+\operatorname{div}\Pi=f_{\rm ext}\). With mechanical momentum \(p\), particle velocity \(v\) and distributions \(f_s(x,p)\), the total tensor is
\[
\Pi=\sum_s\int p\otimes v\, f_s\,dp+
 \frac{\epsilon_0}{2}|E|^2I-\epsilon_0 E\otimes E
 +\frac{|B|^2}{2\mu_0}I-\frac{B\otimes B}{\mu_0}.
\]
Add separately represented radiation momentum flux once. Write \(\Pi_H\) for the tensor with only \(B=H_\Phi\) present. The observed moment and excess bulk trace are
\[
 {\cal R}(t)=\int_{\partial D} X\cdot(\Pi-\Pi_H)n\,dA,\qquad
 K(t)=\int_D\operatorname{tr}(\Pi-\Pi_H)\,dx .
\]
On a reflecting, perfectly conducting wall, \(\Pi n\) is the traction delivered from the modeled interior. The baseline traction is \(|H_\Phi|^2 n/(2\mu_0)\). On a ring torus about its centre \(X\cdot n\) changes sign. Comparable data consist of spatially resolved traction or a calibrated integral with these vector weights. A net force loses its spatial moment. A support or strain gauge can also include exterior Maxwell stress, other structural forces, inertia and transmission through adjoining structures; these require subtraction or calibration to infer inside traction. Perfect specular reflection transfers normal momentum with zero kinetic heat. A heat limit alone supplies no \(R_{\max}\).

The flux identity gives
\[
 K=\sum_s\iint p\cdot v\, f_s\,dp\,dx+
       \frac{\epsilon_0}{2}\|E\|_2^2+\frac{\|B-H_\Phi\|_2^2}{2\mu_0}.
\]
For massive particles with \(\gamma\ge1\), \(p\cdot v=mc^2(\gamma-\gamma^{-1})\ge mc^2(\gamma-1)\). Hence \(K\ge W_{\rm kin}\) for anisotropic populations and populations with flow. Independently transported photons contribute their nonnegative energy to this trace. A thermal floor suffices when it bounds below the kinetic energy of the same population in the specified frame.

## The finite-time storage term

Let \(u\ge0\) be total energy density including particle rest energies, \(S\) energy flux and \(g=S/c^2\) total momentum density. The particle flux identity follows from \((\gamma mc^2)v=c^2p\); the field identity follows from the Poynting flux. Let \(G=F-(\sup_D F+\inf_D F)/2\), \(I=c^{-2}\int_D Gu\,dx\) and \(M=\int_D X\cdot g\,dx\), in kg·m² and kg·m²/s. In a sealed, source-free pulse all represented matter reflects without energy exchange, no radiation escapes, and normal Poynting flux vanishes. The two local balances give \(I'=M\) and \(M'=K-\mathcal R\). The reference has divergence-free stress. The local energy identity and normal traces must be justified for the solution; a weak global energy inequality alone does not give the two moment equations. [Rein, §2, equations (2.1)–(2.3) and Proposition 1](https://archive.intlpress.com/site/pub/files/_fulltext/journals/cms/2004/0002/0002/CMS-2004-0002-0002-a001.pdf#page=3)

Integration by parts on each half of the pulse gives
\[
 \int_0^T w(K-\mathcal R)\,dt=I(T)-2I(T/2)+I(0),\qquad w=\min(t,T-t).
\]
Since \(|I|\le E_*h/(2c^2)\), the right side is at most \(2E_*h/c^2\). Division by \(T^2/4\) proves (1) without endpoint momentum assumptions. The storage bound includes the rest energy of all matter in the control volume. Substituting only thermal energy would give an unsupported stronger exclusion. At uniform isotropic pressure and unchanged guide the wall contributes \(p\int X\cdot n\,dA=3p|D|\), equal to the particle stress trace. This checks the sign and the vacuum subtraction.

## Burning fuel, escaping products and external sources

For an energy source \(s_u\) in W/m³ and external momentum supply \(f_{\rm ext}\) in N/m³, define
\[
 D_u=c^{-2}\left[\int_D Gs_u\,dx-\int_{\partial D}G\,S\cdot n\,dA\right],
 \qquad J=\int_D X\cdot f_{\rm ext}\,dx.
\]
With the same magnetic flux condition, \(I'=M+D_u,\ M'=K-\mathcal R+J\). The exact open-pulse identity is
\[
 \int_0^T w(K-\mathcal R+J)\,dt
 = I(T)-2I(T/2)+I(0)+\int_0^{T/2}D_u\,dt-\int_{T/2}^T D_u\,dt .
\]
The two half-pulse energy-flow measurements have opposite signs. If only unsigned limits are available, set \(\mathcal E_{\rm through}=\int_0^T[\int_D |s_u|\,dx+\int_{\partial D}|S\cdot n|\,dA]\,dt\) in joules. A conservative version of (1) subtracts \(2h\mathcal E_{\rm through}/(c^2T^2)+\langle|J|\rangle_w\) from its right side, with \(E_*\ge\sup_t\int_Du\). At a port or permeable material, \(\mathcal R\) includes *all* outward momentum flux crossing the control surface. Load actually deposited on that material requires separate accounting of incident, reflected and transmitted momentum.

For D–T burning include the incoming and outgoing four-momenta. The decrease in nuclear rest energy funds the outgoing kinetic energy. When deuterons, tritons, alphas and neutrons are represented and collisions conserve four-momentum locally, the reaction contributes zero net \(s_u,f_{\rm ext}\). Record each departing neutron's total energy and momentum at crossing, including its rest energy in \(S\cdot n\). Subsequent transport determines what a blanket absorbs. If neutrons are eliminated at birth, their omitted four-momentum instead enters as a signed volume sink; charges at both birth and crossing would count the same loss twice. Electrical gain and deposited neutron heating depend on their own released-energy ledgers. Counting rest energy in the control-volume balance gives it no credit as recoverable fusion output. Injection, extraction, secondary emission and external heating must enter under the chosen representation. Perfect electrical conduction places no reflection condition on neutrons.

## Compiled scope

In namespace PlasmaLean.Design.FinitePulseVirial, **tent_momentum** proves the open signed integral identity from differentiable scalar moments. **sealed_wall_floor** derives (1) in the form \(W_{\min}-16R/T^2\le\langle\mathcal R\rangle_w\) for a supplied \(|I|\le R\). **moment_cap** derives the storage bound from the actual positive energy integral, and **excludes_long_pulse** combines it in SI normalization with the measured upper limit and duration. **magnetic_trace_excess** and **particle_trace_floor** establish the magnetic and kinetic algebra. The cut-domain Green formula, reduction of the PDE to the moments, traces and experimental loads remain physical and geometric inputs. A violation rejects the specified common energy and load history. Field-line transform, thermal transport, MHD stability and equilibrium existence retain independent requirements. [Lean source](../../PlasmaLean/Design/FinitePulseVirial.lean) · [Operational criteria](../formalization/00-model-contracts.md)
