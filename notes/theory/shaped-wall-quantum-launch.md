# Finite particle count and quantum localization of the hot launch

| Field | Value |
|---|---|
| ID | N-271 |
| Kind | Candidate-specific finite-inventory and one-body kinetic-energy obstructions |
| Addresses | G-2, G-7, G-8, Q-39 |
| Depends on | N-258, N-265, N-267 |
| Dependency requirement | The N-265 amplitude and repeat bounds, physical dilation and nominal N-258 initial electron kinetic-energy inventory |
| Produces | Minimum major radius for one certain nominal pair, leakage-tolerant electron-energy rejection and a separate hard-wall comparison |
| Status | Lean proves the scalar Fourier-window integral inequality, the overlap bound, the clipped-moment energy floor, and the deterministic and probabilistic fuel-count consequences. The partial Fourier and magnetic-operator identifications for the physical state are manuscript arguments. |
| Last updated | 10 December 2026 |

At major radius \(R\le10\) m, the explicitly certified small-amplitude N-265 wall contains **less than 0.00081 nominal D–T pairs**. Even a normalized one-electron state encounters a separate obstruction. In the full-space magnetic square-root kinetic model its mean orbital energy exceeds **26 keV if 88% is in the vessel**, and **140 keV if 99% is in the vessel**. A truncated second-moment estimate already excludes the nominal electron energy below 23.5 keV when at least **82.11%** is inside. These tests apply before the first reaction and before choosing any material accommodation coefficient. [N-265 wall geometry](shaped-wall-electrostatic-sheath.md) · [N-267 classical reflection model](shaped-wall-compact-fuel-gain.md) · [Lean integral and constants](../../PlasmaLean/Design/QuantumSlabLaunch.lean)

## How many nuclei fit at the declared density?

Use the N-265 branch \(\epsilon\le2^{-41}\), \(N=\lceil2^{-37}\epsilon^{-2}\rceil\ge2^{45}\). In physical coordinates every wall point is within \(a=1.00034R/N\) of the central circle, hence \(|z|\le a\) throughout the filled vessel. The volume of the entire enclosing round torus is \(2\pi^2 R a^2\), including every repeated cell. At \(R=10\) m the upper radius is \(2.84314\times10^{-13}\) m and each initial fuel's integrated density at \(n_0=5\times10^{19}\,{\rm m}^{-3}\) is under \(7.98\times10^{-4}\). Integer particle counts obeying this cap are zero. Conversely, even one deterministic D and one T under the same volume-average density cap require

\[
 R\ge \left(\frac{N^2}{2\pi^2 (1.00034)^2n_0}\right)^{1/3}.
\]

At the repeat floor this exceeds 107.8 m. For the hard count cap at 10 m, \(N_T(0)=0\); one triton consumed per event with no later supplies implies **zero reactions by every finite horizon**. For an ensemble with a nominal **mean** inventory, the probability of having both fuels in one realization is at most the smaller mean count, by Markov's inequality, without independence. With no inflow, the same bound applies to the probability of even one primary reaction over an arbitrarily long campaign. Allowing all survivors to burn and 18.4 MeV per event caps the *expected* all-product nuclear energy by \(2.36\times10^{-15}\) J. Synchronized rare D–T injections can respect the means while changing the two-particle joint law. Using a product of spatially averaged densities for their reaction rate would require its own justification. A deterministic continuum density and a count expectation thus have well-defined, different interpretations. Lean proves the hard-count conclusion for every finite horizon and the mean-count conclusion for the event of a reaction at any time during the campaign. More generally, the probability of reaching a target of $k$ events times $k$ is bounded by the expected supply of either necessary fuel. This permits observation at a random stopping time. The count bound has no quantum assumption.

## Localized one-body states and a measured momentum distribution

Let \(\Gamma\) be any positive trace-one density matrix of a tagged particle on full-space \(L^2(\mathbb R^3)\), with a finite spin multiplicity allowed. A normalized one-body marginal of a many-body state works as well. In a regular electromagnetic gauge with \(A_z=0\) the vertical kinetic momentum is \(p_z=-i\hbar\partial_z\). For a regular full-space potential such a gauge is obtained by subtracting the gradient of \(\int_0^z A_z(x,y,u)\,du\) and transforming the state by the corresponding phase. This needs a valid extension of the fields and a compatible operator domain. Let \(S\) be position projection onto \([-a,a]\) in \(z\), and let \(Q_P\) be the projection onto \([-P,P]\) in vertical momentum. In the partial Fourier transform normalized by \((2\pi\hbar)^{-1/2}\), the **one-dimensional** operator \(Q_PS\) has integral kernel of constant modulus \((2\pi\hbar)^{-1/2}\) on the two intervals, when represented from position to momentum. Its operator norm is bounded by its Hilbert–Schmidt norm. The transverse identity leaves that norm bound unchanged, although the full three-dimensional operator is not Hilbert–Schmidt. Consequently

\[
 \|Q_PS\|^2\le \frac{(2a)(2P)}{2\pi\hbar}=\frac P{P_0},
 \qquad P_0=\frac{\pi\hbar}{2a}.
\]

If \({\rm Tr}[(1-S)\Gamma]\le r^2\), the Hilbert–Schmidt triangle inequality applied to \(Q_P\Gamma^{1/2}\) gives

\[
 {\rm Tr}(Q_P\Gamma)^{1/2}
 =\|Q_P\Gamma^{1/2}\|_{\rm HS}
 \le \|Q_PS\|\,\|\Gamma^{1/2}\|_{\rm HS}
       +\|(1-S)\Gamma^{1/2}\|_{\rm HS}
 \le\sqrt{P/P_0}+r .
\]

A lower probability of occupying the actual vessel implies the same lower probability of occupying its enclosing slab. The argument allows mixed states, correlated guiding centres, arbitrary transverse spread and leakage outside the wall. The relevant energy is the mean of the *whole normalized particle state*. An energy measured solely conditional on finding the particle inside cannot constrain an unmeasured external energy stock. The Lean theorem `window_probability_of_overlap` derives the squared probability estimate from the two operator norms for a normalized state, including a purified mixture. The projection estimate is the continuous time/band limiting argument of Donoho and Stark in the physical momentum convention. [Donoho and Stark, 1989, Theorem 2 and projection estimates](https://doi.org/10.1137/0149053)

Set \(X=|p_z|/P_0\) with its Born probability law, \(b=1-r\). For \(0\le r\le1\), layer cake and the substitution \(x=t^2\) give

\[
 \mathbb E X\ \ge\int_0^{b^2}[1-(\sqrt x+r)^2]\,dx
 =2\int_0^b t[1-(t+r)^2]\,dt
 =\frac{(1-r)^3(3+r)}6=:w(r).
\]

In Lean, \(\min(X,b^2)\) is an integrable clipped observable; Mathlib's real-measure layer-cake identity and complement probabilities yield the bound, including atomic momentum distributions. An infinite mean only strengthens the inequality. The Lean theorem `fourier_interval_sq` treats the normalized complex Fourier kernel on the two actual intervals, with squared coefficient $(2a)(2P)/(2\pi\hbar)$. Identifying it with the spectral projection on the physical state, including its transverse factors and operator domain, is a manuscript step.

## From kinetic momentum to energy

Take the **spectral square root of the magnetic Laplacian**, with \(M=mc^2\), \(\Pi=-i\hbar\nabla-qA\) and \(K_A=(M^2+c^2\Pi^2)^{1/2}-M\). In the stated gauge the positive quadratic form for the sum of squares majorizes that of \(p_z^2\). Operator monotonicity of the square root for nonnegative selfadjoint operators in form order therefore gives \(K_A\ge\sqrt{M^2+c^2p_z^2}-M\). One proof of this monotonicity integrates the resolvent-order formula for the square root. Scalar convexity of \(s\mapsto\sqrt{M^2+c^2s^2}\) on \(s\ge0\) and Jensen's inequality give

\[
 {\rm Tr}(\Gamma K_A)\ \ge\sqrt{M^2+(P_0c\,w(r))^2}-M .
\]

This argument uses a one-dimensional *mean absolute momentum*. Inserting a momentum variance into the relativistic dispersion would give the opposite Jensen direction. An electrostatic potential changes total energy; the launch being tested separately specifies the charged kinetic energy. The electron mean at the N-258 15 keV launch is below 23.5 keV: its half pressure trace is 22.5 keV and the rigorously bounded relativistic correction is less than 1 keV per electron. [Hiroshima, Ichinose and Lőrinczi, magnetic relativistic Schrödinger operator](https://arxiv.org/abs/1604.03933) · [Actual launch-energy bound](shaped-wall-coupled-collisional-burn.md)

Using \(\hbar c>197.32\ {\rm MeV\,fm}\), \(a<2.85\times10^{-13}\,{\rm m}\) and \(M_e<512\) keV gives \(P_0c>1080\) keV. At 88% localization one may take \(r=.347\); at 99% take \(r=.1\). The two values of \(1080w(r)\) exceed 167 and 406 keV, respectively. Squaring \(M+26\) or \(M+140\) verifies the claimed energy floors. With the true geometry rather than those rounded constants, the low-energy test at fixed allowed leakage scales with \(R/N\): a kinetic-energy cap \(K_*\) requires

\[
 R\ \ge\frac{\pi\hbar c\,N\,w(r)}
                {2(1.00034)\sqrt{2M K_*+K_*^2}}.
\]

This lower radius grows linearly in the repeats. The independent one-pair bound grows as \(N^{2/3}\). [CODATA physical constants](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-phys-constants.pdf#page=1)

**Sharper leakage margin.** Set \(Z=\min(X,b^2)\). Its second moment is finite and obeys

\[
\mathbb E Z^2\ge4\int_0^b t^3[1-(t+r)^2]dt
 =\frac{(1-r)^5(5+r)}{15}.
\]

For the orbital energy test, replace \(P_0c\) by 1080 keV and \(M\) by 512 keV, and use the monotonicity of kinetic energy in \(X\). Rationalizing the dispersion at \(Z\) gives a scalar lower bound \(1080^2 Z^2/[512+\sqrt{512^2+(1080b^2)^2}]\). Any localization of at least 82.11% permits \(r=.423\) because \(1-.423^2=.821071\). The denominator is below 1138 keV and the resulting mean exceeds 23.69 keV. Thus even the weaker localization conflicts with the nominal electron mean. At 88% and 99% the same computation with \(r=.347,.1\) gives more than 41 and 153 keV. In Lean, `clipped_second_moment_from_cdf` obtains the integral of the clipped square for any probability space without assuming any finite untruncated momentum moment. The proof substitutes the fourth power in the actual layer-cake integral. The theorem `orbital_energy_from_cdf` integrates the pointwise dispersion inequality for the actual mass and momentum scale to obtain the 23.69 keV threshold from the CDF and finite directional energy. The link from a three-dimensional quantum density matrix to that CDF and the magnetic form comparison are the analytic arguments above. A sharp concentration eigenvalue or kinetic-energy minimizer could improve these sufficient thresholds.

## Other magnetic and boundary operators

For a spin-\(\tfrac12\) electron with the square-root Pauli kinetic energy, \((\sigma\cdot\Pi)^2=\Pi^2-q\hbar\,\sigma\cdot B\) on a common regular core. Under \(|B|\le5.2\) T **on the operator domain**, the spin term in the squared energy is bounded in norm by \(\Delta=e\hbar c^2B_*=2M_e\mu_B B_*<.00032\ {\rm keV}^2\). The same form-order proof uses \(\sqrt{M_e^2-\Delta+c^2p_z^2}-M_e\), convex as a scalar function of \(|p_z|\). The two displayed first-moment thresholds survive the debit under direct squaring. The second-moment orbital bound also survives since \(\sqrt u-\sqrt{u-\Delta}\le\sqrt\Delta<.018\) keV when \(u\ge\Delta\). For a leaking full-space model, an interior-only field measurement does not bound the spin term globally. This is the positive square-root Pauli model with the Dirac-value magnetic coupling; a different Hamiltonian or material boundary must be specified independently. [CODATA Bohr magneton](https://pdg.lbl.gov/2024/reviews/rpp2024-rev-phys-constants.pdf#page=1)

With the magnetic **Dirichlet** Laplacian of the bounded vessel and its spectral relativistic square root, extend test functions by zero in the enclosing slab. In the vertical gauge the ordinary one-dimensional Dirichlet inequality on \((-a,a)\), integrated over horizontal position, gives \(\|\Pi\psi\|^2\ge P_0^2\|\psi\|^2\). Closure and the spectral calculus give \(K_A\ge\sqrt{M_e^2+(P_0c)^2}-M_e>680\) keV. The bounded spin debit works on this Dirichlet form domain as well. Smooth phases on vertical lines, or a regular extension in the slab, suffice. For a Neumann realization the corresponding interval has a constant transverse ground mode at zero field, so the Dirichlet spectral gap cannot be assigned to a generic reflecting wall. Material potentials, boundary matching, surface states, and signed Dirac energies likewise require a defined physical Hamiltonian. The classical specular boundary condition determines a ray law without selecting these wave boundary conditions.

These are necessary tests of the explicit compact N-265 normalization and its low-energy N-267 launch. At lower repeats, larger physical scale, altered density, different energy allocation or another wall construction, the relevant width and inventory must be reevaluated. Passing the width and count tests alone would establish neither a collisional plasma equilibrium nor finite-pulse confinement.
