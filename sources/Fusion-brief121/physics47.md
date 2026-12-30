# Audit of the fixed kinetic equations

The fixed operating specification takes precedence over this independent check. The controlling tests are the user's 21 December brief §§01 and 22. The design uses external supported windings. This audit gives sign conventions, tests for numerical implementations and evidence of where empirical closure is still needed. A physically unknown kernel cannot be set to the value most favorable to a calculation.

## 1. Use a single measure and a single current

Use laboratory number per $d^3x\,d^3p$ in SI, mechanical momentum $p$, $\gamma_s^2=1+|p|^2/(m_sc)^2$, $v_s=p/(m_s\gamma_s)$ and $K_s=(\gamma_s-1)m_sc^2$. Then $\nabla_pK_s=v_s$. The charged term in the phase conservation law is $\nabla_p\cdot[q_s(E+v_s\times B)f_s]$. Use the very same $(\rho_p,j_p)=\sum_s q_s\int(1,v_s) f_s\,d^3p$ in Gauss and Ampère–Maxwell, and $\Pi_p=\sum_s\int p\otimes v_s f_s\,d^3p$ in momentum balance. Neither a pressure profile nor a prescribed bootstrap current can replace these moments. For neutral species the monopole term vanishes. Account for polarization currents and forces whenever present.

For a fixed volume $U$ enclosing the charged gas define $W=\sum_s\int_U\int K_sf_s$, counting all charged particles including suprathermal populations. Direct integration gives

$$
\dot W=\int_U j_p\cdot E+\sum_s\int_U\int K_s S_s
-\sum_s\int_{\partial U}\int K_s(v_s\cdot n) f_s .
$$

Here $S_s$ contains **every** non-Lorentz term including any non-monopole interaction. For a moving interface use $v_s\cdot n-V_n$ in the trace and include moving material work. For resolved fields, sum all charging, polarization, conduction and external currents in $j_{\rm tot}$. The corresponding field work is $-\int_U j_{\rm tot}\cdot E$ with flux $E\times B/\mu_0$ and energy density $(\epsilon_0|E|^2+|B|^2/\mu_0)/2$. This cancels the resolved plasma work exactly on combining the two equations. The same cancellation in momentum uses field momentum $\epsilon_0 E\times B$ and flux

$$
\epsilon_0(|E|^2 I/2-E\otimes E)+(|B|^2 I/2-B\otimes B)/\mu_0 .
$$

Domain interfaces carry both stresses. A postprocessed field cannot supply missing work or momentum. Verify divergence constraints initially and after switches by charge continuity for *all* materials together. Normal flux periods through the torus require separate tracking. The performance meter must additionally distinguish input launched at the plant–plasma interface, net energy entering the charged inventory and apparatus consumption.

## 2. The relativistic Coulomb term

For $u=p/(m_ac),\,w=p'/(m_bc)$, Lorentz factors $\gamma,\gamma'$, $r=\gamma\gamma'-u\cdot w$, $h=r^2-1$, the reference small-angle binary operator in physical momentum is

$$
\begin{aligned}
 C_{ab}&=\nabla_p\cdot\int\Gamma_{ab} A
 \big(f_b'\nabla_pf_a-f_a\nabla_{p'} f_b'\big)\,d^3p',\\
 \Gamma_{ab}&=2\pi\left(\frac{q_a q_b}{4\pi\epsilon_0}\right)^2\ln\Lambda_{ab},\\
 A&=\frac{r^2}{c\gamma\gamma' h^{3/2}}
 [hI-u\otimes u-w\otimes w+r(u\otimes w+w\otimes u)] .
\end{aligned}
$$

This is [Braams and Karney, PRL 59, Eqs. (1), (2a,b), (4a)](https://arxiv.org/pdf/physics/0501067). Their dimensional coordinate before setting $c=1$ is $p/m$. Each derivative with respect to it contributes a factor $m$, canceling the denominator masses in diffusion and friction. Integrate their (2b) by parts in the second variable, with the same logarithm independent of momentum, to obtain the minus sign. With dimensionless $u,w$, the inverse speed dimension of the kernel restores $1/c$. The product $\Gamma A$ has units $\mathrm{kg^2\,m^5\,s^{-3}}$. The displayed coefficient is for diffusion, half the covariance growth coefficient.

$A$ is symmetric and nonnegative, and $A(v_a-v_b')=0$ for distinct velocities. See [Strain and Tasković, Lemma 7](https://arxiv.org/pdf/1806.08720). Interpret the locally integrable singularity in the weak operator with justified momentum tails. For equal pair coefficients the weak collision sum is

$$
-\tfrac12\sum_{a,b}\iint f_a f_b'\,
(\nabla_p\psi_a-\nabla_{p'}\psi_b')^T\Gamma_{ab} A
(\nabla_p\log f_a-\nabla_{p'}\log f_b')\,d^3p\,d^3p'.
$$

Thus species counts, total charged momentum and total charged kinetic energy are conserved by this term, and the sum with $\psi_s=\log f_s$ is nonpositive for regular positive data. Extend to vanishing densities only with an entropy-limit justification. Species-specific temperature weights do not generally give this sign. A symmetric variable logarithm *inside* the flux retains these identities, but changes drift after differentiation. It is a distinct formula.

**Exact regression test.** At $u=(3/4,0,0),\ w=(0,4/3,0)$ the bracket matrix has entries $M_{11}=25/9$, $M_{12}=25/12$, $M_{22}=25/16$, $M_{33}=481/144$, and $M_{13}=M_{23}=0$. Its null vector is $(3/5,-4/5,0)$. Omitting $r^2=625/144$ passes the same null and entropy tests but changes the rate. [D02 §2.2](sources/papers/D02.md) uses the full prefactor. [B04](sources/papers/B04.md) explicitly uses a modified tensor in its annular model and separately discusses restoring the full tensor. Do not import the former's existence estimate.

**Validity.** Braams and Karney explicitly discuss cutoffs. The [2009 NRL Plasma Formulary, p. 34](https://cpseg.eecs.umich.edu/classes/pub/eecs517/handouts/nrl_plasma_formulary_2009.pdf) distinguishes shielding and the greater of classical closest approach and quantum diffraction scales. It warns about magnetization and the failure of this approximation at small logarithm. The usual range of 10 to 20 is descriptive. A nominal fixed logarithm does not validate a uniform error in a kinetic result. Bound screening, large-angle and nonthermal corrections, including possible overlap with resolved collective fields and explicitly represented collisions. No constant may be retuned to improve gain or stability.

## 3. Particle birth, recoil and radiation

Define an event measure on labelled incident and outgoing states. Each event contributes $\sum_{\rm out}\psi_s(p)-\sum_{\rm in}\psi_s(p)$ to the tested source. For a binary nuclear event use $v_M\,d\sigma\,F_{ab}^{(2)}\,d^3p\,d^3p'/(1+\delta_{ab})$ for ordered incident density and one summand per unordered channel. The identical-particle factor is absent for D–T. Use the incoming pair distribution on the entrance to the scattering process, matching the screening convention in the cross section. Account for correlation errors if a product is used. Counting Coulomb tunneling again as a pair suppression at nuclear contact would change the rate. In the notation above

$$
v_M=\frac{c\sqrt{h}}{\gamma\gamma'},\qquad
E_*=\sqrt{m_a^2+m_b^2+2m_am_br}\ c^2-(m_a+m_b)c^2 .
$$

$v_M$ is the laboratory flux factor. Replacing it by the relativistic speed in the other particle's rest frame changes the rate. For D–T producing $^4$He and a neutron, require exact four-momentum conservation at each sampled direction in the center-of-momentum frame followed by the boost back to the laboratory. In particular

$$
K_\alpha+K_n-K_D-K_T=(m_D+m_T-m_\alpha-m_n)c^2 .
$$

With fully ionized masses the right side is the nuclear release. The charged event changes $W$ by $K_\alpha-K_D-K_T$ at birth. Slowing into electrons and ions already in $W$ makes no second contribution. Include neutron collision and recoil, secondary photons, activation and delayed deposition in their actual inventories. Include competing fusion channels, tritium decay and outgoing neutrinos, charge-changing and atomic events. Keep internal levels, binding energy and rest masses on one convention.

[De Souza et al., §§II–III, VII–VIII and Appendix A](https://arxiv.org/pdf/1901.04857) fit a low-energy total D–T cross section. Their selected data span about 5–270 keV in the center-of-momentum frame. Posterior bands are statistical. Neither this nor a thermal reactivity determines a differential emission law for a distorted population. [Schnabel et al. on FENDL-3.2b, §§II.A, II.D, III.A, IV–V](https://arxiv.org/pdf/2311.10063) describe transport, activation, benchmarks and absent or inconsistent covariance information. An evaluated central table alone does not provide a deterministic error bar on a local peak. Require coverage, units, lab versus center-of-momentum transformation, energy interpolation, branches, angular law, uncertainty and a tail budget. A numerical tail cutoff without the budget fails the test.

**Electromagnetic partition.** Resolve the controlled wave and its coherent reflection in Maxwell. No extra heater source may act where its $j_p\cdot E$ was already used. If a statistically fluctuating electromagnetic field is separated into a coherent mean and a fluctuating component, $\langle j\cdot E\rangle=\bar j\cdot\bar E+\langle\delta j\cdot\delta E\rangle$ under a Reynolds average. The second term requires an accounting of radiation and all remaining correlations. An unresolved field need not be a free photon. Represent incoherent propagating photons by directional, frequency and polarization dependent transport with emission, absorption, stimulation, scattering and material inflow. Retain line and continuum channels, free–free and cyclotron radiation, spectral broadening, deposition delays and the initial photon population. A vacuum streaming law requires an error estimate in a dispersive plasma. For each exchange, close energy and momentum, including recoil on fields, atoms and wall. As a diagnostic, an isolated freely moving massive particle cannot radiate a nonzero photon and remain on the same mass shell in vacuum. With future timelike four-momentum $P$ and nonzero future null $k$, $(P-k)^2=P^2$ would imply $P\cdot k=0$, impossible. A force or partner is indispensable. An imposed scalar energy drag alone does not prove recoil balance.

## 4. Sheaths, wall and finite response

Let $n$ point out of the gas into each material, and $V_n$ be the boundary normal velocity. The incident and return number measures are $(v\cdot n-V_n)_+ f^+\,d^3p\,dS\,dt$ and $(V_n-v\cdot n)_+ f^-\,d^3p\,dS\,dt$. An internal cut has both traces and zero net debit in the full-domain balance. The wall response acts on the incident **flux measure**, with species, angle, energy, time and position, and the evolving wall state. Include reservoir births, timely pumping and delayed desorption, secondary electrons, neutral and molecular recycling, sputtering, impurities and recombination. Branching need not be a contraction in particle count. Enforce causal nonnegative transfer and material balances for nuclei, charge, current, momentum, heat and stored energy. For a stationary finite layer, the rate of accumulation of free charge is the incoming normal free current less free current into metal and lateral exits. Include displacement current in the electromagnetic measurement where appropriate. It transports no free charge. Apply the actual circuit return and cooling laws. Continuous $B$ and bounded volume current exclude substituting a singular tangential current sheet.

A resolved sheath already supplies its electrical work. A reduced boundary map must reproduce its effect on both populations and currents with the same potential work once. The [EIRENE manual v1.0.0, §§1.3.11, 1.4.2, 1.5 and 2.6](https://www.eirene.de/Documentation/eirene.pdf) documents a conditional TRIM reflection database, Table 1.1 including T incident on C or W, plus the distinction between presheath and sheath in Eq. (1.65). This identifies requisite inputs. The table does not prove their validity for a specific surface temperature, irradiation history or angle distribution. [AMJUEL, January 2020, §§II.3.1–3 and 1.8](https://www.eirene.de/Documentation/amjuel.pdf) distinguishes cross sections from averaged rates, including several H charge-transfer fits. [OPEN-ADAS](https://open.adas.ac.uk/) distinguishes ADF01 charge-exchange cross sections, ADF07/08 Maxwellian rates and ADF11 effective collisional–radiative coefficients. Never use a Maxwellian average as a differential kernel or count effective radiation and its constituent lines twice.

## 5. One numerical consistency test on a built system

[Bozhenkov et al., §2](https://publikationen.bibliothek.kit.edu/1000193389/195749309) report 140 GHz X2 and O2 cutoffs of approximately $1.2$ and $2.4$ times $10^{20}\ \mathrm{m^{-3}}$, with practical densities slightly lower. For a perpendicular cold, collisionless, homogeneous electron plasma with immobile ions, let $X=n_e e^2/(\epsilon_0 m_e\omega^2)$ and $Y=eB/(m_e\omega)$. Solving $-i\omega m_e v=-e(E+v\times B)$ gives circular permittivities $R=1-X/(1-Y)$, $L=1-X/(1+Y)$ and parallel $P=1-X$. For perpendicular propagation the ordinary and extraordinary squared indices are $P$ and $2RL/(R+L)$. The first cutoff from low density for the latter at $Y=1/2$ occurs at $X=1/2$. The ordinary cutoff occurs at $X=1$. For exactly 140 GHz the corresponding cold field is in $(2.5005,2.5010)$ T, and the ordinary cutoff in $(2.4312,2.4314)\,10^{20}\ \mathrm{m^{-3}}$. This is a regression test on units and branches. The cold model has no second-harmonic hot absorption physics. Real access and current drive require the actual propagation path, polarizations, gradients, resonance width, hot distribution and scattered or reflected energy. [Grulke et al., §§3–5, Figs. 3–5, 8](https://publikationen.bibliothek.kit.edu/1000198039/192668538) describe distinct regimes.

Reproduce the enclosures with exact rational arithmetic. The electron constants below are calculation intervals bracketing conventional values. They do not represent equipment tolerances. The $\pi$ bounds use the alternating series and Machin identity.

```python
from fractions import Fraction as F
p0=F(314159265358979323846264338327950288419716939937510,10**50)
p1=p0+F(1,10**50)
def atan(z,n):
    return sum((-1)**k*F(1, (2*k+1)*(z**(2*k+1))) for k in range(n))
assert p0<16*atan(5,46)-4*atan(239,17)<16*atan(5,47)-4*atan(239,16)<p1
e=F(1602176634,10**28)
f=140*10**9
def go(P,m,eps):
    w=2*P*f
    return m*eps*w*w/e**2,m*w/e/2
lo=go(p0,F('9.10938e-31'),F('8.85418e-12'))
hi=go(p1,F('9.10939e-31'),F('8.85420e-12'))
assert F('2.4312e20')<lo[0]<hi[0]<F('2.4314e20')
assert F('2.5005')<lo[1]<hi[1]<F('2.501')
u,w=F(3,4),F(4,3)
g,h=F(5,4),F(5,3)
r=g*h
B11=r*r-1-u*u
B22=r*r-1-w*w
B12=r*u*w
assert B11*u/g-B12*w/h==0==B12*u/g-B22*w/h
```

## 6. Lock closure and stability before the search

Evidence and the choice of an admissible uncertainty family are separate. For each empirical interaction or material law register a function-space set, with the species/isotope, surface grade, calibration and file identifiers, units, energy and angular ranges, interpolation law, joint errors including dependencies and allowed arguments. Each physical parameter designated constant is fixed throughout a history. State-dependent coefficients respond to the actual common state. If a bounded residual is used, require a bound for every member of the declared family, independent of the controller's desired outcome. The user has ruled out optimizing the equations. An unspecified interaction or unbounded omitted source leaves that claim unresolved. Narrowing these sets by wishful selection would change the problem.

Sufficient numerical verification requires a reconstruction satisfying constraints, nonnegative distributions and an error enclosure on the continuous dynamics including field moments, cut traces, materials, telemetry and response states. An error bound $y$ can, for example, satisfy $D^+y\le a(t)y+b(t)y^2+d(t)$ for all perturbations in a certified neighborhood and $y^+\le L_k y^-+\eta_k$ at an event. The residual $d$ includes discretization, omitted modes, model uncertainty and unresolved sources in the **same propagated norm**. Integrate a certified supersolution with the event maps and carry uncertainty in event times. Keep the error ball inside the domain of the evolution and all observables through the final time, prove continuation there, and reduce each claimed safety and performance margin by its own propagated error. A trace norm or separate trace proof is essential for local wall limits. Also control long-wave field and current, trapped and passing particles, kinetic microinstabilities, fast-product modes, stochastic edge transport, mechanical response and controller saturation. Requiring the actual observables to stay inside the envelope over the full interval does not require every eigenvalue of an approximate equilibrium to be negative.

Two explicit transfer failures constrain interpretation.

* [Dong, Guo and Yastrzhembskiy, Assumption 3.8 and Theorem 3.9](https://arxiv.org/pdf/2401.00554) require vanishing magnetic fluxes through the topological cuts, small data and the stated specular and conducting wall conditions. Subtracting the harmonic field from a stellarator introduces its Lorentz term back into the equations. The theorem gives no continuation guarantee for this open reacting device.
* [Agapito Fernando et al., §§III–IV and VI](https://arxiv.org/pdf/2503.08943) tested GENE–KNOSOS–Tango against four W7-X scenarios with an outer condition at normalized radius .8. Electron-scale transport, edge neutral density and edge temperature matter. The reported agreement allows a search surrogate in that range, with separate error estimates. It does not provide a kinetic-to-wall stability bound, or validation of a hot D–T continuation.

This audit establishes the algebraic normalization, exchange signs and a cold-wave benchmark. It supplies no calibrated joint uncertainty set, robust discharge certificate or universal exclusion.
