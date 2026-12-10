# Can any time slice of the protected thermal pulse be a static equilibrium?

| Field | Value |
|---|---|
| ID | N-308 |
| Kind | Candidate exclusion and time-resolved kinetic momentum measurement |
| Addresses | G-1, G-2, G-4, G-8, Q-39 |
| Depends on | N-220 for the weakly shaped harmonic guide, N-228 for the horizontal virial, N-275 and N-285 for the protected finite pulse, N-291 for total kinetic and Maxwell momentum conservation |
| Produces | An interior traction threshold for every static slice on the burn, an error floor for reconstructed pressures, and a lower bound on the change in actual horizontal momentum moment on every delayed subinterval |
| Status | Lean checks the static stress comparison and same-witness exclusion from physical volume measurements, positivity of horizontal kinetic flux, and the finite-time momentum estimate. Causal propagation, physical moment projection and the SI interpretation are analytic inputs. |
| Last updated | 11 December 2026 |

**Every time slice of the specified 1.5 s dilute pulse fails static scalar equilibrium**, even if one freely chooses the magnetic field in the hot core and its transition, retains only one traction moment of the cold collar, and permits balanced internal current sheets. The argument uses a surface *inside* the gas. It applies to a delayed or shortened operating gate anywhere in this pulse. On the actual kinetic solution the discrepancy drives a strictly increasing, measurable moment of the total momentum. [Operating pulse](shaped-wall-protected-pulse-performance.md) · [Lean statements](../../PlasmaLean/Design/ShieldedPulseEquilibrium.lean)

## An interior measurement independent of the vessel wall

Take one sufficiently weak accepted N-220 geometry for which the vertical component of the original 5 T harmonic guide \(H\) has RMS at most 0.10 T in the volume below. The weak-shaping asymptotic gives this for all sufficiently small amplitudes. Choose a finite dilation large enough for the N-275 smooth nonradiating kinetic comparison through the gate. Its second, continuation-dependent length threshold is unevaluated. Let \(D\) be the laboratory tube with minor radius \(0.81\ell\), \(A\) the concentric tube of radius \(0.65\ell\), and \(V_D\) the physical volume of \(D\). Normalize all integrals by \(V_D\). The toroidal Jacobian gives \(|A|/V_D=(0.65/0.81)^2\) exactly. These are observation volumes. The field may cross their boundaries. [Causal solution and domain of dependence](shaped-wall-causal-burn.md) · [Guide vertical component and affine balance](shaped-wall-stress-obstruction.md)

For every \(0\le t\le1.5\,\mathrm{s}\), the hot tube contains the homogeneous isotropic D, T and electron populations with summed pressure above 430,885 Pa. All remaining charged scalar pressure is nonnegative. Consequently \(\bar p>277471.28\) Pa in \(D\) regardless of the shape, pressure or currents in the transition. An open neighborhood of the \(0.81\ell\) observation surface is in the protected cold gas. There the gas pressure is \(p_c=0.0003204353268\) Pa, \(B=H,\ E=0\), and there are no neutrons. Specular reflection at the remote wall is one way the published solution supplies these data. The local test only uses the data on the cut. In particular it needs neither an idealized material force at this surface nor tangency of \(H\) there. [Thermal measurements](shaped-wall-protected-pulse-performance.md)

Let \(X=(x,y,0)\) in laboratory Cartesian coordinates, with \(z\) along the symmetry axis of the reference circle. For a trial scalar static stress \(T=pI+(|B|^2 I/2-B\otimes B)/\mu\), put
\[
 W=\frac{1}{V_D}\int_{\partial D}X\cdot(T-T_{\rm ref})n\,dA,
 \qquad T_{\rm ref}=p_c I+(|H|^2 I/2-H\otimes H)/\mu .
\]
The reference is a static stress throughout \(D\) because \(H\) is harmonic. A divergence-free trial stress, including any weak stress with the indicated boundary trace, must satisfy
\[
 W=2(\bar p-p_c)+\frac{\overline{B_z^2}-\overline{H_z^2}}{\mu}
 > 546940\ \mathrm{Pa},\qquad \mu\ge1.25\,10^{-6}\ \mathrm{H/m}.
\]
The observed traction gives \(W=0\). Total pressure and tension are both included in the integral, so a surface crossing by the field introduces no omitted boundary term. The threshold is a force moment divided by enclosed volume. Large aspect ratio can amplify small local traction errors. The trial field has unrestricted toroidal flux, RMS strength and magnetic periods. Only the reference vertical field has the stated RMS ceiling. Even an independently fitted pressure at \(W=0\) has mean at most \(4000.001\) Pa. Its mean absolute error against the actual pressure exceeds **273471.27 Pa**. [Horizontal stress comparison](../../PlasmaLean/Theory/Equilibrium/WallVirial.lean)

The conclusion also applies to a different preparation that supplies the same measured inner hot fraction, positive scalar pressure elsewhere, and cold traction moment on an enclosing interior tube. A preloaded outer current that changes that traction is a different operating state. A physical membrane or other force source *inside* \(D\) contributes its own moment. The Lean design exclusion uses one finite-pulse witness for the equilibrium and the thermal readouts. The identification of that witness's affine tests with physical C4 is the integration-by-parts argument above.

## Where the stress goes in the evolving plasma

Let \(g\) be total physical momentum density, summing all charged particles, free neutrons and the electromagnetic field. Define \(M=V_D^{-1}\int_D (xg_x+yg_y)\,dV\). The summed local momentum equation with its binary reaction and conservative relaxation gives
\[
 M'(t)+W_{\rm kin}(t)
 =\overline{\Pi_{xx}+\Pi_{yy}}-2p_c
 +\epsilon_0\overline{E_z^2}
 +\frac{\overline{B_z^2}-\overline{H_z^2}}{\mu}.
\]
Here \(W_{\rm kin}\) uses the **actual** momentum flux relative to the same reference, including electromagnetic and particle crossings of \(\partial D\). For each massive species its two horizontal components are the integral of \((p_x^2+p_y^2)f/(\gamma m)\) over momentum. They are nonnegative even for an anisotropic or streaming transition. In the hot tube isotropy gives at least twice the quoted three-species pressure. Both electromagnetic squares on the right are nonnegative. The actual cold trace gives \(W_{\rm kin}=0\), so for every \(0\le a<b\le1.5\)
\[
 M(b)-M(a)>546940(b-a)\ \mathrm{Pa\,s}.
\]
Over the full pulse this exceeds **820410 Pa s**. The metre weight in the moment grows with device size, so the estimate permits small local momentum densities on a large torus. Each fusion event transfers momentum to the neutron and the alpha. Dropping the neutron momentum from this balance would introduce a reaction source. The measured positive rate excludes a stationary total momentum balance even for an anisotropic transition. The evolving kinetic solution satisfies the same balance by building up momentum during the pulse. [Reaction and Maxwell stress convention](shaped-wall-mean-burn-stress.md) · [Independent magnetic fits to radial pressure production](shaped-wall-isobaric-pressure-response.md)

## Faraday's law removes the guide-strength restriction on the actual pulse

On the same fixed interior tube set \(C(t)=V_D^{-1}\int_D(B(t)-H)\cdot H\,dV\) in T². The reference \(H\) is curl free throughout \(D\), and \(B(0)=H\). Faraday's law and the curl integration-by-parts identity give
\[
 C'(t)=-V_D^{-1}\int_{\partial D}(n\times E)\cdot H\,dA .
\]
The observed \(E=0\) in the cold collar gives \(C(t)=0\) at all times. This identity needs neither boundary tangency of \(H\) nor a magnetic flux cut on the observing tube. It also applies to a different curl-free launch guide through the full volume, with its own undisturbed cold collar. It does not require an upper bound on the new guide's vertical component.

Write \(W_3\) for the relative traction moment on \(\partial D\) under the full displacement \(X=(x,y,z)\). A static scalar fit with \(C=0\) must then satisfy
\[
 W_3=3(\bar p-p_c)+\overline{|B-H|^2}/(2\mu)>832413.8\ {\rm Pa}.
\]
The actual reading is zero. With that reading a scalar fit would have mean pressure at most \(p_c\); its mean absolute error against the actual pressure would exceed 277471.27 Pa. This version applies at **every** time with the stated causal hot and cold readouts at any guide orientation or strength. It supplements the horizontal test, which permits an arbitrary independent trial field with no \(C\) constraint and only bounds the reference vertical RMS. [Hodge projection and the full static virial](shaped-wall-pressure-energy-rigidity.md)

For the dynamic measurement put \(M_3=V_D^{-1}\int_D x\cdot g\,dV\), with \(x\) now the full laboratory position vector. The trace of the kinetic momentum flux is nonnegative, and its hot three-species contribution is at least \(3(430885)\) Pa wherever the homogeneous comparison holds. The electric term in the full virial is \(\epsilon_0\overline{|E|^2}/2\). The magnetic change is \(\overline{|B-H|^2}/(2\mu)+C/\mu\). Consequently the actual full moment grows by **more than 1,248,620.7 Pa s** over the 1.5 s observation. Positive growth also holds on every subinterval. More generally a fixed moment and a matched mechanical traction at a scored time would need \(C<-\mu(832413.8\ {\rm Pa})\), a deficit exceeding **1.0405 T²** at the stated permeability. To obtain that change from a curl-free launch requires a nonzero time integral of the measured electric boundary term. A preloaded reference with bulk current contributes an additional volume term \(-\overline{E\cdot\operatorname{curl}H}\) to \(C'\), and the reference itself must supply its static stress balance. Electric driving, changing traction or supplying further interior forces changes these hypotheses.
