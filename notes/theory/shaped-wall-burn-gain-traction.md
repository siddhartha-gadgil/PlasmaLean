# What absorbed gain costs in wall traction or electric energy

| Field | Value |
| --- | --- |
| ID | N-388 |
| Kind | Finite-gate energy and force obstruction |
| Addresses | G-1, G-4, G-8, Q-39 |
| Depends on | N-258 conditional charged deposition, N-274 static dilation work, N-285 finite-gate gain and full startup, N-379 pressure-bearing shells, N-383 separated fuel loading |
| Requires | The same charged particles supply scalar kinetic pressure, charged energy and the full-startup gain denominator. The selected reaction retains its charged product. The initial and gate states satisfy static scalar stress balance, with no independent support inside the fixed vessel. |
| Produces | A necessary combined traction, electric-storage and energy-export budget, valid with evolving magnetic fields and arbitrary fuel and collision profiles. A high-energy loading over 56% of the vessel gives an explicit bound on gain at a measured cold endpoint. |
| Status | Two endpoint virials and energy conservation are physical inputs. Lean checks the mass-shell correction, the integrated inventory, the elimination of magnetic energy and the operating margins. |
| Last updated | 11 December 2026 |

The shaped-wall designs that suppress incidence by putting pressure into a sparse, very energetic population also raise the energy charged at startup. That cost couples the gain target directly to mechanical and electrical measurements at the gate. If such a population supplies the specified energy density on 56% of the volume, an absorbed gain of 1.69 requires a combined response above **7742 J/m³**. The test uses only the two endpoint equilibria and the energy accumulated during the pulse. It permits changing magnetic fields, spatially varying collision rates and arbitrary intermediate pressure histories.

## Eliminate the magnetic energy

Divide all extensive quantities by the actual gas volume \(V\). At either equilibrium let \(U=\langle\sum_s\int K_s f_s\rangle\) be the lab charged kinetic energy, \(p=\langle\sum_s\int(\boldsymbol p\cdot\boldsymbol v_s/3) f_s\rangle\) the scalar pressure, \(M=\langle |B|^2/(2\mu_0)\rangle\) and \(E=\langle\epsilon_0|\boldsymbol E|^2/2\rangle\). Use \(D=3p-U\). For one species of rest energy \(m>0\), \(\boldsymbol p\cdot\boldsymbol v=K(K+2m)/(K+m)\). The integrand of \(D\) is therefore \(Km/(K+m)\ge0\), for arbitrary angular distributions. It also gives \(1.5p\le U\le3p\). These are the laboratory-frame quantities in the project's scalar-equilibrium test. A separately prescribed isotropic fluid equation of state or a bulk-subtracted pressure would change the ledger. [Charged kinetic moments](shaped-wall-kinetic-trace-ignition.md)

Let \(W=V^{-1}\int_{\partial\Omega}(x-x_0)\cdot(Tn)\,dS\) be the measured dilation moment of the static MHD traction, for \(T=p(x)I+(|B|^2I/2-B\otimes B)/\mu_0\). If the static stress is divergence-free, the spatial divergence theorem gives \(W=3p+M\). The traction on a magnetic wall is normal. A fixed wall need not receive any mechanical power to exert this force. Internal interfaces must transmit the total traction. An imposed internal support contributes its own term. Applying the same identity at both endpoints allows complete changes of field strength or topology between them. [Static dilation measurement](shaped-wall-pressure-energy-rigidity.md)

Let \(A\) be retained charged kinetic energy from the selected D–T events, before any separately charged export. For the initially passive, closed conducting, specular vessel, the charged kinetic and Maxwell energy equation gives \(\Delta(U+M+E)=A\). With any additional net energy exported include \(L\) on the left, counting each channel exactly once. Input has the opposite sign. The emitted neutron is already omitted from \(A\); its energy must not be debited again. For the closed model \(L=0\). Eliminating \(M\) between the two identities gives the exact relation
\[
                 \Delta W+\Delta E+L=A+D_T-D_0 .
\]
In particular, storing charged work in a larger **magnetic** energy does not reduce the required left side, because it raises the static traction moment by the same amount. The electric energy enters explicitly. The result uses the project's magnetostatic force equation at the observed endpoints. A different equilibrium closure including electric stress needs its own virial. [Charged-energy ledger](shaped-wall-coupled-collisional-burn.md) · [Maxwell and particle energy accounting](shaped-wall-finite-pulse-virial.md)

## Price the actual gain

Let \(Y\) be events per cubic metre over the gate. The heat credited to the charged particles is at least 3020 keV per event on average. This uses the specified incident cutoffs and isotropic conditional centre-of-momentum emission, including both consumed fuel ions in the energy difference. The nominal fusion release is 17589 keV per event. The declared absorbed gain of 1.69 charges the entire initial particle kinetic energy and any sustaining absorbed input. Thus \(A\ge(1.69)(3020/17589)U_0\), with common units. This uses total energy **released** in the gain numerator, as the operating point explicitly requires. An engineering electricity credit would introduce the corresponding conversion efficiency. [Pulse operating point](shaped-wall-protected-pulse-performance.md) · [Nominal energy calibration](../../PlasmaLean/Kernel/Fusion.lean) · [Microscopic fusion fits](https://inis.iaea.org/records/4crxt-2ed10)

For uniform initial pressure \(p_*=480652.9902\) Pa the necessary endpoint inequality is
\[
 \Delta W+\Delta E+L
 \ \ge\bigl(1+1.69\,3020/17589\bigr)U_0-3p_*.
\]
A useful test requires only the fraction \(f\) of volume where the **measured** initial charged kinetic energy density exceeds \(2.996p_*\). Everywhere else the mass-shell lower bound gives at least \(1.5p_*\). Thus \(U_0\ge(1.5+1.496f)p_*\). The high-energy hypothesis holds in the original pressure-bearing reservoir at sufficiently high finite shell momentum. For instance \(K/(\boldsymbol p\cdot\boldsymbol v)\ge1000/1001\) on a shell carrying at least \(p_*-0.46\) Pa gives \(U\ge3(1000/1001)(p_*-0.46)>2.996p_*\). It holds also in a sufficiently energetic radial D/e reservoir. The volume share is an independently specified feature of a loading. It does not follow from the notation for the wall. Smooth changes of volume shares and disjoint components of the reservoir are allowed. [Rare pressure-carrying populations](shaped-wall-weak-angular-pulse.md) · [Fuel-separated reservoir construction](shaped-wall-staged-pressure-production.md)

For a concrete N-383 layout choose a sufficiently weak vessel containing the round torus of minor radius \(0.999\ell\). Keep the hot gas through \(0.660\ell\), then put the fuel exchange and the interpolation to the radial D/e reservoir strictly before \(0.661\ell\). On the rest of the vessel use that reservoir and its smooth interpolation to the actual wall loading inside the normal chart. Both endpoints have \(U>2.996p_*\) for sufficiently large finite shell momentum, so their mixtures do too. Exact circular-torus volume is proportional to the square of the minor radius. The resulting share is at least \(1-(0.661/0.999)^2>0.562\). Scaling the whole vessel preserves both this fraction and the positive transition clearance at the edge of the hot plateau. This choice retains the declared core and material preparations.

At \(f\ge0.56\) the required inventory is at least \(2.33776p_*\). Consequently \(\Delta W+\Delta E+L>7742\) Pa. For example, in the closed vessel with \(E_0=0\), a measured \(\Delta W\le5000\) Pa requires an endpoint RMS electric field above **24.8 MV/m**. A traction ceiling, an electric ceiling or an outlet allowance is an additional measurement. The original five clauses do not themselves impose these numeric caps.

For the original harmonic guide held fixed, \(E=0\), and a connected scalar equilibrium, \(p_T(x)\) is constant. In the closed case the 1.69 gain requires \(p_T>483233\) Pa. If the aggregate measured electron, deuteron and triton pressure is at most \(3.01\,10^{22}\cdot100\,\mathrm{eV}=482255.17\) Pa at an interior readout of this equilibrium, unmeasured species must contribute over **978 Pa** there. For a verified **total** pressure ceiling of 482270 Pa on the same equilibrium, the complete gain satisfies
\[
 Q\ \le\ \frac{17589}{3020}\!
       \left(\frac{3\cdot482270}{2.33776p_*}-1\right)<1.676 .
\]
That bound excludes 1.69 regardless of the reacting core pressure trajectory, the collision rates or the angular shape of the cold population, under its stated inventory and endpoint measurements. A surface thermometer alone does not identify the bulk pressure of a weak kinetic solution. The gas-side comparison or an independent tracer of total pressure must supply that identification. This ledger also applies with different measured ceilings by retaining \(U_0\), \(p_T\) and the output target in the formula. [Finite-pulse criteria](../reasoning/2026-12-10-finite-thermal-transport/README.md) · [Lean endpoint certificate](../../PlasmaLean/Design/BurnGainTraction.lean)
