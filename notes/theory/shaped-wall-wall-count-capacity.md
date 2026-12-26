# A density ceiling for arbitrary electron directions at the material

| Field | Value |
|---|---|
| ID | N-396 |
| Kind | Variational density bound, finite energy cutoff and a near-saturating positive wall trace |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-285 gross wall power and species thermometry, N-290 fermion occupation, N-392 direction-dependent filled belts |
| Requires | Positive spin-bounded electron phase density in the material frame, a specular wall trace, and gross power and raw pressure per particle averaged with the same wall-event measure. The summed pressure estimate uses local neutrality and the stated D/T/e/alpha composition. |
| Produces | An upper limit on measured pressure with fully unrestricted angular spectra, explicit multipliers for testing different operating budgets and a positive wall population reaching over 92% of the density ceiling |
| Status | The momentum-coordinate identification and smoothing of the explicit spectra are in the manuscript. Lean verifies the variational inequality on a measure space, angular integrals, radial penalty algebra, logarithm bound and numerical implications. |
| Last updated | 11 December 2026 |

A 100 eV raw electron thermometer and 600 W/m² gross charged incidence bound the mean electron count at the wall by **\(6.0\times10^{22}\ {\rm m^{-3}}\)**, even when the occupied directions depend arbitrarily on energy, species and wall position. This caps the combined D, T and electron scalar pressure below **1.923 MPa** under local neutrality. A positive distribution of \(5.55\times10^{22}\) electrons per cubic metre attains **1.775 MPa** with the same three thermometers, no helium and less than 596 W/m². These bounds bracket what instantaneous measurements alone can exclude. They apply to a common wall average or wall-time average with the same weighting in each diagnostic. An unmeasured alpha pressure is an additional term in a total-pressure comparison. [Readout conventions](shaped-wall-protected-pulse-performance.md) · [Gyrotropic count and original belt construction](shaped-wall-gyrophase-density.md)

## Two measured costs constrain a phase volume

Use \(f\le g=2/h^3\) in \(d^3p\), \(K\) excluding rest energy, \(v=|\nabla_pK|\), \(r=|p|\) and \(\mu=|\hat p\cdot n_W|\). The even, specular trace has full-sphere incidence cost \(c=Kv\mu/2\), and raw pressure cost \(w=rv/3\). Write \(\Theta=100\) eV in joules. For every pair of nonnegative multipliers \(a,b\), its density satisfies
\[
 \bar n\le a\bar Q_e+g\int_{\mathbb R^3}[1+b\Theta-a c-bw]_+\,d^3p.
\]
To derive it, integrate the untruncated bracket against \(f\), use \(\overline{\int wf}\le\Theta\bar n\), and majorize its positive part by filling at the spin ceiling. The capacity is independent of the wall normal, so taking a normalized average over wall events gives the identical right hand side. For exact relativistic data the inner angular integration uses \(d=1+b(\Theta-w)\) and \(s=a Kv/2\). Its value on the normalized angular measure is zero when \(d\le0\), \(d^2/(2s)\) when \(0<d<s\), and \(d-s/2\) when \(d\ge s\), with the continuous value \(d_+\) at \(s=0\). The following explicit bound uses a separate tail estimate, which also explains the dependence on the grazing aperture. [Bathtub principle](https://fs.namln.org/Lieb%2C%20Loss%2C%20Analysis.pdf#page=47) · [Occupation and gross kinetic incidence](shaped-wall-fermion-wall-pressure.md)

Split the particles at \(K=5000\) eV. Above the cut each contributes \(rv=K(1+1/\gamma)>9950\) eV by monotonicity. The thermometer thus gives \(k\ge0.9697\bar n\), where \(k\) counts the low part. Within the cut \(\gamma\le103/102\), and the exact incidence cost is at least \(\kappa C\), with \(\kappa=0.985\) and \(C=r^3\mu/(4m_e^2)\). Let \(R\) be the upper momentum and choose a trial cost \(u>0\) with \(r_0=(4m_e^2u)^{1/3}<R\). Integration of \(f\le(C/u)f+(1-C/u)_+g\) on this ball gives
\[
 k\le\frac{\bar Q_e}{\kappa u}
       +A u\left(\frac34+\frac12\log\frac{R^3}{4m_e^2u}\right),
 \qquad A=\frac{16\pi}{3}gm_e^2 .
\]
For \(r<r_0\) the angular mean of \((u-C)_+\) equals \(u-r^3/(8m_e^2)\). For \(r_0<r<R\) it is \(2m_e^2u^2/r^3\). Radial integration gives \(4\pi g[u r_0^3/3-r_0^6/(48m_e^2)+2m_e^2u^2\log(R/r_0)]\) before dividing by \(u\). This second integral is the logarithm that permits substantially more particles than a gyrotropic electron distribution. A kinetic energy or pressure readout matters because the grazing phase volume keeps growing with the momentum cutoff.

In SI units set \(u=2.14\times10^{-20}\) W per electron. The electron mass in \([9.10938,9.109384]\times10^{-31}\) kg, exact Planck constant, elementary charge and speed of light give \(A<9.56\times10^{40}\) in the corresponding units and \(R<3.830\times10^{-23}\ {\rm kg\,m\,s^{-1}}\) from \(R^2=2m_eK+(K/c_{\rm light})^2\). Thus \(R^3/(4m_e^2u)<8\times10^{11}<e^{27.5}\). Substitution of \(\bar Q_e\le600\) gives the claimed density ceiling. Local neutrality gives \(n_D+n_T\le n_e\), so the three 100 eV thermometers bound their combined pressure by \(2\Theta\bar n<1,922,612\) Pa. A quasineutrality error specified in count density can be carried through this last linear step. [SI constants](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf)

## A feasible distribution close to the upper bound

Choose \(n=5.55\times10^{22}\ {\rm m^{-3}}\) electrons. Use the N-392 full-count cold electron ball and belts at \(0.98g\), changing their logarithmic length to \(L=8.75\). Put \(K_0=r_0^2/(2m_e)\), where \(n=(4\pi/3)(0.98g)r_0^3(1+3L)\). The exact nonrelativistic mean kinetic energy of this distribution and an upper bound on its relativistic incident power are
\[
 \langle K_{\rm nr}\rangle=
 K_0\frac{1/5+(e^{2L}-1)/2}{1/3+L},\qquad
 Q\le Q_{\rm ball}(n)\frac{1+6L}{0.98(1+3L)^2}.
\]
The first formula integrates \(r^4\) in the ball and \(r_0^3r\) in the belt. For these parameters \(K_0<0.0000594\) eV, \(e^{17.5}<4.00\times10^7\), and \(Q_{\rm ball}(n)<8060\) W/m². This gives \(\langle K_{\rm nr}\rangle<132\) eV and \(Q<593\) W/m². The true raw pressure per cold electron is bounded by two thirds of this mean. D and T fill cold balls of respective counts \(n/2\). Their summed gross power is below 1 W/m². All three cold populations may be replaced species by species by a convex mixture with a disjoint high-momentum shell of full count and angular support \(\mu<10^{-15}\), as in N-392. For any chosen \(P\in[1.57,1.775]\) MPa the target pressure per particle \(P/(2n)\) exceeds the cold values and lies below 100 eV. Fix each shell on a sufficiently large finite annulus, choose an even smooth angular law, and solve for the positive mixture weights. Occupation and zero mean current follow as in N-392. The three shells contribute less than \(1.5c_{\rm light}10^{-15}P<0.8\) W/m². A sub-1 W/m² smoothing and retuning reserve gives the stated strict upper limit. The constructed count is more than 92% of the proved ceiling. The bracket does not assume that any such material trace extends to a plasma maintained for 1.5 s. [Positive mixture and unit conversion](shaped-wall-gyrophase-density.md) · [Lean inequalities](../../PlasmaLean/Design/WallCountCapacity.lean)
