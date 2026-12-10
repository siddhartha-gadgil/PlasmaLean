# The smooth thermal pedestal fails scalar force balance at its measured pressure

| Field | Value |
| --- | --- |
| ID | N-336 |
| Kind | Scalar-pressure consistency test for an exact thermal current layer and its curved continuations |
| Addresses | G-1, G-2, G-8, Q-39 |
| Depends on | N-318, N-323, N-328, N-330, N-332 |
| Dependency requirement | The N-332 neutral two-momentum front, its prescribed placement of the reflected population, and the material-frame trace pressure used in the thermal readouts |
| Produces | Two cuts whose measured normal scalar stresses differ by over 100 Pa, a robust finite-box obstruction on the curved device, and a minimum field or pressure modification |
| Status | The kinetic projection and divergence theorem are manuscript arguments. Lean checks the paired sign, triton band, species rigidity and measure estimates, pressure discrepancy, and finite-box tolerance. |
| Last updated | 11 December 2026 |

The N-332 layer solves the stationary relativistic Vlasov–Maxwell equations. Its actual material-frame thermal pressure is \(p_{\rm tr}=\sum_s\int p\cdot v_s f_s\,d^3p/3\). At two interior cuts, **\(p_{\rm tr}+|B|^2/(2\mu_0)\) differs by more than 100 Pa**. This excludes static scalar MHD equilibrium on the same pressure and magnetic field. The normal pressure used to solve the kinetic equations remains exactly balanced. In the project's common-state criterion the pressure returned by the thermal model has to agree with the one used in scalar force balance. One-dimensional kinetic theory also uses closures that select \(P_{nn}\) as a fluid pressure. Choosing that observable would change the test. [Model contracts](../formalization/00-model-contracts.md) · [N-332 distribution and field](shaped-wall-reflected-thermal-pedestal.md) · [Allanson et al., pressure and the tensor force law](https://doi.org/10.1002/2017GL074168)

## Which momentum component contributes?

For one hot component let \(Y_s=p_e/q_s\) denote the signed momentum in its selected tangent direction divided by species charge. The three \(Y_s\) are independent in the convolution defining the profile, including the two auxiliary samples belonging to the other species. Write \(S=Y_D+Y_T+Y_e\), \(g\) for the decreasing symmetric cutoff and \(h=-g'\ge0\). Its derivative has support in \([-L,L]\), \(L=0.001\) T m, and integral one. Integration by parts in the selected momentum component gives
\[
   P_{ee,s}-n_s\Theta_h
       =n_s^h\Theta_h\,{\mathbb E}\,[Y_s g'(a+S)] .
\]
Integration in either perpendicular component gives \(P_{ii,s}=n_s\Theta_h\) for this hot population. The cold species add equal diagonal entries. For the reflected component \(1-g_s(a_2+Y_s)\), reversing all three momenta gives the increasing-component formula with \(a=-a_2\), multiplied by its positive amplitude \(\kappa\). Hence the trace excess \(3(p_{\rm tr}-P_{nn})\) is the sum of the two components' selected-direction excesses. This identity retains the different density weights (one deuteron, one triton and two electrons per hot pair). [N-328 transverse moment identities](shaped-wall-pedestal-edge-temperature.md)

The density \(K_s\) of \(Y_s\) is even and decreases with \(|y|\). Conditional on rigidity \(R=|p|/|q_s|\), the projection is uniform on \([-R,R]\); integrating these interval densities proves the assertion at once. The convolution of two such densities is also even and decreasing there: by the layer-cake representation this reduces to the length of overlap of two centered intervals when their centers are separated. At \(q\ge0\) the signed first moment of species \(s\) on the conditioning plane \(S=-q\), multiplied by the probability density on that plane and negated, is
\[
    \int_0^\infty y K_s(y)
            [K_{-s}(q-y)-K_{-s}(q+y)]\,dy\ \ge 0 ,
\]
where \(K_{-s}\) is the convolution of the other two species' densities. Symmetry reverses the sign at negative \(q\). For \(a>L\), each allowed \(q=a-u\), \(u\in\operatorname{supp}h\), is positive. All three weighted excesses are then nonnegative. The sum obeys a stronger estimate because \(Y_D+Y_T+2Y_e=S+Y_e\):
\[
   \sum_s n_s^h\Theta_h {\mathbb E}[-Y_s h(a+S)]
     \ \ge\ n_T^h\Theta_h(a-L)\int h(u)K_S(u-a)\,du .
\]
At \(a<-L\) all the individual excesses are nonpositive, and at zero each vanishes by parity. No monotonicity of the bump \(h\) is required.

## A lower bound using the full thermal spectra

Use \(a=0.016\) T m. To price \(K_S\) uniformly in the convolution we only need triton projections on \(|y|\le0.029\) T m. The following bounds use the N-328 retuned hot temperature \(\Theta_h\), for which \(15<\Theta_h<15.000001\) keV and \(n_T^h\Theta_h=5\times10^{19}\times15\) keV/m³. Write \(X=K/\Theta_h\), \(\tau=\Theta_h/(mc^2)\le0.03\). The dimensionless energy density is proportional to \(x^{1/2}e^{-x}(1+\tau x)\sqrt{1+\tau x/2}\). Its normalization is at least \(\Gamma(3/2)\) and at most \(\Gamma(3/2)(1+15\tau/8+15\tau^2/16)<1\). Using \(\sqrt{1+\tau x/2}\le1+\tau x/4\) gives \(\mathbb E X\le 3/2+75\tau/16+105\tau^2/32\). Thus each species has probability at least 0.57 of \(X\le4\). [Thermal preparation and SI constants](shaped-wall-hot-core-thermal-retention.md) · [Thermal integral estimates](shaped-wall-juttner-pedestal.md)

* For the tritons \(\Pr(1\le X\le3)\ge e^{-1}-e^{-3}>0.30\). In this band \(0.030<R<0.054\) T m, by the relativistic mass shell. Thus \(K_T(y)\ge0.30/(2\times0.054)\) for \(|y|\le0.029\).
* When \(X_D\le4\) the deuteron rigidity is below 0.052 T m. The uniform angular projection then gives \(\Pr(|Y_D|\le0.011)\ge0.57\times0.20\), including the case \(R<0.011\). When \(X_e\le4\) the entire electron projection lies within 0.001 T m, so \(\Pr(|Y_e|\le0.001)\ge0.57\).
* On these independent deuteron and electron events, the triton argument in \(K_S(u-0.016)\) has absolute value at most \(0.001+0.016+0.011+0.001=0.029\). In particular \(K_S(u-0.016)\ge0.178\) per T m on the whole support of \(h\).

At the point \(x_*>0\) where \(a_1(x_*)=0.016\), the descending reflected potential already has \(a_2(x_*)\le-0.406\), by N-332's placement. Its contribution has the same sign. The preceding bound therefore gives
\[
 p_{\rm tr}-P_{nn}\ \ge\
 (5\times10^{19})(15)(1.602176634\times10^{-16})(0.015)(0.178)/3
 >100\ {\rm Pa}.
\]
At the reflected turning point \(x_c\), \(a_2=0\) and \(a_1(x_c)<-L\). Indeed \(x_c\le-L_w(0.406)\le-0.406/w\), \(w<1\) T and \(a_1'\ge4.8\) T. Thus \(p_{\rm tr}-P_{nn}\le0\) at \(x_c\). The kinetic first integral makes \(P_{nn}+|B|^2/(2\mu_0)\) constant, proving the claimed force-balance discrepancy on a finite interval inside the slab. The operating finite slab must contain the turning point for this particular two-cut test.

## What survives curvature and a change of magnetic field

Consider a square prism with end cuts at \(x_c,x_*\), separation \(d=x_*-x_c\), and lateral width \(W\ge4d\). The scalar static stress is \(T=(p+|B|^2/(2\mu_0))I-B\otimes B/\mu_0\). In the reference planar front the normal diagonal entries on the two ends differ by over 100 Pa and \(T_{n t}=0\) on all four lateral faces. For any divergence-free scalar stress on that entire physical prism, let \(\delta\) bound the discrepancies in the relevant normal traction component on each face, including the two ends. Integrating the \(n\)-momentum equation gives \(100<(2+4d/W)\delta\). Hence \(\delta>100/3\) Pa. Only surface tractions enter this argument. Interior currents and their spatial derivatives are unrestricted; balanced weak sheets obey the same test with the appropriate normal traces.

For instance, simultaneous uniform errors \(\le0.5\) Pa in \(p_{\rm tr}\) and \(\le8\,\mu{\rm T}\) in \(B\) on these faces are impossible for a scalar equilibrium. With the reference field below 5.12 T, each relevant magnetic stress component changes by at most \((5.12+|\Delta B|/2)|\Delta B|/\mu_0\). For a diagonal entry the polarization identity pairs \(\Delta B\) with the midpoint field reflected in a coordinate plane. For a mixed entry Cauchy–Schwarz applies to the two swapped midpoint components. At \(\mu_0\ge1.256\times10^{-6}\) SI the sum of pressure and magnetic errors is below \(100/3\) Pa. The same conclusion holds for area-averaged absolute traction errors. The dimensions \(d,W\) are finite for every fixed profile placement. A weakly curved or slowly varying toroidal realization converging to this front on fixed physical boxes therefore cannot have exact maintained scalar equilibrium on the same trace-pressure readout for all sufficiently large dilations. The conclusion also applies to a single operating time with the stated face data. An anisotropic kinetic stress, a change to the distribution inside the front, or a measured field and pressure change beyond the bound can alter that conclusion. [Lean pressure and finite-box bounds](../../PlasmaLean/Design/PedestalScalarStress.lean)
