# Vessel volume and hot inventory on the repeated N-220 wall

At a one-metre reference minor radius the original degree-five N-220 packet has major radius at least **1,013,916 km** and vessel volume above **20.0 billion m³**. Heating even one percent of that volume to 10 keV for both electrons and singly charged ions at \(n_e=10^{20}\,\mathrm{m}^{-3}\) requires **at least 96.1 TJ of stored thermal energy**. This lower bound is independent of magnetic field. The hot fraction refers to simultaneous physical volume throughout the device. [Wall-size certificate](computations/wall_size_obstruction.py) · [Nominal operating point](finite-neutral-winding.md)

## The volume of a variable star-shaped tube

Write \(\ell\) for the physical length of one reference minor radius, \(N\ell\) for the major radius, and \(\rho(\theta,s)>0\) for the dimensionless wall radius. The dimensionless centerline arclength \(s\) is periodic modulo \(2\pi N\). Every nonconstant wall mode has nonzero longitudinal frequency, so the mean of \(\rho\) in \(s\) equals one at **every** meridional angle. The Euclidean volume element in the injective tube is \(\ell^3r(1+r\cos\theta/N)\,dr\,d\theta\,ds\). Fix \(\theta\) and set \(q=\cos\theta/N\), \(F(x)=x^2/2+qx^3/3\). The radial integral equals \(F(\rho)\), and

\[
F(x)-F(1)-F'(1)(x-1)=(x-1)^2\big[1/2+q(x+2)/3\big].
\]

The bracket is at least \((1-4/N)/6>0\) for \(N>4\) at \(x=\rho\). When \(q\ge0\) this follows immediately. When \(q<0\), the positive physical cylindrical radius gives \(q\rho>-1\), while \(q\ge-1/N\). The linear term integrates to zero in \(s\), and the term proportional to \(q\) in \(F(1)\) integrates to zero in \(\theta\). Thus

\[
V\ \ge\ 2\pi^2N\ell^3+\frac{1-4/N}{6}\ell^3\int_0^{2\pi N}\!\int_0^{2\pi}(\rho-1)^2\,d\theta\,ds.
\]

The round reference attains equality. This proof requires no uniform inscribed core. The full-device integral includes \(N\) disjoint cell interiors. A one-cell symmetry reduction preserves intensive quantities and divides integrated inventories by \(N\). [Embedding and Fourier conventions](../2026-12-09-shaped-wall/packet-certificate.md)

## The physical scales and a pulse budget

The packet uses \(N=\lceil2^{-37}\epsilon^{-2}\rceil\). Positivity of the wall bounds the \((-1,21)\) Fourier coefficient, giving the weaker cell count in the table. Positivity at the wall point \(\tan(\theta/2)=1/19,\ \tan(s/2)=85/79\) gives the stronger count. Run `python3 -B computations/wall_size_obstruction.py` from this directory to reproduce both integer inequalities. The same checker bounds \(\rho<2.1536\) throughout the device. [Exact coefficient and point checks](computations/wall_size_obstruction.py)

| Necessary cell count | Major radius lower bound at \(\ell=1\) m | Volume lower bound | Stored thermal energy lower bound on hot fraction \(f\) |
|---|---:|---:|---:|
| 77,296,835 | 77,296.835 km | \(1.5257\times10^9\) m³ | \(7.3336\times10^{14} f\) J |
| 1,013,916,310 | 1,013,916.310 km | \(2.0013\times10^{10}\) m³ | \(9.6197\times10^{15} f\) J |

Suppose at one time a measurable region with volume at least \(fV\) has \(n_e=n_i\ge n_*=10^{20}\,\mathrm{m}^{-3}\), electron temperature and density-weighted mean ion temperature both at least \(\Theta_*=10\,\mathrm{keV}\) in energy units. This includes equimolar fully ionized D–T. For nonrelativistic species with temperature defined by their centered second velocity moments, the thermal energy density is \(u_{\rm th}=\tfrac32\sum_s n_s\Theta_s\), including non-Maxwellian distributions. Hence \(W_{\rm th}\ge3n_*\Theta_* f V\), where \(3n_*\Theta_*=480652.9902\,\mathrm{J\,m^{-3}}\). At the stronger count the hot region contains at least \(2.0013\times10^{30} f(\ell/1\,\mathrm m)^3\) electrons and the same number of singly charged fuel ions. The temperature and density hypothesis is additional to N-220's magnetic construction. The volume and energy bounds scale as \(\ell^3\), and the radius as \(\ell\). [SI electronvolt conversion](https://physics.nist.gov/cuu/pdf/wallet_2022.pdf) · [Source of the nominal values](nominal-eccentric-pulse.md)

At \(\ell=1\) m, a predeclared **1 GJ cap on available thermal inventory** permits a hot fraction no larger than \(1.040\times10^{-7}\). A cold start that must heat 1% of the vessel within 100 s requires at least **0.961 TW of average delivered heating** over that interval, even with perfect deposition and zero loss. Initially stored heat, internal conversion and fusion heating must be credited consistently when using a particular budget. A pulse that starts hot still requires the inventory. A sustaining-power estimate also needs a loss law. Localized hot regions occupying only a few cells have a correspondingly smaller full-device \(f\).

At the stronger count and \(\ell=1\) m the centerline is at least 6.3706 million km long. Any trajectory making a full turn within the tube travels at least \(2\pi(N-2.1536)\ell\), by the cylindrical metric and the total variation of physical azimuth. Its transit time exceeds 21.25 s even at light speed. A field-line rotation per circuit is geometric. A local bounce, simultaneous heating in several cells, or a shorter predeclared pulse can occur without a particle traversing the whole device. These are scale and inventory conditions on this specific wall family. Heat losses, net gain and a universal cap on plant energy require separate inputs. [SI speed of light](https://www.nist.gov/pml/special-publication-330/sp-330-section-2)
