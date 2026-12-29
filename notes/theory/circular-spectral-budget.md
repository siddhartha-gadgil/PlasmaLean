# What a prescribed photon spectrum costs

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-518` |
| Title | What a prescribed photon spectrum costs |
| Kind | proof |
| Addresses | `G-1`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-494](circular-unified-pulse.md), [N-498](circular-preset-support.md) |
| Dependency requirement | Measured electron distribution, a prescribed radiation law and appropriate field and band hypotheses |
| Produces | Spectral response and launch costs for different prescribed bands, including a transported inverse-frequency profile |
| Difficulty | Research. Total light energy does not determine the sign of exchange. |
| Status | The spectral tests are conditional. The moderate-field hypothesis has no witness here. |
| Lean evidence | [Brightness](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinRecord.lean), [uniform envelope](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinUniformPrice.lean), [pitch law](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDipole.lean), [transport](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinInverseRun.lean) |
| Audit evidence | Circular and full checks at [a09a5523](https://github.com/siddhartha-gadgil/PlasmaLean/tree/a09a5523) covering 66,845 circular and 131,426 total project declarations. |
| Last updated | 2026-12-29 |

## Specifying the missing datum

Consider the additional classical Einstein prescription for induced emission and absorption by the measured electrons. In a fixed band a flat Rayleigh–Jeans brightness has one effective temperature. The signed exchange is obtained by integrating the prescribed spectrum against the distribution and its energy derivative. [The response](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinRecord.lean) vanishes at a temperature between $10.37$ and $21.1$ keV. Two polarizations give the mode density $8\pi\nu^2/c^3$, hence the band width and position enter the cost of that temperature. The [finite-band calculation](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinFamily.lean) gives opposite exchange signs at the same total energy for different distributions of that energy. Even within a fixed band, [a constant opacity](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDistinct.lean) fails to track the changing measured response on some open time interval arbitrarily near launch.

The physical motivation for these coefficients is the classical relation between the single-particle spectrum and the absorption integral, as in [the absorption and heating formulas in equations 13–15](https://arxiv.org/pdf/astro-ph/0602183#page=5). We take the spectral prescription as an extra constitutive law. The transport theorem concerns its stated one-group reduction.

## The cubic cost and its limits

Dilating a band in frequency by a factor $B$ multiplies its mode count by $B^3$. With a fixed finite spectral envelope and the smooth overlap hypothesis one can obtain a [uniform lower bound](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinUniformFamily.lean) of cubic order even when the incident profile varies from point to point. Radial integration by parts transfers a derivative away from the brightness. The Doppler change of variables then permits an envelope bound. [A pitch-dependent dipole law](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDipole.lean) has such an envelope of mass $24.4$ at unit field for any independent observer cosine distribution.

For one global flat band containing the fundamental Doppler shifts of the electrons up to 55 keV, a peak of at most 140 T is [sufficient](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDevice.lean) for the stated budget. Localizing the band to a sector can greatly reduce this cost. In contrast, the [extreme-field selection](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinRecoil.lean) with relative tolerance at most one gives individual photon energies above $1.8\times 10^8$ keV in the assigned band. A single electron in the support cannot supply such a photon from its kinetic energy. The conclusion tests this classical assignment. It does not extend to an arbitrary emission law.

## A less expensive spectrum

Choose brightness temperature $\theta(\nu)=T\nu_1/\nu$ in the prescribed band. The pitch-weighted Doppler average has an [explicit coefficient](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinInverseReading.lean), and the matching initial temperature lies between 15 and 16 keV. The corresponding local stock varies with the initial field. The [family estimate](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinInverseFamily.lean) assumes the tube and band conditions and a peak field of at most 5300 T.

For sufficiently large size, the initial stock is strictly between zero and $0.64$ in the model units. The full startup debit is charged. On the half-radius tube the transported value on every allowed ray stays between zero and $0.91$ for ten seconds. The net loss vanishes initially and has absolute value at most $0.7872$, leaving the two control margins above $0.11$ and $8.02$. This validates transport with the imposed return coefficient. A frequency-resolved redistribution law and the field hypothesis are separate problems. [N-520](circular-return-cost.md) identifies an obstruction to obtaining this hypothesis by the present construction.
