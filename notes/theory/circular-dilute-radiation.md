# A funded radiation band under a protected field ceiling

## Metadata

| Field | Value |
| --- | --- |
| ID | `N-526` |
| Title | A funded radiation band under a protected field ceiling |
| Kind | proof |
| Addresses | `G-1`, `G-7`, `G-8`, `Q-43` |
| Depends on | [N-518](circular-spectral-budget.md), [N-523](circular-return-geometry.md), [N-525](circular-dilute-equations.md) |
| Dependency requirement | The classical fundamental frequency band, prescribed pitch and angular model, inverse-frequency brightness and lower-density targets |
| Produces | One measured family with a physical field ceiling on the protected tube and a paid initial photon stock at absorbed gain 16 |
| Difficulty | Research. The launch stock spans a full selected band and has a different scaling from the particle inventory. |
| Status | The joint model theorem is proved. Whole-device radiation, operating scale and net electric gain remain open. |
| Lean evidence | [Budget](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteRun.lean), [choice of scales](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteFamily.lean), [joint observation](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteCoupled.lean), [existence](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDilutePulses.lean) |
| Audit evidence | Circular and full checks at [e9bd65c9](https://github.com/siddhartha-gadgil/PlasmaLean/tree/e9bd65c9) covering 68,436 circular and 133,017 total project declarations. |
| Last updated | 2026-12-29 |

## Changing the question about field strength

At fixed density the old return proof can demand a field far above the scale allowed by the proposed photon stock. Increasing length alone will not change the field. The [second dilation](circular-dilute-equations.md) lowers both the density and the field, and lengthens the pulse. It gives a different existence theorem. No upper bound on size or duration, or fixed positive lower bound on density independent of the scale, is asserted.

Let $F(z)$ be the square root of a continuous envelope agreeing with the original field square on the protected tube, and $M$ an upper bound on its square. At physical time $a^2t$ and position $a^2z$ the field norm throughout the protected tube is $F(z)/a$. Divide both frequency edges of the chosen fundamental band by $a$. This retains the full selected range of normalized frequencies.

Write $C$ for the load factor of the reference band. The initial stock per initial electron in the chosen brightness model is $q(z)=C F(z)T_0/a$. In the transfer equation on the original coordinates this amounts to using $C/a$. The [sufficient inequality](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteFamily.lean) is
$$
 25 C\sqrt M\le a .
$$
Choose $a$ large enough for this and $\sqrt M/a<B_{\max}$. Only then enlarge $\Lambda$ to control the variation of the coefficient along rays. The corresponding density scale is $10^{20}/a^2$ in inverse cubic metres and the duration is $10a^2$ seconds.

## Paying for the same pulse

The [photon energy integral](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteDebit.lean) uses the enlarged launch volume intersected with the enlarged observation cut. The volume factor $a^6$ and density factor $a^{-2}$ give $a^4$ times the reference debit computed with this $q$. The startup and fusion accounts also multiply by $a^4$. The reduced load, as well as this common factor, matters. A common factor alone cannot turn an excessive debit into an affordable one.

On the protected tube $0<q<0.64$. On the half-radius tube the transported value lies between zero and $0.91$ and the model's net loss vanishes at launch. The normalized loss has absolute value at most $0.7872$. The [balance theorem](../../PlasmaLean/Design/CircularMovingGraphRelEinsteinDiluteRun.lean) converts the derivative to the longer physical clock. The closure uses the prescribed angular and pitch data, one frequency group and an inverse-frequency brightness profile. It is a particular radiative model. A complete multi-frequency transport equation with a derived redistribution kernel is still out of reach here.

## Quantifiers in the existence result

[The theorem](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDilutePulses.lean) chooses a reference geometry and a protected tube before the requested positive field ceiling. For all sufficiently large $a$ it gives simultaneous, finite observations with arbitrarily large minimum size and arbitrarily small prescribed reference error tolerances. The angular scattering thresholds can depend on the dilution, minimum aperture and desired signed-current accuracy. [N-524](circular-signed-intervals.md) is used at the auxiliary permittivity.

For the same record, [the combined conclusion](../../PlasmaLean/Design/CircularMovingGraphRelSpatialDiluteCoupled.lean) includes four thermal equations, the local Maxwell equations at vacuum permittivity driven by all six slots, direct measurements on the dilated cuts and an absorbed gain target of 16 after the photon debit. The magnetic ceiling throughout the pulse applies to the protected tube. This result does not yet give a uniform bound at every point in the disturbed layers, a time-dependent ideal free boundary, a verified practical size or net electric power.

**Follow-up, 29 December 2026.** [N-527](circular-dilute-vessel.md), [N-531](circular-dilute-reservoir.md).
