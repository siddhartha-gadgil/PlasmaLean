# Checked mathematical steps

The [flow](../../../PlasmaLean/Design/CircularFlow.lean) solves the nonlinear equation and has uniform first variation on a fixed compact angular interval. [Isolation](../../../PlasmaLean/Design/CircularIsolation.lean) uses a Lipschitz bound and compactness of the unit sphere. The [action](../../../PlasmaLean/Design/CircularAction.lean) uses the full angular interval. The perturbation quotient is dominated by an integrable inverse square root at the two unperturbed mirrors. Persistence of simple roots identifies the clipped integral with the one-pass action.

The moving-mirror tail estimate and two-trajectory Grönwall comparison were added to the dependency audit. The targeted build now covers 59 modules and the audit passes for 1,460 project declarations. Deriving the polynomial residual and comparing the action in the interior remain open.

The two-field comparison now reaches actual actions for the entire assembled polynomial. The launch change of frame is bijective. See [the proof map](../../theory/circular-formalization.md) for the tensor, forced trajectory and moving-mirror steps.
