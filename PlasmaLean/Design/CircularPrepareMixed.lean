/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularPrepareJet

/-! # Mixed derivatives for the actual lifted potentials -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval

namespace Labels
variable {g : Labels} {s : ℝ} (sm : g.Smooth s) {z : Angles} (hz : z ∈ strip s)

include sm hz

theorem Smooth.jac_u (dj : DifferentiableAt ℂ g.jac z) :
    fderiv ℂ (fun w => fderiv ℂ g.X w (0,1)) z (1,0) = fderiv ℂ g.jac z (0,1) := by
  have m := mixed_derivative (1,0) (0,1) (sm.x z hz) (P := fun _ => (1:ℂ))
    (differentiableAt_const _) dj (Eventually.of_forall fun w => (one_mul (g.jac w)).symm)
  simpa using m

theorem Smooth.mixed (dj : DifferentiableAt ℂ g.jac z) (dp : DifferentiableAt ℂ g.mom z)
    (nz : g.jac z ≠ 0) :
    fderiv ℂ (fun w => fderiv ℂ g.W w (0,1)) z (1,0) =
      fderiv ℂ g.mom z (0,1)*g.jac z + g.mom z*fderiv ℂ g.jac z (0,1) := by
  apply mixed_derivative (1,0) (0,1) (sm.w z hz) dp dj
  filter_upwards [dj.continuousAt.eventually_ne nz] with w hw
  exact (div_mul_cancel₀ _ hw).symm

end Labels

end PlasmaLean.Circular.CoilControl.Newton
