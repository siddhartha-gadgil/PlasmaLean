/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVacuumStressShape

/-! # A sharp bound for directional stress loss in a nonnegative angular quadratic -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset
open Flight.Species Kernel Angular
open Velocity

namespace ShapeBound
variable {D : Matched.Seed} {r l N : ℝ} {a : Space} {c : Slots → ℝ} {b : Slots → Space}

theorem moment (g : Invariant D.packet.f) (hr : 0 < r) (hl : 0 < l)
    (pos : ∀ y, 0 ≤ Layer.density D.packet r l N a c b y)
    {e : Space} (n : ‖e‖ = 1) :
    -(2/5) * N * R D.law D.mass l ≤ tensor c b e * R₂ D.law D.mass l := by
  have h := (reciprocal_radial D.radial D.mass_pos l).continuous
  let := D.prob
  have j : Integrable (fun u => reciprocal D.mass l u * ‖u‖^4) D.law :=
    D.radial.integrable (h.mul (by fun_prop))
  have k := (R_int D l).const_mul N
  have m := j.const_mul (tensor c b e)
  have s := integral_nonneg_of_ae (μ:=D.law) (f:=fun u =>
      N * (reciprocal D.mass l u * ‖u‖^2) + tensor c b e * (reciprocal D.mass l u * ‖u‖^4))
    (by
      filter_upwards [sphere g hr hl pos n] with u a
      have r : 0 ≤ reciprocal D.mass l u := by unfold reciprocal Collision.H; positivity
      convert mul_nonneg a (mul_nonneg r (sq_nonneg ‖u‖)) using 1
      ring)
  rw [integral_add k m,integral_const_mul,integral_const_mul] at s
  unfold R R₂ radiusMoment
  linarith

end ShapeBound

end Resolved.Onset
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
