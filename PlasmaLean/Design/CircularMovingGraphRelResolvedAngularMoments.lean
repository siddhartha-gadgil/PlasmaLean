/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularWeights2

/-! # Velocity stress and magnetic moments of a modulated packet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Resolved.Onset.Velocity
open Flight.Species
variable {l : ℝ}



variable {ι : Type} [Fintype ι] (b : Matched.Seed) (d N : ℝ) (a : Space)
  (c : ι → ℝ) (u : ι → Space)

theorem density_VV (p : 0 < l) (x : Space) :
    (∫ y, Layer.density b.packet d l N a c u y * ⟪x,Average.V b.mass y⟫^2) =
      d*l^2*(N*W b l*‖x‖^2 + W₂ b l*Layer.tensor c u x) := by
  let := b.prob
  have v (y : Space) : ⟪x,Average.V b.mass (l • y)⟫ =
      reciprocal b.mass l y * (l*⟪x,y⟫) := by
    rw [Average.V,real_inner_smul_right,real_inner_smul_right,reciprocal]
  rw [Layer.density_test b.packet d N a c u p (g:=fun y => ⟪x,Average.V b.mass y⟫^2)
    (by unfold Average.V Collision.H; fun_prop)]
  have e := (weight_radial b l).stress c u N a x
  rw [W,W₂,← e,mul_assoc d (l^2)]
  apply congrArg (d * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [v,radial2]
  ring

theorem density_VH (p : 0 < l) (x : Space) :
    (∫ y, Layer.density b.packet d l N a c u y *
      (⟪x,Average.V b.mass y⟫ / Collision.H b.mass y)) =
      d*l*W b l*⟪a,x⟫ := by
  let := b.prob
  rw [Layer.density_test b.packet d N a c u p (g:=fun y =>
      ⟪x,Average.V b.mass y⟫ / Collision.H b.mass y)
    (by unfold Average.V Collision.H; fun_prop)]
  have e := (weight_radial b l).dipole c u N a x
  rw [show d*l*W b l*⟪a,x⟫ = d*(l*(W b l*⟪a,x⟫)) by ring,W,← e,← integral_const_mul l]
  apply congrArg (d * ·)
  apply integral_congr_ae
  filter_upwards with y
  rw [Average.V,real_inner_smul_right,real_inner_smul_right,radial2,reciprocal]
  ring

end Resolved.Onset.Velocity

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
