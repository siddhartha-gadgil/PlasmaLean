/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMixMajor

/-! # The streaming error stays in the spatial and momentum caps -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

open Pulse.Exterior
namespace Streaming
variable {R C h A Q B t : ℝ} {S : Finset Space} {g : Space → Space → ℝ}
    {Y : Space → Pulse.Exterior.Profile} {x p : Space}
    (m : Mesh R h S g C)
    (sm : ∀ j i, ContDiff ℝ 1 (Y j i))

variable (cap : ∀ z i p, Q < ‖p‖ → Y z i (t,p) = 0)

include m sm in
theorem spatial (u : RadialTrial (mix S g Y)) (e : ℝ) (D H : Flight.Field)
    (y : Species.Momentum) (outside : R+2 < ‖x‖) :
    drag (mix S g Y) masses (charges e) D H t (x,y) = 0 := by
  rcases y with ⟨i,p⟩
  rw [u.magnetic_free,slope m sm u,neg_eq_zero]
  refine Finset.sum_eq_zero fun j hj => ?_
  have l : x ∉ tsupport (g j) := fun a => outside.not_ge (m.near j hj x a).2
  rw [fderiv_of_notMem_tsupport ℝ l,image_eq_zero_of_notMem_tsupport l]
  simp

include m sm cap in
theorem momentum (u : RadialTrial (mix S g Y)) (e : ℝ) (D H : Flight.Field)
    (i : Fin 6) (outside : Q < ‖p‖) :
    drag (mix S g Y) masses (charges e) D H t (x,i,p) = 0 := by
  rw [u.magnetic_free,slope m sm u,neg_eq_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  have z : (fun p => Y j i (t,p)) =ᶠ[𝓝 p] (fun _ => (0:ℝ)) :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds outside)).mono
      (fun y h => cap _ _ _ h)
  rw [z.fderiv_eq,cap j i p outside]
  simp

end Streaming

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
