/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedStart

/-! # Convolution as finite-energy Maxwell data on the calibrated device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval

variable {τ β : ℝ} {v : Device τ β} {w L r R M : ℝ}
    {S : Space → Space →ₗ[ℝ] Space}
    {a : Preparation} {c N : ℝ} {z : Zone a c N} {q Rₘ C K D : ℝ}

open Mollifier

theorem unit_kernel (p : 0 < w) : (Mollifier.kernel p).UnitAt w :=
  ⟨Mollifier.nonneg p,Mollifier.probability p,fun _ h => Mollifier.zero p h⟩

theorem stepped_mem (v : Device τ β) (l : 0 < L) :
    MemLp (selfField v ∘ Dilation.back L) 2 volume := by
  obtain ⟨_,vac,sub,_⟩ := v.wall.pressure.2.2.1
  exact scaled_mem l (step_mem v.v vac sub)

theorem incident_mem (v : Device τ β) (l : 0 < L) :
    MemLp (v.H ∘ Dilation.back L) 2 volume := by
  rw [v.winding]
  exact spatial_mem v.family l

def field (v : Device τ β) (p : 0 < w) (l : 0 < L) :=
  (Mollifier.kernel p).blend (coilState (stepped_mem v l))

theorem field_norm (v : Device τ β) (p : 0 < w) (l : 0 < L) :
    ‖field v p l‖ ≤ ‖coilState (stepped_mem v l)‖ :=
  (Mollifier.kernel p).blend_le _ (unit_kernel p)

theorem field_ae (v : Device τ β) (p : 0 < w) (l : 0 < L) :
    ∀ᵐ x, field v p l x = MaxwellGroup.magnetic (Traces.physical v w L x) := by
  have h := stepped_mem v l
  filter_upwards [(Mollifier.kernel p).blend_observe (coilState h)] with x a
  rw [field,a,physical_convolution v l,MaxwellGroup.Kernel.observe,smoothField]
  have i : Integrable (fun y => Mollifier.density w (x-y) •
      (selfField v ∘ Dilation.back L) y) volume :=
    (Mollifier.compact p).convolutionExists_right RelBackground.multiply
      (h.locallyIntegrable (by norm_num)) (Mollifier.smooth w).continuous x
  rw [← MaxwellGroup.magnetic.integral_comp_comm i]
  apply integral_congr_ae
  filter_upwards [coil_ae h] with y e
  rw [e,map_smul]
  rfl

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
