/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceTubes

/-! # Agreement of each local magnetic field with the smoothed self-field plus the actual winding -/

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
namespace Mollifier
variable {τ β : ℝ} {v : Device τ β} {r R M : ℝ}
variable {u : Traces v} {J : Gaps u} {S : Space → Space →ₗ[ℝ] Space}
open InnerProductSpace
variable {x : Space} {w L : ℝ}
open Forms
namespace Residual
variable {n X Y Z : Space} {p : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {P : Profiles J}


def field (v : Device τ β) (r : ℝ) := smoothField r (selfField v) + v.H

theorem congr_field (h : 0 < r) (e : EqOn A B (ball x r)) :
    smoothField r A x = smoothField r B x := by
  apply integral_congr_ae
  filter_upwards with y
  rcases lt_or_ge ‖x-y‖ r with a|a
  · rw [e (show y ∈ ball x r by rwa [mem_ball,dist_comm,dist_eq_norm])]
  rw [zero h a,zero_smul,zero_smul]

namespace Tubes
variable (t : Tubes P r)
include t

theorem full (m : x ∈ closure v.W) :
    smoothField r (v.v.field v.H) x = field v r x := by
  have l := t.positive
  have u := v.field_continuous.locallyIntegrable (μ:=volume)
  have e : v.v.field v.H = selfField v + v.H := (sub_add_cancel _ _).symm
  rw [e,field,Pi.add_apply]
  have i := convolution_integrable (self_local v) l x
  have j := convolution_integrable u l x
  rw [← harmonic_mean l u (t.winding x m)]
  unfold smoothField
  rw [← integral_add i j]
  apply integral_congr_ae
  filter_upwards with y
  rw [Pi.add_apply,smul_add]

theorem inner_local (m : x ∈ closure v.W) (e : x ∈ thickening r (frontier (Mollifier.inside v))) :
    smoothField r ((Mollifier.inside v).piecewise P.P P.Q) x = field v r x := by
  rw [← t.full m]
  apply congr_field t.positive
  intro y hy
  have k : y ∈ outsideRegion v := t.inside
    (cthickening_subset_of_subset _ frontier_subset_closure (nearby t.positive e hy))
  rw [TraceVacuum.field]
  by_cases i : y ∈ Mollifier.inside v
  · rw [piecewise_eq_of_mem _ _ _ i,piecewise_eq_of_mem _ _ _ i]
    exact P.core (subset_closure i)
  rw [piecewise_eq_of_notMem _ _ _ i,piecewise_eq_of_notMem _ _ _ i,piecewise_eq_of_mem _ _ _ k]
  exact P.shell ⟨subset_closure k,i⟩

theorem outer_local (m : x ∈ closure v.W)
    (e : x ∈ thickening r (frontier (outsideRegion v))) :
    smoothField r ((outsideRegion v).piecewise P.Q P.E) x = field v r x := by
  rw [← t.full m]
  apply congr_field t.positive
  intro y hy
  have k := nearby t.positive e hy
  have i : y ∉ Mollifier.inside v := fun u => t.apart k (subset_closure u)
  rw [TraceVacuum.field,piecewise_eq_of_notMem _ _ _ i]
  by_cases j : y ∈ outsideRegion v
  · rw [piecewise_eq_of_mem _ _ _ j,piecewise_eq_of_mem _ _ _ j]
    exact P.shell ⟨subset_closure j,i⟩
  rw [piecewise_eq_of_notMem _ _ _ j,piecewise_eq_of_notMem _ _ _ j]
  exact t.exterior (cthickening_subset_of_subset _ frontier_subset_closure k)

end Tubes

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
