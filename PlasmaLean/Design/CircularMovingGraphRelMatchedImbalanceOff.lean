/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceReference

/-! # Zero stress difference pointwise outside both closed layers -/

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


theorem fraction_off (h : 0 < r) (o : MeasurableSet O)
    (m : x ∉ cthickening r (frontier O)) :
    fraction r O x = if x ∈ O then 1 else 0 := by
  by_cases n : x ∈ O
  · rw [ite_eq_left n]
    exact fraction_inside h fun _ q => (Cuts.side m ((dist_comm _ _).trans_le
      (mem_ball.mp q).le)).mpr n
  rw [ite_eq_right n]
  exact fraction_outside h o fun _ q e =>
    n ((Cuts.side m ((dist_comm _ _).trans_le (mem_ball.mp q).le)).mp e)

theorem pressure_off (J : Gaps u) (h : 0 < r) (m : x ∉ cthickening r (faces v)) :
    J.pressure r x = v.v.pressure 32 28.8 x := by
  rw [faces,cthickening_union,mem_union,not_or] at m
  simp only [Gaps.pressure,trial,transition,TraceVacuum.pressure,piecewise,
    fraction_off h v.v.dom.oi.measurableSet m.1,fraction_off h v.v.dom.oo.measurableSet m.2]
  by_cases i : x ∈ inside v
  · have j := v.v.dom.nested i
    rw [ite_eq_left i,ite_eq_left j,ite_eq_left i]
    ring
  rw [ite_eq_right i,ite_eq_right i]
  by_cases j : x ∈ outsideRegion v
  · rw [ite_eq_left j,ite_eq_left j]
    ring
  rw [ite_eq_right j,ite_eq_right j]
  ring

theorem stress_off (J : Gaps u) (h : 0 < r) (m : x ∉ cthickening r (faces v)) :
    stress J r x = reference v x := by
  have s := mt (@thickening_subset_cthickening Space _ r (faces v) x) m
  rw [stress,reference,pressure_off J h m,field,Pi.add_apply,
    unchanged h s,selfField,Pi.sub_apply,sub_add_cancel]

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
