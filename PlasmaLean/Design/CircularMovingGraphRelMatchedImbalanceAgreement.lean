/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceSplit
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceVessel

/-! # The sum is the physical pressure and magnetic force, extended by zero -/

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


theorem replace (l : Level b d) (h : 0 < r) (V : Space → Space) (X Y : Space)
    (e : x ∈ thickening r (frontier O) → X = Y) :
    cross (sheetCurrent r (areaMeasure b) V x) X =
      cross (sheetCurrent r (areaMeasure b) V x) Y := by
  by_cases i : x ∈ thickening r (frontier O)
  · rw [e i]
  rw [no_current h l.support i,← crossBilinear_apply,← crossBilinear_apply,map_zero]
  simp

namespace Tubes
variable (t : Tubes P r)
include t

theorem wall_layer : cthickening r (faces v) ⊆ v.W := by
  have sub : faces v ⊆ closure (outsideRegion v) := union_subset
    (frontier_subset_closure.trans (v.v.nested.trans subset_closure)) frontier_subset_closure
  exact (cthickening_subset_of_subset _ sub).trans
    ((cthickening_mono (show r ≤ 2*r by linarith [t.positive]) _).trans t.wall)

theorem agreement (m : x ∈ closure v.W) :
    P.total r x = gradient (J.pressure r) x -
      cross (fieldCurl (field v r) x) (field v r x) := by
  have h := t.positive
  rw [pressure_gradient J h,(vessel_field h m).2.2,P.current h,
    Profiles.total,Pi.add_apply,Profiles.innerForce,Profiles.outerForce,force,force]
  rw [replace u.first h _ _ _ (t.inner_local m),
    replace u.last h _ _ _ (t.outer_local m)]
  simp only [← crossBilinear_apply,map_add,add_apply]
  abel

theorem extension :
    P.total r = v.W.indicator (fun x => gradient (J.pressure r) x -
      cross (fieldCurl (field v r) x) (field v r x)) := by
  funext x
  by_cases m : x ∈ v.W
  · rw [indicator_of_mem m]
    exact t.agreement (subset_closure m)
  rw [indicator_of_notMem m]
  exact P.off t.positive x fun e => m (t.wall_layer e)

end Tubes

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
