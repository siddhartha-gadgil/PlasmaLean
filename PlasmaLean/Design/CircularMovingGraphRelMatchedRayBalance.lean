/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayPressure
public import PlasmaLean.Design.CircularMovingGraphRelMatchedLaunchStressFamily

/-! # Exact force balance at both smoothed interfaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank

open PhaseData Dilute.FirstFlux Forms CoilControl CoilControl.SmoothBoundary CurvedFace Mollifier Mollifier.Residual

variable {τ β : ℝ} {v : Device τ β} {u : Traces v} {J : Gaps u}
  {P : Profiles J} {r M : ℝ} {W : Set Space}


theorem both_faces (P : Profiles J) (o : IsOpen W) (i : faces v ⊆ W) :
    ∃ ε B : ℝ, 0 < ε ∧ 0 < B ∧ ∀ r ∈ Ioc (0:ℝ) ε,
      Tubes P r ∧ Relative W (J.pressure r) r B (P.total r) := by
  obtain ⟨δ,M,d,m,k⟩ := P.ready
  have fi : frontier (Mollifier.inside v) ⊆ W := subset_union_left.trans i
  have fo : frontier (outsideRegion v) ⊆ W := subset_union_right.trans i
  obtain ⟨η,A,a,p,y⟩ := surface u.first o fi m
  obtain ⟨ε,B,b,q,z⟩ := surface u.last o fo m
  refine ⟨min δ (min η ε),A+B,by positivity,by positivity,?_⟩
  intro r hr
  obtain ⟨rδ,r'⟩ := le_min_iff.mp hr.2
  obtain ⟨rη,rε⟩ := le_min_iff.mp r'
  have h := k r ⟨hr.1,rδ⟩ M le_rfl
  have s := y r ⟨hr.1,rη⟩ _ h.first h.balanced.1
  have t := z r ⟨hr.1,rε⟩ _ h.last h.balanced.2
  have l := s.increase p.le hr.1.le (fraction_le v.v.dom.nested hr.1)
  exact ⟨h.tubes,(l.add t).increase (add_nonneg p.le q.le) hr.1.le (pressure J hr.1)⟩

/-- One stress corrects the force, respects each prescribed collar and
is uniformly small compared with the actual interpolated pressure.
The derivative here is in the original reference coordinates. -/
theorem small_stress (P : Profiles J) (o : IsOpen W) (i : faces v ⊆ W) :
    ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ ∀ r ∈ Ioc (0:ℝ) ε, ∃ S : MatrixField,
      Correction J r M S ∧ Tubes P r ∧ (∀ x ∉ W, S x = 0) ∧
      Solves S (P.total r) ∧
      ∀ x e : Space, ‖S x e‖ ≤ M*r*J.pressure r x*‖e‖ ∧
        (‖e‖ ≤ 1 → ‖fderiv ℝ (fun y => S y e) x‖ ≤ M) := by
  obtain ⟨ε,M,p,m,t⟩ := both_faces P o i
  refine ⟨ε,M,p,m,?_⟩
  intro r hr
  obtain ⟨a,g⟩ := t r hr
  obtain ⟨S,h,l,b,d⟩ := g.correction
  exact ⟨S,h,a,b,l,d⟩

theorem solved (P : Profiles J) (o : IsOpen W) (i : faces v ⊆ W) :
    LaunchStress.Solved P W := by
  obtain ⟨ε,M,p,m,t⟩ := small_stress P o i
  refine ⟨ε,M,p,m,?_⟩
  intro r hr
  obtain ⟨S,h,a,b,l,_⟩ := t r hr
  exact ⟨S,h,a,b,fun x _ => l.div x⟩

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
