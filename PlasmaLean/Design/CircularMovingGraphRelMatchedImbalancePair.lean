/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceEstimates

/-! # Simultaneous estimates on the two device layers -/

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
variable {n X Y Z : Space} {p t : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}


namespace Profiles
variable (P : Profiles J)

def innerForce (r : ℝ) :=
  force (innerFace v) u.f J.F P.P P.Q (32-28.8) r

def outerForce (r : ℝ) :=
  force (outerFace v) u.g J.G P.Q P.E 28.8 r

def total (r : ℝ) := P.innerForce r + P.outerForce r

theorem estimates :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r ∈ Ioc (0:ℝ) ε, ∀ M ≥ C,
      Estimates (innerFace v) r M (P.innerForce r) ∧
      Estimates (outerFace v) r M (P.outerForce r) := by
  obtain ⟨δ,A,i,j,f⟩ := P.inner.estimates
  obtain ⟨η,B,l,_,g⟩ := P.outer.estimates
  refine ⟨min δ η,max A B,lt_min i l,lt_max_of_lt_left j,?_⟩
  intro r h M m
  exact ⟨f r ⟨h.1,h.2.trans (min_le_left _ _)⟩ M ((max_le_iff.mp m).1),
    g r ⟨h.1,h.2.trans (min_le_right _ _)⟩ M ((max_le_iff.mp m).2)⟩

theorem smooth (h : 0 < r) : ContDiff ℝ ∞ (P.total r) :=
  (P.inner.regular h).add (P.outer.regular h)

theorem compact (h : 0 < r) : HasCompactSupport (P.total r) :=
  (P.inner.support h).add (P.outer.support h)

theorem off (h : 0 < r) (x : Space) (m : x ∉ cthickening r (faces v)) : P.total r x = 0 := by
  rw [faces,cthickening_union,mem_union,not_or] at m
  obtain ⟨i,j⟩ := m
  rw [total,Pi.add_apply,innerForce,outerForce,P.inner.off h i,P.outer.off h j,zero_add]

end Profiles

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
