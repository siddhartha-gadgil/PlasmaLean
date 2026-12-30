/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceBalanced

/-! # Two admissible force loads with a common radius and size bound -/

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
variable {x : Space}
open Forms
namespace Residual
variable {n X Y Z : Space} {p : ℝ}
variable {O : Set Space} {b : Surface O} {d g : Space → ℝ}
variable {A B : Space → Space} {μ : Measure Space}
variable {P : Profiles J}


/-- Common input for the symmetric stress correction. Neither balance
condition needs to be imposed on the device in addition to its original
equilibrium. -/
structure Ready (P : Profiles J) (r K : ℝ) : Prop where
  tubes : Tubes P r
  balanced : Ray.Balanced (P.innerForce r) ∧ Ray.Balanced (P.outerForce r)
  first : Estimates (innerFace v) r K (P.innerForce r)
  last : Estimates (outerFace v) r K (P.outerForce r)
  divergence : ∀ x ∈ closure v.W, ∀ e,
    fieldDiv (fun y => stress J r y e) x = ⟪P.total r x,e⟫

theorem Profiles.ready (P : Profiles J) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ r ∈ Ioc (0:ℝ) ε, ∀ M ≥ C, Ready P r M := by
  obtain ⟨δ,i,f⟩ := P.tubes
  obtain ⟨η,C,j,k,g⟩ := P.estimates
  refine ⟨min δ η,C,lt_min i j,k,?_⟩
  intro r h M l
  have a := f r ⟨h.1,h.2.trans (min_le_left _ _)⟩
  obtain ⟨m,n⟩ := g r ⟨h.1,h.2.trans (min_le_right _ _)⟩ M l
  exact ⟨a,a.balanced,m,n,fun _ hx => a.divergence hx⟩

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
