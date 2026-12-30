/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedImbalanceCancel

/-! # The actual pair of pressure contacts, before choosing the layer width -/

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


/-- Reference traces of the *total* fields. The exterior trace agrees on
an open neighbourhood of the closed outer region. The particle current
is still computed from the self-field as the winding is curl-free there. -/
structure Profiles (J : Gaps u) where
  P : Space → Space
  Q : Space → Space
  E : Space → Space
  core : EqOn P v.v.F (closure (inside v))
  shell : EqOn Q v.v.G (closure (outsideRegion v) \ inside v)
  exterior : ∀ x ∈ closure (outsideRegion v), E =ᶠ[𝓝 x] v.H+v.v.correction.Y
  inner : Face (innerFace v) u.f J.F P Q (32-28.8)
  outer : Face (outerFace v) u.g J.G Q E 28.8

theorem profiles (J : Gaps u) : Nonempty (Profiles J) := by
  obtain ⟨Ω,vac,sub,_⟩ := v.wall.pressure.2.2.1
  have inc : closure (outsideRegion v) ⊆ Ω := v.v.inside.trans (interior_subset.trans sub)
  obtain ⟨P,cp,kp,ep⟩ := cut_regular v.v.dom.ci v.v.coreVac.isOpen v.v.dom.first
    (by norm_num) v.v.coreVac.contDiffOn
  obtain ⟨Q,cq,kq,eq⟩ := cut_regular (v.v.dom.co.inter_right v.v.dom.oi.isClosed_compl)
    v.v.shellVac.isOpen v.v.dom.middle (by norm_num) v.v.shellVac.contDiffOn
  obtain ⟨E,ce,ke,ee⟩ := cut_regular v.v.dom.co vac.isOpen inc
    (by norm_num) ((vac.contDiffOn.of_le (show (1:WithTop ℕ∞) ≤ 2 by norm_num)).add
      v.v.correction.cy.contDiffOn)
  have i (x : Space) (h : x ∈ frontier (inside v)) :=
    (eq x ⟨subset_closure (v.v.nested h.1),fun m => h.2
      (mem_interior_iff_mem_nhds.mpr (v.v.dom.oi.mem_nhds m))⟩).self_of_nhds
  have j (x : Space) (h : x ∈ frontier (outsideRegion v)) :=
    (eq x ⟨h.1,fun m => h.2 (mem_interior_iff_mem_nhds.mpr
      (v.v.dom.oo.mem_nhds (v.v.dom.nested m)))⟩).self_of_nhds
  refine ⟨P,Q,E,fun x h => (ep x h).self_of_nhds,fun x h => (eq x h).self_of_nhds,
    ee,⟨u.first,J.first,cp,cq,kp,kq,?_,?_⟩,⟨u.last,J.last,cq,ce,kq,ke,?_,?_⟩⟩
  · intro x h
    rw [(ep x h.1).self_of_nhds,i x h]
    exact first u h
  · intro x h
    rw [(ep x h.1).self_of_nhds,i x h]
    exact J.first_trace h
  · intro x h
    rw [j x h,(ee x h.1).self_of_nhds]
    exact last u h
  intro x h
  rw [j x h,(ee x h.1).self_of_nhds]
  exact J.last_trace h

end Residual

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
