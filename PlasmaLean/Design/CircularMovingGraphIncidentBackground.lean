/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphIncidentHarmonic
public import PlasmaLean.Design.CircularMovingGraphIncidentNeumannOperator
public import PlasmaLean.Design.CircularMovingGraphIncidentEvaluation
public import PlasmaLean.Design.CircularMovingGraphPointwiseIncident

/-! # Constructing the entire reference family from vacuum fields -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient ContDiff

variable {D : SurfacePair →ₗ[ℝ] (Space → Space)} {i o : CurvedFace}
    {L : Set Space}


variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
theorem incident_background (i o : CurvedFace)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (co : IsCompact (closure (core o.R o.z)))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    {K : Set Space} (inside : closure (core o.R o.z) ⊆ interior K)
    (I : G → Space → Space)
    (vac : ∀ w, VacuumField (interior K) (I w))
    (obs : ∀ x ∈ interior K, ∃ R : G →L[ℝ] Space, ∀ w, R w = I w x) :
    ∃ a : G → HarmonicSide (core o.R o.z)ᶜ,
      (∀ w, MemLp (a w).Y 2 (volume.restrict (core o.R o.z)ᶜ)) ∧
      (∀ w, Reference19 (core o.R o.z)ᶜ (interior K) (I w + (a w).Y)) ∧
      (∀ w x, x ∈ (core o.R o.z)ᶜ ∩ interior K → fieldCurl (I w + (a w).Y) x = 0) ∧
      (∀ w x, x ∈ (core o.R o.z)ᶜ ∩ interior K → fieldDiv (I w + (a w).Y) x = 0) ∧
      (∀ x ∈ (core o.R o.z)ᶜ ∩ interior K, ∃ R : G →L[ℝ] Space,
        ∀ w, R w = (I w + (a w).Y) x) ∧
      ∀ w q, ∃ y, fderiv ℝ o.toTestFace.map q y = (I w + (a w).Y) (o.toTestFace.map q) := by
  have ro : range o.toTestFace.map ⊆ closure (core o.R o.z) := by
    rw [o.closure_core_eq oo]
    exact subset_union_right
  obtain ⟨T,ht⟩ := incident_neumann_operator o oo co inside I vac
    (fun q => obs _ (inside (ro (mem_range_self q))))
  choose a ca ma ea ta using fun w => incident_harmonic i o oi oo co nest inside (vac w) (ht w)
  have ext := exterior_closed o oo
  refine ⟨a,ma,?_,?_,?_,?_,ta⟩
  · intro w
    exact ⟨interior K,isOpen_interior,inter_subset_right,
      (show ContDiffOn ℝ 19 (I w) (interior K) from
        fun x hx => ((vac w).analyticOnNhd x hx).contDiffAt.contDiffWithinAt).add
          (ca w).contDiffOn⟩
  · intro w x hx
    have id (A : Space → Space) : fieldCurl A x = curlCLM (fderiv ℝ A x) := by
      rw [fieldCurl,Forms.curlOp_eq_curl]
      rfl
    have r : x ∈ closure (interior (core o.R o.z)ᶜ) := ext.symm ▸ hx.1
    have ez : fieldCurl (a w).Y x = 0 := rep_curl (a w).cy (ea w).symm r
    rw [id,fderiv_add ((vac w).analyticOnNhd x hx.2).differentiableAt
      ((a w).cy.differentiable one_ne_zero x),map_add,← id,← id,
      (vac w).curl_eq_zero x hx.2,ez,add_zero]
  · intro w x hx
    have e : fieldDiv (I w + (a w).Y) x = fieldDiv (I w) x + fieldDiv (a w).Y x := by
      rw [fieldDiv,fderiv_add ((vac w).analyticOnNhd x hx.2).differentiableAt
        ((a w).cy.differentiable one_ne_zero x)]
      simp [fieldDiv,divOp,Finset.sum_add_distrib]
    rw [e,(vac w).div_eq_zero x hx.2,(a w).harm x hx.1,add_zero]
  · intro x hx
    obtain ⟨R,r⟩ := obs x hx.2
    obtain ⟨S,s⟩ := incident_evaluation T (fun w => (a w).Y) (fun w => (ca w).continuous)
      ea x (by rw [ext]; exact hx.1)
    exact ⟨R+S,fun w => by simp [r,s]⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
