/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalGround
public import PlasmaLean.Design.CircularMovingGraphAuditNormalPressure

/-! # One realization of all four traces and their normal graph labels -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Frequency CoilControl CoilControl.SmoothBoundary
open CurvedFace
open scoped RealInnerProductSpace
open AmbientShift
open scoped ContDiff

open Metric

namespace TraceAudit

variable {i o : CurvedFace} {U V K L : Set Space} {F G H : Space → Space}
    {D : SurfacePair →ₗ[ℝ] (Space → Space)}

def Witness (D : SurfacePair →ₗ[ℝ] (Space → Space)) (U : Set Space)
    (B : Space → Space) (i : CurvedFace) (A : SurfacePair → VectorModes)
    (t : SurfacePair) (x : ScalarModes) : Prop :=
    ∃ (w : gradientSpace U) (Ψ : Space ≃ₜ Space)
      (P : Space → Space) (S : Set Space), WeakCorrection D U B t w ∧ RegularMove Ψ ∧
      PhysicalRegion (Ψ '' U) S (transported Ψ (B + w.val)) P ∧
      range (movedPoint Ψ i) ⊆ interior S ∧ movedPoint Ψ i = i.normalChart (synthesis 19 x) ∧
      ∀ q, vectorEval (s := 18) (by norm_num) q (A t) = P (movedPoint Ψ i q)


theorem Ground.witnesses {A B C E : SurfacePair → VectorModes}
    (g : Ground i o D K L F G H A B C E) (b : Base i o U V K F G H)
    (lift : Deformation i o K L D) :
  ∀ᶠ x in 𝓝 (0 : SurfacePair),
      Witness D (core i.R i.z) F i A x x.1 ∧
      Witness D (core o.R o.z \ core i.R i.z) G i B x x.1 ∧
      Witness D (core o.R o.z \ core i.R i.z) G o C x x.2 ∧
      Witness D (core o.R o.z)ᶜ H o E x x.2 := by
  have oi := b.oi
  have oo := b.oo
  have nest := b.nest
  unfold Ground at g
  filter_upwards [g] with x ex
  obtain ⟨Φ,e,h,u,v,w,hu,hv,hw,_,S,P,Q,R,_,_,inc,_,hp,hq,hr,_,_,_,_,a₁,a₂,a₃,a₄⟩ := ex
  have si : range (movedPoint Φ i) ⊆ interior S := by
    rintro _ ⟨q,rfl⟩
    have m : i.toTestFace.map q ∈ closure (core i.R i.z) := by
      rw [i.closure_core_eq oi]
      exact .inr (mem_range_self _)
    exact inc (subset_closure (mem_image_of_mem Φ (nest m)))
  have so : range (movedPoint Φ o) ⊆ interior S := by
    rintro _ ⟨q,rfl⟩
    apply inc
    rw [← Φ.image_closure,o.closure_core_eq oo]
    exact mem_image_of_mem Φ (.inr (mem_range_self q))
  have ci : movedPoint Φ i = i.normalChart (synthesis 19 x.1) :=
    funext fun q => (e _).trans (by rw [lift.first]; rfl)
  have co : movedPoint Φ o = o.normalChart (synthesis 19 x.2) :=
    funext fun q => (e _).trans (by rw [lift.second]; rfl)
  exact ⟨⟨u,Φ,P,S,hu,h,hp,si,ci,a₁⟩,⟨v,Φ,Q,S,hv,h,hq,si,ci,a₂⟩,
    ⟨v,Φ,Q,S,hv,h,hq,so,co,a₃⟩,⟨w,Φ,R,S,hw,h,hr,so,co,a₄⟩⟩


end TraceAudit

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
