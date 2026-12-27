/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSmoothTrace

/-! # Uniform tangential measurements of incident increments -/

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
variable {B V : Space → Space} {U : Set Space}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  (D : X →ₗ[ℝ] (Space → Space)) {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

variable {W : Space → Space} {i : CurvedFace} {e : Plane} {Ω : Set Space}



variable {C S : Set Space} {v : gradientSpace U} {P : Space → Space}


variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem measurement_operator (i : CurvedFace) (F : G → Space → Space)
    (g : FaceRule i U) (reg : ∀ w, LocalRegular C (interior K) (F w))
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (curl : ∀ w, ∀ x ∈ U ∩ interior K, fieldCurl (F w) x = 0)
    (J : Z →L[ℝ] gradientSpace U) (r : ∀ z, RealizedCoordinates i (J z))
    (sharp : ∀ z, SharpCoordinates i (J z))
    (v : X → G →L[ℝ] Z) (cv : ContDiffAt ℝ 1 v 0) (zv : v 0 = 0)
    (e : Plane) (R : G →L[ℝ] ScalarModes) (hr : ∀ w, synthesis 18 (R w) = tangentValue i e (F w)) :
    ∃ A : X → G →L[ℝ] ScalarModes, ContDiffAt ℝ 1 A 0 ∧
      (∀ w, synthesis 18 (A 0 w) = tangentValue i e (F w)) ∧
      ∀ x w, ∀ (Ψ : Space ≃ₜ Space) (S : Set Space) (P : Space → Space),
      RegularMove Ψ → PhysicalRegion (Ψ '' U) S (transported Ψ (F w + (J (v x w)).val)) P →
      range (movedPoint Ψ i) ⊆ interior S →
      ∀ q, synthesis 18 (A x w) q = ⟪P (movedPoint Ψ i q),fderiv ℝ (movedPoint Ψ i) q e⟫ := by
  obtain ⟨T,_⟩ := r 0 e
  obtain ⟨L,hL⟩ := Presented.spectral_observation (s := 18) (by norm_num)
    (fun k => (T.coeff k).comp J) (fun z => sharp z e T)
  refine ⟨fun x => L.comp (v x) + R,(contDiffAt_const.clm_comp cv).add contDiffAt_const,?_,?_⟩
  · intro w
    simpa [zv] using hr w
  intro x t Ψ S P h p sub q
  let z := v x t
  obtain ⟨w,hw⟩ := (r z).physical g h p sub (reg t) inc (curl t) e
  have eq : synthesis 18 (L z) = synthesis 18 w := by
    apply realLoad_unique (synthesis_continuous (by norm_num) _) (synthesis_periodic _)
      (synthesis_continuous (by norm_num) _) (synthesis_periodic _)
    funext k
    rw [hL,hw,g.physical_coeff h p sub (reg t) inc (curl t) T k]
    rfl
  change evaluate (s := 18) (by norm_num) q (L z + R t) = _
  rw [map_add]
  change synthesis 18 (L z) q + synthesis 18 (R t) q = _
  rw [eq,hw,hr,correctionTrace,sub_add_cancel]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
