/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitTraceObservation
public import PlasmaLean.Design.CircularMovingGraphNormalized
public import PlasmaLean.Design.CircularMovingOrbitDomain

/-! # Differentiable Cartesian traces from regular gradient solutions -/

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

theorem smooth_measurement (i : CurvedFace)
    (b : (∀ q, B (i.toTestFace.map q) = i.X (i.toTestFace.map q)) ∨
      (∀ q, B (i.toTestFace.map q) = i.Y (i.toTestFace.map q)))
    (g : FaceRule i U) (reg : LocalRegular C (interior K) B)
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (curl : ∀ x ∈ U ∩ interior K, fieldCurl B x = 0)
    (J : Z →L[ℝ] gradientSpace U) (r : ∀ z, RealizedCoordinates i (J z))
    (sharp : ∀ z, SharpCoordinates i (J z)) (e : Plane) :
    ∃ A : Z → ScalarModes, ContDiff ℝ 1 A ∧ synthesis 18 (A 0) = tangentValue i e B ∧
      ∀ z, ∀ (Ψ : Space ≃ₜ Space) (S : Set Space) (P : Space → Space),
      RegularMove Ψ → PhysicalRegion (Ψ '' U) S (transported Ψ (B + (J z).val)) P →
      range (movedPoint Ψ i) ⊆ interior S →
      ∀ q, synthesis 18 (A z) q = ⟪P (movedPoint Ψ i q),fderiv ℝ (movedPoint Ψ i) q e⟫ := by
  obtain ⟨T,_⟩ := r 0 e
  obtain ⟨L,hL⟩ := Presented.spectral_observation (s := 18) (by norm_num)
    (fun k => (T.coeff k).comp J) (fun z => sharp z e T)
  obtain ⟨u,hu⟩ := tangent_spectral i e b
  refine ⟨fun z => L z + u,L.contDiff.add contDiff_const,?_,?_⟩
  · simpa only [map_zero,zero_add] using hu
  intro z Ψ S P h p sub q
  obtain ⟨w,hw⟩ := (r z).physical g h p sub reg inc curl e
  have eq : synthesis 18 (L z) = synthesis 18 w := by
    apply realLoad_unique (synthesis_continuous (by norm_num) _) (synthesis_periodic _)
      (synthesis_continuous (by norm_num) _) (synthesis_periodic _)
    funext k
    rw [hL,hw,g.physical_coeff h p sub reg inc curl T k]
    rfl
  change evaluate (s := 18) (by norm_num) q (L z + u) = _
  rw [map_add]
  change synthesis 18 (L z) q + synthesis 18 u q = _
  rw [eq,hw,hu,correctionTrace,sub_add_cancel]

theorem smooth_trace (i : CurvedFace) (pos : ∀ a b, 0 < i.R a b)
    (b : (∀ q, B (i.toTestFace.map q) = i.X (i.toTestFace.map q)) ∨
      (∀ q, B (i.toTestFace.map q) = i.Y (i.toTestFace.map q)))
    (g : FaceRule i U) (reg : LocalRegular C (interior K) B)
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (curl : ∀ x ∈ U ∩ interior K, fieldCurl B x = 0)
    (J : Z →L[ℝ] gradientSpace U) (r : ∀ z, RealizedCoordinates i (J z))
    (sharp : ∀ z, SharpCoordinates i (J z)) :
    ∃ A : ScalarModes × Z → VectorModes, ContDiffAt ℝ 1 A 0 ∧
      (∀ q, vectorEval (s := 18) (by norm_num) q (A 0) = B (i.toTestFace.map q)) ∧
      ∀ᶠ x in 𝓝 (0 : ScalarModes), ∀ z, ∀ (Ψ : Space ≃ₜ Space) (S : Set Space) (P : Space → Space),
      RegularMove Ψ → PhysicalRegion (Ψ '' U) S (transported Ψ (B + (J z).val)) P →
      range (movedPoint Ψ i) ⊆ interior S → movedPoint Ψ i = i.chart (synthesis 19 x) →
      (∀ q, ⟪P (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0) →
      ∀ q, vectorEval (s := 18) (by norm_num) q (A (x,z)) = P (movedPoint Ψ i q) := by
  obtain ⟨a,ca,a0,ea⟩ := smooth_measurement i b g reg inc curl J r sharp (1,0)
  obtain ⟨d,cd,d0,ed⟩ := smooth_measurement i b g reg inc curl J r sharp (0,1)
  obtain ⟨D,E,cD,cE,ev⟩ := chart_dual i pos
  refine ⟨fun p => rebuild D E p.1 (a p.2) (d p.2),?_,?_,?_⟩
  · exact rebuild_smooth cD cE contDiffAt_fst rfl
      (ca.comp contDiff_snd).contDiffAt (cd.comp contDiff_snd).contDiffAt
  · have z := ev.self_of_nhds (B ∘ i.toTestFace.map) (a 0) (d 0)
    rw [i.chart_zero (s := 19) (by norm_num)] at z
    refine z (fun q => ?_) (congrFun a0) (congrFun d0)
    rcases b with t|t
    · exact ⟨i.U q,(i.components.1 q).trans (t q).symm⟩
    exact ⟨i.V q,(i.components.2 q).trans (t q).symm⟩
  filter_upwards [ev] with x hx z Ψ S P h p sub mov tan
  apply hx (P ∘ movedPoint Ψ i)
  · intro q
    rw [← mov]
    exact h.tangent_vector i q (tan q)
  · intro q
    rw [← mov]
    exact ea z Ψ S P h p sub q
  · intro q
    rw [← mov]
    exact ed z Ψ S P h p sub q

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
