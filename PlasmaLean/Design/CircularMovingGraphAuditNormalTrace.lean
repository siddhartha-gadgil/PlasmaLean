/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalChart
public import PlasmaLean.Design.CircularMovingGraphRegularResponse

public import PlasmaLean.Design.CircularMovingOrbitTraceObservation
public import PlasmaLean.Design.CircularMovingGraphNormalized
public import PlasmaLean.Design.CircularMovingOrbitDomain

/-! # Recovering the trace from its two tangential components in normal labels -/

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

theorem normal_dual (i : CurvedFace) :
    ∃ D E : ScalarModes → VectorModes, ContDiffAt ℝ 1 D 0 ∧ ContDiffAt ℝ 1 E 0 ∧
    ∀ᶠ x in 𝓝 (0 : ScalarModes), ∀ (Y : Plane → Space) (a b : ScalarModes),
      (∀ q, Y q ∈ range (fderiv ℝ (i.normalChart (synthesis 19 x)) q)) →
      (∀ q, synthesis 18 a q = ⟪Y q,fderiv ℝ (i.normalChart (synthesis 19 x)) q (1,0)⟫) →
      (∀ q, synthesis 18 b q = ⟪Y q,fderiv ℝ (i.normalChart (synthesis 19 x)) q (0,1)⟫) →
      ∀ q, vectorEval (s := 18) (by norm_num) q (rebuild D E x a b) = Y q := by
  obtain ⟨A,ca,ea⟩ := i.normalChart_tangent (1,0)
  obtain ⟨B,cb,eb⟩ := i.normalChart_tangent (0,1)
  obtain ⟨D,E,cd,ce,ev⟩ := dual_frame (s := 18) (by norm_num) i A B ca.contDiffAt cb.contDiffAt
    (fun q => by rw [ea,i.normalChart_zero])
    (fun q => by rw [eb,i.normalChart_zero])
  refine ⟨D,E,cd,ce,?_⟩
  filter_upwards [ev] with x hx Y a b t ha hb q
  rw [rebuild,map_add,modeScale_eval,modeScale_eval]
  have u : evaluate (s := 18) (by norm_num) q a = _ := ha q
  have w : evaluate (s := 18) (by norm_num) q b = _ := hb q
  rw [u,w]
  obtain ⟨v,hv⟩ := t q
  rw [← hv]
  exact hx q _ (ea x q).symm (eb x q).symm v


theorem normal_trace (i : CurvedFace)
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
      range (movedPoint Ψ i) ⊆ interior S → movedPoint Ψ i = i.normalChart (synthesis 19 x) →
      (∀ q, ⟪P (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0) →
      ∀ q, vectorEval (s := 18) (by norm_num) q (A (x,z)) = P (movedPoint Ψ i q) := by
  obtain ⟨a,ca,a0,ea⟩ := smooth_measurement i b g reg inc curl J r sharp (1,0)
  obtain ⟨d,cd,d0,ed⟩ := smooth_measurement i b g reg inc curl J r sharp (0,1)
  obtain ⟨D,E,cD,cE,ev⟩ := normal_dual i
  refine ⟨fun p => rebuild D E p.1 (a p.2) (d p.2),?_,?_,?_⟩
  · exact rebuild_smooth cD cE contDiffAt_fst rfl
      (ca.comp contDiff_snd).contDiffAt (cd.comp contDiff_snd).contDiffAt
  · have z := ev.self_of_nhds (B ∘ i.toTestFace.map) (a 0) (d 0)
    rw [i.normalChart_zero] at z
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

theorem RegularResponse.normalTrace {o : CurvedFace} (resp : RegularResponse D U B i)
    (weak : WeakCross i o U) (off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map))

    (b : (∀ q, B (i.toTestFace.map q) = i.X (i.toTestFace.map q)) ∨
      (∀ q, B (i.toTestFace.map q) = i.Y (i.toTestFace.map q)))
    (g : FaceRule i U) (reg : LocalRegular C (interior K) B)
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (curl : ∀ x ∈ U ∩ interior K, fieldCurl B x = 0)
    (σ : X →L[ℝ] ScalarModes) :
    ∃ A : X → VectorModes, ContDiffAt ℝ 1 A 0 ∧
      (∀ q, vectorEval (s := 18) (by norm_num) q (A 0) = B (i.toTestFace.map q)) ∧
      ∀ᶠ x in 𝓝 (0 : X), ∀ u, WeakCorrection D U B x u →
      ∀ (Ψ : Space ≃ₜ Space) (S : Set Space) (P : Space → Space),
      RegularMove Ψ → PhysicalRegion (Ψ '' U) S (transported Ψ (B + u.val)) P →
      range (movedPoint Ψ i) ⊆ interior S → movedPoint Ψ i = i.normalChart (synthesis 19 (σ x)) →
      (∀ q, ⟪P (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0) →
      ∀ q, vectorEval (s := 18) (by norm_num) q (A x) = P (movedPoint Ψ i q) := by
  obtain ⟨E,_,_,_,J,v,sharp,cv,z,ev⟩ := resp
  obtain ⟨A,c,a,h⟩ := normal_trace i b g reg inc curl J
    (fun t => (sharp t).realized weak off) sharp
  have cz : ContDiffAt ℝ 1 A (σ 0,v 0) := by rw [map_zero,z]; exact c
  refine ⟨fun x => A (σ x,v x),cz.comp 0 (σ.contDiff.contDiffAt.prodMk cv),?_,?_⟩
  · simp only [map_zero,z]
    exact a
  have t : Tendsto σ (𝓝 0) (𝓝 0) := by simpa using σ.continuous.tendsto 0
  filter_upwards [ev,t.eventually h] with x hx hy u sol
  rw [hx u sol]
  exact hy (v x)


end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
