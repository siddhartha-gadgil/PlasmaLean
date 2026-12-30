/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalTrace
public import PlasmaLean.Design.CircularMovingGraphTraceOperator

public import PlasmaLean.Design.CircularMovingGraphMeasurementOperator
public import PlasmaLean.Design.CircularMovingGraphRebuildOperator

/-! # The trace operator on normal graphs with a variable incident field -/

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

theorem normal_trace_operator (i : CurvedFace) (F : G → Space → Space)
    (g : FaceRule i U) (reg : ∀ w, LocalRegular C (interior K) (F w))
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (curl : ∀ w, ∀ x ∈ U ∩ interior K, fieldCurl (F w) x = 0)
    (J : Z →L[ℝ] gradientSpace U) (r : ∀ z, RealizedCoordinates i (J z))
    (sharp : ∀ z, SharpCoordinates i (J z))
    (v : X → G →L[ℝ] Z) (cv : ContDiffAt ℝ 1 v 0) (zv : v 0 = 0)
    (σ : X →L[ℝ] ScalarModes)
    (ref : ∀ e, ∃ R : G →L[ℝ] ScalarModes, ∀ w, synthesis 18 (R w) = tangentValue i e (F w))
    (tan : ∀ w q, ∃ y, fderiv ℝ i.toTestFace.map q y = F w (i.toTestFace.map q)) :
    ∃ T : X → G →L[ℝ] VectorModes, ContDiffAt ℝ 1 T 0 ∧
      (∀ w q, vectorEval (s := 18) (by norm_num) q (T 0 w) = F w (i.toTestFace.map q)) ∧
      ∀ᶠ x in 𝓝 (0 : X), ∀ w, ∀ (Ψ : Space ≃ₜ Space) (S : Set Space) (P : Space → Space),
      RegularMove Ψ → PhysicalRegion (Ψ '' U) S (transported Ψ (F w + (J (v x w)).val)) P →
      range (movedPoint Ψ i) ⊆ interior S → movedPoint Ψ i = i.normalChart (synthesis 19 (σ x)) →
      (∀ q, ⟪P (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0) →
      ∀ q, vectorEval (s := 18) (by norm_num) q (T x w) = P (movedPoint Ψ i q) := by
  obtain ⟨R,hR⟩ := ref (1,0)
  obtain ⟨S,hS⟩ := ref (0,1)
  obtain ⟨a,ca,a0,ea⟩ := measurement_operator i F g reg inc curl J r sharp v cv zv (1,0) R hR
  obtain ⟨b,cb,b0,eb⟩ := measurement_operator i F g reg inc curl J r sharp v cv zv (0,1) S hS
  obtain ⟨D,E,cD,cE,ev⟩ := normal_dual i
  obtain ⟨T,cT,t⟩ := rebuild_operator cD cE σ ca cb
  refine ⟨T,cT,?_,?_⟩
  · intro w q
    rw [t,map_zero]
    have base := ev.self_of_nhds (F w ∘ i.toTestFace.map) (a 0 w) (b 0 w)
    rw [i.normalChart_zero] at base
    exact base (tan w) (congrFun (a0 w)) (congrFun (b0 w)) q
  have lim : Tendsto σ (𝓝 0) (𝓝 0) := by simpa using σ.continuous.tendsto 0
  filter_upwards [lim.eventually ev] with x hx w Ψ S P h p sub mov ht
  rw [t]
  apply hx (P ∘ movedPoint Ψ i)
  · intro q
    rw [← mov]
    exact h.tangent_vector i q (ht q)
  · intro q
    rw [← mov]
    exact ea x w Ψ S P h p sub q
  · intro q
    rw [← mov]
    exact eb x w Ψ S P h p sub q

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
