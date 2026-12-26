/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSmoothTrace

/-! # Recovering smooth traces from the weak equation in angular norms -/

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


def RegularResponse (D : X →ₗ[ℝ] (Space → Space)) (U : Set Space)
    (B : Space → Space) (i : CurvedFace) :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
    (J : E →L[ℝ] gradientSpace U) (v : X → E),
    (∀ z, SharpCoordinates i (J z)) ∧ ContDiffAt ℝ 1 v 0 ∧ v 0 = 0 ∧
    ∀ᶠ x in 𝓝 (0 : X), ∀ u, WeakCorrection D U B x u → u = J (v x)

theorem RegularResponse.trace {o : CurvedFace} (resp : RegularResponse D U B i)
    (weak : WeakCross i o U) (off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map))
    (pos : ∀ a b, 0 < i.R a b)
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
      range (movedPoint Ψ i) ⊆ interior S → movedPoint Ψ i = i.chart (synthesis 19 (σ x)) →
      (∀ q, ⟪P (movedPoint Ψ i q),movedNormal Ψ i q⟫ = 0) →
      ∀ q, vectorEval (s := 18) (by norm_num) q (A x) = P (movedPoint Ψ i q) := by
  obtain ⟨E,_,_,_,J,v,sharp,cv,z,ev⟩ := resp
  obtain ⟨A,c,a,h⟩ := smooth_trace i pos b g reg inc curl J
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
