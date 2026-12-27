/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitTraceObservation
public import PlasmaLean.Design.CircularMovingTangentDerivative

/-! # Material derivative of a Cartesian observation along a graph ray -/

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
  {D : X →ₗ[ℝ] (Space → Space)} {L : Set Space}

open PhaseData Frequency CoilControl.SmoothBoundary

open CoilControl

open Fields.QSRank AmbientShift
open scoped ShapeCoefficient

open CoilControl.Newtonian Newtonian.Smooth

variable {Ψ : Space ≃ₜ Space} {K : Set Space}

variable {i : CurvedFace} {e : Plane} {v : ℝ → gradientSpace U}
    {work : X → (Space → Space) → ℝ} {d : X} {z : gradientSpace U}
    {C : Set Space} {Y : Space → Space} {y : ℝ → ScalarModes} {y' : ScalarModes}


theorem Responds.spectral_material (r : Responds D U B work)
    (sol : ∀ᶠ t in 𝓝 (0 : ℝ), WeakCorrection D U B (t • d) (v t))
    (data : WeakDatum U (work d) z) (cy : ContDiff ℝ 1 Y)
    (ey : z.val =ᵐ[volume.restrict U] Y)
    (cd : ContDiff ℝ 2 (D d)) (vac : FaceVacuum i B)
    (pos : ∀ a b, 0 < i.R a b)
    (b : (∀ q, B (i.toTestFace.map q) = i.X (i.toTestFace.map q)) ∨
      (∀ q, B (i.toTestFace.map q) = i.Y (i.toTestFace.map q)))
    (g : FaceRule i U) (reg : LocalRegular C (interior K) B)
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (curl : ∀ x ∈ U ∩ interior K, fieldCurl B x = 0)
    (realized : RealizedCoordinates i (v 0))
    {A : ℝ → VectorModes} (da : DifferentiableAt ℝ A 0)
    {x : ScalarModes} (physical : ∀ᶠ t in 𝓝 (0:ℝ), ∃ (Ψ : Space ≃ₜ Space)
      (P : Space → Space) (S : Set Space), RegularMove Ψ ∧
      PhysicalRegion (Ψ '' U) S (transported Ψ (B + (v t).val)) P ∧
      range (movedPoint Ψ i) ⊆ interior S ∧ movedPoint Ψ i = i.chart (synthesis 19 (t • x)) ∧
      ∀ q, vectorEval (s := 18) (by norm_num) q (A t) = P (movedPoint Ψ i q))
    (move : ∀ q, D d (i.toTestFace.map q) = i.velocity (synthesis 19 x) q)
    (q : Plane) (ref : vectorEval (s := 18) (by norm_num) q (A 0) = B (i.toTestFace.map q)) :
    ∃ u : Space, HasDerivAt (fun t => vectorEval (s := 18) (by norm_num) q (A t)) u 0 ∧
      ∀ e : Plane, ⟪u,fderiv ℝ i.toTestFace.map q e⟫ =
        ⟪Y (i.toTestFace.map q) + fderiv ℝ B (i.toTestFace.map q)
          (i.velocity (synthesis 19 x) q),fderiv ℝ i.toTestFace.map q e⟫ := by
  have der := ((vectorEval (s := 18) (by norm_num) q).differentiableAt.comp (0:ℝ) da).hasDerivAt
  exact ⟨_,der,r.tangential_material sol data cy ey g reg inc cd move vac ref der
    (spectral_rows i pos b g reg inc curl realized da physical q)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
