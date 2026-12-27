/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingOrbitTraceRay
public import PlasmaLean.Design.CircularMovingGraphRegularResponse

/-! # Material derivative from realized weak corrections -/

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


def MaterialTrace (i : CurvedFace) (B Y : Space → Space) (d : X) (g : Label)
    (A : X → VectorModes) (q : Plane) : Prop :=
    ∃ u : Space, HasDerivAt (fun t : ℝ => vectorEval (s := 18) (by norm_num) q (A (t • d))) u 0 ∧
      ∀ e : Plane, ⟪u,fderiv ℝ i.toTestFace.map q e⟫ =
        ⟪Y (i.toTestFace.map q) + fderiv ℝ B (i.toTestFace.map q)
          (i.velocity g q),fderiv ℝ i.toTestFace.map q e⟫

theorem Responds.realized_material (r : Responds D U B work)
    {o : CurvedFace} (resp : RegularResponse D U B i)
    (weak : WeakCross i o U) (off : Disjoint (range o.toTestFace.map) (range i.toTestFace.map))
    (data : WeakDatum U (work d) z) (cy : ContDiff ℝ 1 Y)
    (ey : z.val =ᵐ[volume.restrict U] Y)
    (cd : ContDiff ℝ 2 (D d)) (vac : FaceVacuum i B)
    (pos : ∀ a b, 0 < i.R a b)
    (b : (∀ q, B (i.toTestFace.map q) = i.X (i.toTestFace.map q)) ∨
      (∀ q, B (i.toTestFace.map q) = i.Y (i.toTestFace.map q)))
    (g : FaceRule i U) (reg : LocalRegular C (interior K) B)
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (curl : ∀ x ∈ U ∩ interior K, fieldCurl B x = 0)
    {A : X → VectorModes} (ca : ContDiffAt ℝ 1 A 0)
    {σ : X →L[ℝ] ScalarModes}
    (physical : ∀ᶠ t in 𝓝 (0:X), ∃ (w : gradientSpace U) (Ψ : Space ≃ₜ Space)
      (P : Space → Space) (S : Set Space), WeakCorrection D U B t w ∧ RegularMove Ψ ∧
      PhysicalRegion (Ψ '' U) S (transported Ψ (B + w.val)) P ∧
      range (movedPoint Ψ i) ⊆ interior S ∧ movedPoint Ψ i = i.chart (synthesis 19 (σ t)) ∧
      ∀ q, vectorEval (s := 18) (by norm_num) q (A t) = P (movedPoint Ψ i q))
    (move : ∀ q, D d (i.toTestFace.map q) = i.velocity (synthesis 19 (σ d)) q)
    (q : Plane) (ref : vectorEval (s := 18) (by norm_num) q (A 0) = B (i.toTestFace.map q)) :
    MaterialTrace i B Y d (synthesis 19 (σ d)) A q := by
  obtain ⟨w,_,w0,ev,_⟩ := id r
  have lim : Tendsto (fun t : ℝ => t • d) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => t • d) := continuous_id.smul continuous_const
    simpa only [zero_smul] using h.tendsto 0
  have sol : ∀ᶠ t in 𝓝 (0 : ℝ), WeakCorrection D U B (t • d) (w (t • d)) :=
    (lim.eventually ev).mono fun _ h => (h.1 _).mpr rfl
  have realized : RealizedCoordinates i (w ((0:ℝ) • d)) := by
    obtain ⟨E,_,_,_,J,_,sharp,_⟩ := resp
    rw [zero_smul,w0,← map_zero J]
    exact (sharp 0).realized weak off
  have da : DifferentiableAt ℝ (fun t : ℝ => A (t • d)) 0 := by
    have a := ca.differentiableAt one_ne_zero
    exact DifferentiableAt.comp (0:ℝ) (by simpa using a)
      (differentiableAt_id.smul (differentiableAt_const d))
  refine Responds.spectral_material (D := D) (work := work) (v := fun t => w (t • d))
    (A := fun t => A (t • d)) r sol data cy ey cd vac pos b g reg inc curl realized da ?_ move q
      (by simpa using ref)
  filter_upwards [lim.eventually (physical.and ev)] with t h
  obtain ⟨⟨u,Ψ,P,S,hu,cm,pr,sub,chart,e⟩,uniq⟩ := h
  rw [(uniq.1 _).mp hu] at pr
  exact ⟨Ψ,P,S,cm,pr,sub,by simpa using chart,e⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
