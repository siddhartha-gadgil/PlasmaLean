/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalGround
public import PlasmaLean.Design.CircularMovingOrbitTraceObservation

/-! # Tangential measurements along a ray of normal displacements -/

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

def normalRateMap (i : CurvedFace) (g : Label) : Map3 := fun q => g q • i.N q

theorem normal_value (i : CurvedFace) (g : Label) (q : Plane) :
    ⟪normalRateMap i g q,i.N q⟫ = g q := by
  rw [normalRateMap,real_inner_smul_left,real_inner_self_eq_norm_sq,i.unit]
  ring

theorem normal_curve (i : CurvedFace) (x : ScalarModes) (t : ℝ) :
    i.normalChart (synthesis 19 (t • x)) = i.toTestFace.map + t • normalRateMap i (synthesis 19 x) := by
  funext q
  simp only [CurvedFace.normalChart,normalRateMap,Pi.add_apply,Pi.smul_apply,
    ← evaluate_apply (s := 19) (by norm_num) q,map_smul,smul_eq_mul,mul_smul]

private theorem spectral_dot_curve (hs : 4 ≤ (18:ℕ)) {A : ℝ → VectorModes}
    (da : DifferentiableAt ℝ A 0) {F : ScalarModes → VectorModes}
    (cf : ContDiff ℝ 1 F) (x u : ScalarModes) :
    DifferentiableAt ℝ (fun t : ℝ => vectorDot hs (A t) (F (t • x)) - u) 0 := by
  have d : DifferentiableAt ℝ (fun t : ℝ => t • x) 0 :=
    ((hasDerivAt_id' (0:ℝ)).smul_const x).differentiableAt
  have a : DifferentiableAt ℝ (fun t => vectorDot hs (A t)) 0 :=
    (vectorDot hs).differentiableAt.comp (0:ℝ) da
  exact (a.clm_apply ((cf.differentiable one_ne_zero _).comp (0:ℝ) d)).sub
    (differentiableAt_const u)

theorem normal_rows (i : CurvedFace)
    (b : (∀ q, B (i.toTestFace.map q) = i.X (i.toTestFace.map q)) ∨
      (∀ q, B (i.toTestFace.map q) = i.Y (i.toTestFace.map q)))
    (g : FaceRule i U) (reg : LocalRegular C (interior K) B)
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (curl : ∀ x ∈ U ∩ interior K, fieldCurl B x = 0)
    {w : ℝ → gradientSpace U} (realized : RealizedCoordinates i (w 0))
    {A : ℝ → VectorModes} (da : DifferentiableAt ℝ A 0)
    {x : ScalarModes} (physical : ∀ᶠ t in 𝓝 (0:ℝ), ∃ (Ψ : Space ≃ₜ Space)
      (P : Space → Space) (S : Set Space), RegularMove Ψ ∧
      PhysicalRegion (Ψ '' U) S (transported Ψ (B + (w t).val)) P ∧
      range (movedPoint Ψ i) ⊆ interior S ∧ movedPoint Ψ i = i.normalChart (synthesis 19 (t • x)) ∧
      ∀ q, vectorEval (s := 18) (by norm_num) q (A t) = P (movedPoint Ψ i q))
    (q e : Plane) :
    ∃ (T : TangentialTrace U (coordinate i e))
      (y : ℝ → ScalarModes) (y' : ScalarModes), HasDerivAt y y' 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (∀ k, realLoad (synthesis 18 (y t)) k = T.coeff k (w t)) ∧
        synthesis 18 (y t) q = ⟪vectorEval (s := 18) (by norm_num) q (A t),
          fderiv ℝ (i.toTestFace.map + t • normalRateMap i (synthesis 19 x)) q e⟫ -
          tangentValue i e B q := by
  have hs : 4 ≤ (18:ℕ) := by norm_num
  obtain ⟨T,_⟩ := realized e
  obtain ⟨F,cf,ef⟩ := i.normalChart_tangent e
  obtain ⟨u,hu⟩ := tangent_spectral i e b
  let y := fun t : ℝ => vectorDot hs (A t) (F (t • x)) - u
  have dy : DifferentiableAt ℝ y 0 := spectral_dot_curve hs da cf x u
  refine ⟨T,y,_,dy.hasDerivAt,?_⟩
  have row (t : ℝ) (p : Plane) :
      synthesis 18 (y t) p = ⟪vectorEval hs p (A t),
        fderiv ℝ (i.normalChart (synthesis 19 (t • x))) p e⟫ - tangentValue i e B p := by
    have a : evaluate hs p (vectorDot hs (A t) (F (t • x))) =
        ⟪vectorEval hs p (A t),vectorEval hs p (F (t • x))⟫ :=
      (spectralTrace hs).dot_eval p (A t) (F (t • x))
    unfold y
    rw [← evaluate_apply hs,map_sub,a,ef,evaluate_apply,hu]
  filter_upwards [physical] with t ht
  obtain ⟨Ψ,P,S,h,p,s,m,a⟩ := ht
  have eq : synthesis 18 (y t) = correctionTrace Ψ i B P e := by
    funext z
    rw [row,a,correctionTrace,m]
  refine ⟨fun k => ?_,?_⟩
  · rw [eq,g.physical_coeff h p s reg inc curl T]
  · rw [row,normal_curve i]

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
