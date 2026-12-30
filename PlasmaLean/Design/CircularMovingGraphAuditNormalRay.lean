/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphAuditNormalRows
public import PlasmaLean.Design.CircularMovingOrbitTraceRay

/-! # Tangential material derivative under a normal deformation -/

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

/-- The spectral correction and the two moving columns are differentiated
separately. Their transpose terms cancel in the derivative of the trace. -/
theorem Responds.normal_tangential (r : Responds D U B work)
    (sol : ∀ᶠ t in 𝓝 (0 : ℝ), WeakCorrection D U B (t • d) (v t))
    (data : WeakDatum U (work d) z) (cy : ContDiff ℝ 1 Y)
    (ey : z.val =ᵐ[volume.restrict U] Y)
    (rule : FaceRule i U) (reg : LocalRegular C (interior K) B)
    (inc : range i.toTestFace.map ⊆ C ∩ interior K)
    (cd : ContDiff ℝ 2 (D d)) {g : Label}
    (move : ∀ q, D d (i.toTestFace.map q) = normalRateMap i g q)
    (vac : FaceVacuum i B)
    {q : Plane} {a : ℝ → Space} {a' : Space}
    (ref : a 0 = B (i.toTestFace.map q)) (da : HasDerivAt a a' 0)
    (rows : ∀ e : Plane, ∃ (T : TangentialTrace U (coordinate i e))
      (y : ℝ → ScalarModes) (y' : ScalarModes), HasDerivAt y y' 0 ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (∀ k, realLoad (synthesis 18 (y t)) k = T.coeff k (v t)) ∧
        synthesis 18 (y t) q = ⟪a t,fderiv ℝ (i.toTestFace.map + t • normalRateMap i g) q e⟫ -
          tangentValue i e B q) (e : Plane) :
    ⟪a',fderiv ℝ i.toTestFace.map q e⟫ =
      ⟪Y (i.toTestFace.map q) + fderiv ℝ B (i.toTestFace.map q) (normalRateMap i g q),
        fderiv ℝ i.toTestFace.map q e⟫ := by
  obtain ⟨T,y,y',dy,b⟩ := rows e
  have der := r.angular_derivative sol data cy ey rule reg inc cd T dy
    (b.mono fun _ m => m.1)
  have dk : DifferentiableAt ℝ i.toTestFace.map q := (i.ak q trivial).differentiableAt
  have dv := cd.differentiable (by norm_num) (i.toTestFace.map q)
  have m : normalRateMap i g = D d ∘ i.toTestFace.map := (funext move).symm
  have dh : DifferentiableAt ℝ (normalRateMap i g) q := by rw [m]; exact dv.comp q dk
  let f := fun t : ℝ => i.toTestFace.map + t • normalRateMap i g
  have zf : f 0 = i.toTestFace.map := by simp [f]
  have dt := affine_chart_derivative (K := f) (fun t p => by rw [zf]; rfl)
    (by rw [zf]; exact dk) dh e
  have l := (evaluate (s := 18) (by norm_num) q).hasFDerivAt.comp_hasDerivAt 0 dy
  have right := (da.inner ℝ dt).sub_const (tangentValue i e B q)
  have eq := l.unique (right.congr_of_eventuallyEq (b.mono fun _ h => h.2))
  simp only [evaluate_apply,der,tangentValue,Pi.add_apply,inner_add_left,
    contraction_gradient (vac.diff q) dv (vac.curl q),ContinuousLinearMap.adjoint_inner_left,
    ref,zf,move] at eq
  rw [m,fderiv_comp q dv dk,ContinuousLinearMap.comp_apply,← m] at eq
  rw [inner_add_left]
  linarith only [eq]

theorem Responds.normal_spectral (r : Responds D U B work)
    (sol : ∀ᶠ t in 𝓝 (0 : ℝ), WeakCorrection D U B (t • d) (v t))
    (data : WeakDatum U (work d) z) (cy : ContDiff ℝ 1 Y)
    (ey : z.val =ᵐ[volume.restrict U] Y)
    (cd : ContDiff ℝ 2 (D d)) (vac : FaceVacuum i B)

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
      range (movedPoint Ψ i) ⊆ interior S ∧ movedPoint Ψ i = i.normalChart (synthesis 19 (t • x)) ∧
      ∀ q, vectorEval (s := 18) (by norm_num) q (A t) = P (movedPoint Ψ i q))
    (move : ∀ q, D d (i.toTestFace.map q) = normalRateMap i (synthesis 19 x) q)
    (q : Plane) (ref : vectorEval (s := 18) (by norm_num) q (A 0) = B (i.toTestFace.map q)) :
    ∃ u : Space, HasDerivAt (fun t => vectorEval (s := 18) (by norm_num) q (A t)) u 0 ∧
      ∀ e : Plane, ⟪u,fderiv ℝ i.toTestFace.map q e⟫ =
        ⟪Y (i.toTestFace.map q) + fderiv ℝ B (i.toTestFace.map q)
          (normalRateMap i (synthesis 19 x) q),fderiv ℝ i.toTestFace.map q e⟫ := by
  have der := ((vectorEval (s := 18) (by norm_num) q).differentiableAt.comp (0:ℝ) da).hasDerivAt
  exact ⟨_,der,r.normal_tangential sol data cy ey g reg inc cd move vac ref der
    (normal_rows i b g reg inc curl realized da physical q)⟩

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
