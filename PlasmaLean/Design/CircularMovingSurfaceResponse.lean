/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPressurePath
public import PlasmaLean.Design.CircularMovingFirstTangency
public import PlasmaLean.Design.CircularMovingTangentDerivative
public import PlasmaLean.Design.CircularMovingMaterialRow

/-! # Boundary equations from affine graph motions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData

open scoped RealInnerProductSpace

/-- Classical vacuum equations needed only on the reference surface. -/
structure FaceVacuum (i : CurvedFace) (B : Space → Space) : Prop where
  diff : ∀ q, DifferentiableAt ℝ B (i.toTestFace.map q)
  div : ∀ q, fieldDiv B (i.toTestFace.map q) = 0
  curl : ∀ q, fieldCurl B (i.toTestFace.map q) = 0

/-- The moving trace and its material derivative at a fixed surface label. -/
structure MaterialSide (i : CurvedFace) (B Y : Space → Space) (H : (AnglePoint → Space))
    (b : ℝ → (AnglePoint → Space)) : Prop where
  base : ∀ q, b 0 q = B (i.toTestFace.map q)
  change : ∀ q, HasDerivAt (fun t => b t q)
    (Y (i.toTestFace.map q) + fderiv ℝ B (i.toTestFace.map q) (H q)) 0
  tangent : ∀ q, ∀ᶠ t in 𝓝 (0:ℝ), ∃ v, fderiv ℝ (i.toTestFace.map + t • H) q v = b t q

variable {i : CurvedFace} {B Y : Space → Space} {H : (AnglePoint → Space)} {b : ℝ → (AnglePoint → Space)}

theorem MaterialSide.first (v : MaterialSide i B Y H b) (ch : ContDiff ℝ 1 H) :
    FirstTangency i B Y H := by
  intro q
  let K := fun t : ℝ => i.toTestFace.map + t • H
  have k0 : K 0 = i.toTestFace.map := by simp [K]
  have dk : DifferentiableAt ℝ (K 0) q := by rw [k0]; exact (i.ak q (mem_univ q)).differentiableAt
  have aff (t : ℝ) (p : Plane) : K t p = K 0 p + t • H p := by rw [k0]; rfl
  have d := affine_chart_derivative aff dk (ch.differentiable one_ne_zero q)
  have h := tangent_derivative (v.change q) (d (1,0)) (d (0,1)) (v.tangent q)
  rw [k0,v.base] at h
  exact h

/-- Common chart velocity and traces of the fields on the two sides. -/
def SurfaceResponse (i : CurvedFace) (g : AnglePoint → ℝ) (X Y : Space → Space)
    (a b : ℝ → AnglePoint → Space) : Prop :=
  ∃ H : AnglePoint → Space, ContDiff ℝ 1 H ∧ (∀ q, ⟪H q,i.N q⟫ = g q) ∧
    MaterialSide i i.X X H a ∧ MaterialSide i i.Y Y H b

namespace SurfaceResponse

variable {g : AnglePoint → ℝ} {X : Space → Space} {a : ℝ → AnglePoint → Space}

theorem traces (r : SurfaceResponse i g X Y a b) (vx : FaceVacuum i i.X)
    (vy : FaceVacuum i i.Y) (cg : ContDiff ℝ 1 g) (pg : Periodic g) :
    ShapeTrace i i.X g X ∧ ShapeTrace i i.Y g Y := by
  obtain ⟨H,ch,hn,m,n⟩ := r
  have cu : ContDiff ℝ 1 i.U := i.frame.choose_spec.choose_spec.1.contDiff
  have cv : ContDiff ℝ 1 i.V := i.frame.choose_spec.choose_spec.2.1.contDiff
  refine ⟨ShapeTrace.inner_field i cg pg
    ((m.first ch).datum vx.diff vx.div ch cg hn cu i.components.1),?_⟩
  apply ShapeTrace.of_chart cv _ i.components.2 cg pg
    ((n.first ch).datum vy.diff vy.div ch cg hn cv i.components.2)
  intro d e q
  exact (i.frame.choose_spec.choose_spec.2.2.2.2.2.1 d e (fun x => congrArg i.X (e x))
    (fun x => congrArg i.Y (e x)) q).2

theorem pressure (r : SurfaceResponse i g X Y a b) (vx : FaceVacuum i i.X)
    (vy : FaceVacuum i i.Y) {l μ p q : ℝ} (jump : i.BaseJump l μ p q) (pl : 0 < l)
    (z : AnglePoint) :
    HasDerivAt (fun t => (‖b t z‖^2 - ‖a t z‖^2)/2) (shapeRow i g X Y z) 0 := by
  obtain ⟨H,_,hn,m,n⟩ := r
  exact i.material_row jump pl.ne' (vx.diff z) (vy.diff z) (vx.curl z) (vy.curl z)
    (hn z) (m.base z) (n.base z) (m.change z) (n.change z)

end SurfaceResponse

end PlasmaLean.Circular.Construction.Flow.Persist
