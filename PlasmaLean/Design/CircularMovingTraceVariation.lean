/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingTraceProduct
public import PlasmaLean.Design.CircularMovingBaseJump
public import PlasmaLean.Design.CircularMovingShapeCalculus

/-! # Reference balance and first variation on magnetic trace spaces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields MeasureTheory Vacuum Axis Fields.QSRank
open CoilControl SmoothBoundary PhaseData
open scoped RealInnerProductSpace


variable {E Y P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]


namespace TraceProduct

variable (t : TraceProduct E Y) (i : CurvedFace) (a b : P → E) (x : P)

def Reference : Prop :=
  ∀ z, t.field z (a x) = i.X (i.toTestFace.map z) ∧
    t.field z (b x) = i.Y (i.toTestFace.map z)

theorem balance {l μ p q : ℝ} (pl : 0 < l) (jump : i.BaseJump l μ p q)
    (base : t.Reference i a b x) :
    t.residual (μ*(p-q)/l^2) a b x = 0 := by
  rw [t.residual_zero]
  intro z
  rw [(base z).1,(base z).2]
  have e := jump z
  simp only [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at e
  field_simp
  linarith

/-- Along a parameter path, the traces are the values of the varying
fields at a moving point. The Eulerian derivatives are taken at fixed position. -/
def Motion (r : ℝ → P) (g : AnglePoint → ℝ) (X Y : Space → Space) : Prop :=
  ∀ z, fieldCurl i.X (i.toTestFace.map z) = 0 ∧ fieldCurl i.Y (i.toTestFace.map z) = 0 ∧
    ∃ (p : ℝ → Space) (U V : ℝ → Space → Space),
      p 0 = i.toTestFace.map z ∧ HasDerivAt p (g z • i.N z) 0 ∧
      U 0 = i.X ∧ V 0 = i.Y ∧
      DifferentiableAt ℝ (Function.uncurry U) (0,i.toTestFace.map z) ∧
      DifferentiableAt ℝ (Function.uncurry V) (0,i.toTestFace.map z) ∧
      HasDerivAt (fun s => U s (i.toTestFace.map z)) (X (i.toTestFace.map z)) 0 ∧
      HasDerivAt (fun s => V s (i.toTestFace.map z)) (Y (i.toTestFace.map z)) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), t.field z (a (r s)) = U s (p s) ∧ t.field z (b (r s)) = V s (p s)

theorem variation (c : ℝ) {r : ℝ → P} {g : AnglePoint → ℝ} {X Y : Space → Space}
    (h : t.Motion i a b r g X Y) (z : AnglePoint) :
    HasDerivAt (fun s => t.row z (t.residual c a b (r s))) (shapeRow i g X Y z) 0 := by
  obtain ⟨cx,cy,p,U,V,p0,dp,u0,v0,du,dv,ux,vy,e⟩ := h z
  apply ((i.shape_row_deriv (g := g) (X := X) (Y := Y) cx cy p0 dp u0 v0 du dv ux vy).sub_const c).congr_of_eventuallyEq
  filter_upwards [e] with s hs
  rw [t.eval_residual,hs.1,hs.2]
  ring

end TraceProduct
end PlasmaLean.Circular.Construction.Flow.Persist
