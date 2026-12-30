/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitThermal
public import PlasmaLean.Design.CircularBadScale
public import PlasmaLean.Design.CircularWallTubeExtension

/-! # A normal collar chart for any analytic embedded magnetic torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace
open Forms Contract Design.RationalStellarator PolynomialField Vacuum
open Fields.QSRank
open scoped Classical

namespace Resolved.Orbit
open InnerProductSpace

variable {K : Plane → Space} {R Z : ℝ → ℝ → ℝ} {U : Set Space}
  {ι : ℝ} {B : Space → Space}

theorem descend_direction (e : EmbeddedTorus R Z)
    (a : AnalyticOnNhd ℝ (Forms.torusMap R Z) univ) (v : Plane) :
    ∃ X : Space → Space, AnalyticOnNhd ℝ (X ∘ Forms.torusMap R Z) univ ∧
      ∀ z, fderiv ℝ (Forms.torusMap R Z) z v = X (Forms.torusMap R Z z) := by
  let f := Forms.torusMap R Z
  let k := fun z => fderiv ℝ f z v
  have j : AnalyticOnNhd ℝ k univ := fun z _ =>
    ((ContinuousLinearMap.apply ℝ Space v).analyticAt _).comp (a.fderiv z trivial)
  let X := k ∘ Function.invFun f
  have h (z : Plane) : k z = X (f z) := by
    obtain ⟨m,n,y⟩ := e.injective z (Function.invFun f (f z))
      (Function.invFun_eq (f:=f) ⟨z,rfl⟩).symm
    have p : (fun u => f (u + (2*Real.pi*m,2*Real.pi*n))) = f :=
      funext fun u => periodic_add_int e.periodicTorus.torusMap_add_θ
        e.periodicTorus.torusMap_add_φ u m n
    rw [show X (f z) = k (Function.invFun f (f z)) from rfl,y]
    unfold k
    rw [← fderiv_comp_add_right,p]
  exact ⟨X,(show k = X ∘ f from funext h) ▸ j,h⟩

/-- The frame and unit clock here merely supply tubular coordinates.
The physical field and its speed are kept separate from the chart. -/
theorem as_face (e : EmbeddedTorus R Z) (a : AnalyticOnNhd ℝ (Forms.torusMap R Z) univ)
    (w : Irrational ι) :
    ∃ i : CurvedFace, i.toTestFace.map = Forms.torusMap R Z := by
  obtain ⟨X,b,x⟩ := descend_direction e a (1,0)
  obtain ⟨Y,c,y⟩ := descend_direction e a (ι,1)
  have h (l : ℝ) : ((ι,1):Plane) ≠ l • ((1,0):Plane) :=
    fun j => by simpa using congrArg Prod.snd j
  have p : ((1,0):Plane) ≠ 0 := by simp
  let f : TestFace :=
    ⟨R,Z,X,Y,ι,w,e,a,b,c,⟨fun _ => (1,0),fun _ => (ι,1),fun _ _ => analyticAt_const,fun _ _ => analyticAt_const,
        x,y,fun _ => frame_det h p,fun _ _ _ _ _ => ⟨rfl,rfl⟩,
        fun _ k => wall_frame k continuous_const continuous_const (fun _ _ => h) (fun _ _ => p)⟩⟩
  let j : ClockFace :=
    ⟨f,fun _ => 1,fun _ _ => analyticAt_const,1,one_pos,fun _ => le_rfl,
      fun q => by simpa [f,TestFace.map] using y q⟩
  obtain ⟨i,t⟩ := j.curve
  exact ⟨i,congrArg (fun x : ClockFace => x.toTestFace.map) t⟩

end Resolved.Orbit

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
