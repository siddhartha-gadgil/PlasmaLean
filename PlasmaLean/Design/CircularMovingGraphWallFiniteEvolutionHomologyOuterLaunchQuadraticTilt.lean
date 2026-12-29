/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticTube
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticMoment
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticLine

/-! # A compact launch changing the tangent plane at every outer label -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Quadratic

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {ρ σ γ t s : ℝ} {I : Set ℝ} {Y : Space → Space}

variable {m : Paths} {R : ℝ → Space ≃ₜ Space} {δ L r N : ℝ}
    {V X Z : Space → Space} {Ω : Set Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {Q : ℝ → Space ≃ₜ Space} {d : ℝ → Plane → ℝ} {T : ℝ → Plane → Space}

variable {z : Plane} {a : ℝ × Space}


theorem moment_single (Ψ : Space ≃ₜ Space) (o : CurvedFace) (e : Plane) :
    Single o (moment (movedNormal Ψ o) e (4*π)) := by
  intro y z h
  obtain ⟨m,n,rfl⟩ := o.emb.injective y z h
  unfold moment
  congr 1
  funext t
  rw [add_right_comm y]
  rw [movedNormal_descends Ψ o _ _ (periodic_add_int
    o.emb.periodicTorus.torusMap_add_θ o.emb.periodicTorus.torusMap_add_φ _ m n)]

include u

theorem distinct_normals :
    ∃ x y, movedNormal Ψ o x ≠ movedNormal Ψ o y := by
  by_contra! h
  let T := fderiv ℝ (Forms.torusMap v.S v.w) 0 (1,0)
  have f : ((0:ℝ),T) = 0 := by
    apply zero_of_tangent v.dom.outer
    intro z
    apply tangent_of_normal_zero (v.dom.outer.immersion z) (u.reg.normal_unit o z)
      (fun t => u.reg.tangent_perp o (congrFun u.last) z ⟨t,rfl⟩)
    rw [h z 0]
    simp only [Outer.Affine.change,zero_smul,zero_add]
    exact u.reg.tangent_perp o (congrFun u.last) 0 ⟨_,rfl⟩
  have e : (1,0) = (0:Plane) := v.dom.outer.immersion 0
    ((show T = 0 from congrArg Prod.snd f).trans (map_zero _).symm)
  norm_num at e

theorem surface_moment :
    ∃ (V : Plane → Space) (e : Plane), ContDiff ℝ 14 V ∧ Single o V ∧
      ⟪V 0,movedNormal Ψ o 0⟫ = 1 ∧
      ∀ z, 0 < ⟪fderiv ℝ V z e,movedNormal Ψ o z⟫ := by
  let N := movedNormal Ψ o
  have c := smooth_normal u.reg o
  obtain ⟨e,j⟩ := helix c.continuous (distinct_normals u) (fun z i l =>
    movedNormal_descends Ψ o _ _ (periodic_add_int o.emb.periodicTorus.torusMap_add_θ
      o.emb.periodicTorus.torusMap_add_φ z i l))
  let Y := moment N e (4*π)
  have r : ContDiff ℝ 14 Y := moment_smooth c e _
  refine ⟨fun z => Y z + (N 0 - Y 0),e,r.add contDiff_const,?_,?_,?_⟩
  · intro z w h
    exact congrArg (· + (N 0 - Y 0)) (moment_single Ψ o e _ _ h)
  · dsimp only [N]
    rw [add_sub_cancel,real_inner_self_eq_norm_sq,u.reg.normal_unit,one_pow]
  intro z
  rw [fderiv_add_const]
  exact moment_positive (c.of_le (by norm_num)) (by positivity) (u.reg.normal_unit o)
    (j z).1 (j z).2

/-- Signed tilt along one smooth angular direction, with prescribed
nonzero normal speed at one label. -/
def Swings (Ψ : Space ≃ₜ Space) (o : CurvedFace) (X : Space → Space) (e : Plane) : Prop :=
  ⟪X (movedPoint Ψ o 0),movedNormal Ψ o 0⟫ = 1 ∧ ∀ z,
    0 < ⟪fderiv ℝ X (movedPoint Ψ o z) (fderiv ℝ (movedPoint Ψ o) z e),movedNormal Ψ o z⟫

theorem spatial_moment (a : IsOpen Ω) (b : frontier (core v.S v.w) ⊆ Ω) :
    ∃ X e, ContDiff ℝ 14 X ∧ HasCompactSupport X ∧
      tsupport X ⊆ Ω ∩ W ∩ (closure (core v.R v.z))ᶜ ∧ Swings Ψ o X e := by
  obtain ⟨Y,e,c,i,l,v⟩ := surface_moment u
  obtain ⟨X,r,k,q,f⟩ := tube_field u (by norm_num) (c.comp contDiff_snd) (fun _ => i) a b
  have s : X ∘ movedPoint Ψ o = Y := by
    ext1 z
    simpa [movedPoint,CurvedFace.tube,CurvedFace.ray] using (f z).self_of_nhds
  refine ⟨X,e,r,k,q,?_,fun z => ?_⟩
  · exact (congrArg (fun Z => ⟪Z,movedNormal Ψ o 0⟫) (congrFun s 0)).trans l
  have h : ContDiff ℝ 15 (movedPoint Ψ o) := u.reg.smooth.comp o.ak.contDiff
  have g := v z
  rw [← s,fderiv_comp z (r.differentiable (by norm_num) _)
    (h.differentiable (by norm_num) _)] at g
  exact g

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
