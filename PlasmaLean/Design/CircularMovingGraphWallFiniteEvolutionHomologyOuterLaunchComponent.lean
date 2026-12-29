/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBoundary
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourier
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchFourierLift

/-! # Componentwise smooth angular orbits -/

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

variable {Ψ : Space ≃ₜ Space} {o : CurvedFace} {W : Set Space} {L : (Plane → Space) → ℝ}
open scoped ShapeCoefficient
namespace AngularAction
variable (l : AngularAction Ψ o W L)
include l


theorem fixed :
    ∃ A : ShapeCoefficient →L[ℝ] ℝ,
      ∀ Z : Space → Space, ContDiff ℝ 2 Z → EqOn Z 0 Wᶜ →
      ∀ G : ShapeCoefficient, (∀ x, G x = fderiv ℝ Z x) → L (Z ∘ movedPoint Ψ o) = A G := by
  obtain ⟨A,_,g⟩ := l 0
  refine ⟨A 0,fun Z c d G b => ?_⟩
  simpa [Function.comp_def] using g.self_of_nhds Z c d G b

variable (r : RegularMove Ψ) (p : IsOpen W) (b : range (movedPoint Ψ o) ⊆ W)
include r p b

theorem component (w : Space) :
    ∃ M : (Plane → ℝ) → ShapeCoefficient, SmoothOrbit M (fun h => L (fun z => h z • w)) := by
  obtain ⟨M,k,j⟩ := angular_lift_on o r p b w
  obtain ⟨B,t⟩ := l.fixed
  refine ⟨M,?_,?_,k,?_⟩
  · intro f g cf pf cg pg
    obtain ⟨X,x,s,h,i⟩ := j f cf pf
    obtain ⟨Y,y,d,v,e⟩ := j g cg pg
    have a : EqOn (X+Y) 0 Wᶜ := by intro z hz; simp [s hz,d hz]
    have m (z : Space) : (M f + M g) z = fderiv ℝ (X+Y) z := by
      rw [fderiv_add (x.differentiable (by norm_num) z) (y.differentiable (by norm_num) z)]
      exact congrArg₂ (· + ·) (i z) (e z)
    have q := t (X+Y) (x.add y) a _ m
    rw [map_add,← t X x s _ i,← t Y y d _ e] at q
    simpa only [Function.comp_def,Pi.add_apply,h,v,add_smul] using q
  · intro a f cf pf
    obtain ⟨X,x,s,h,i⟩ := j f cf pf
    have d : EqOn (a • X) 0 Wᶜ := by intro z hz; simp [s hz]
    have m (z : Space) : (a • M f) z = fderiv ℝ (a • X) z := by
      rw [fderiv_const_smul (x.differentiable (by norm_num) z)]
      exact congrArg (a • ·) (i z)
    have q := t (a • X) (x.const_smul a) d _ m
    rw [map_smul,← t X x s _ i] at q
    simpa only [Function.comp_def,Pi.smul_apply,h,smul_eq_mul,mul_smul] using q
  intro e
  obtain ⟨A,c,d⟩ := l e
  refine ⟨A,c,?_⟩
  filter_upwards [d] with a ha f cf pf
  obtain ⟨X,x,s,h,i⟩ := j f cf pf
  simpa only [h] using ha X x s _ i

theorem component_density (w : Space) :
    ∃ f : Plane → ℝ, ContDiff ℝ 5 f ∧ Periodic f ∧
      ∀ h : Plane → ℝ, ContDiff ℝ 2 h → Periodic h →
        L (fun z => h z • w) = ∫ z, f z * h z ∂cellMeasure := by
  obtain ⟨_,a⟩ := l.component r p b w
  exact representation_five a

end AngularAction

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
