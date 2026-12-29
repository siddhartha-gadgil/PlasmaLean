/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointAction
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchJointDensity
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchComponent

/-! # Time dependent action on scalar angular probes -/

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

variable {Ψ : Space ≃ₜ Space} {o : CurvedFace} {W : Set Space} {L : ℝ → (Plane → Space) → ℝ}
open scoped ShapeCoefficient
namespace JointAction
variable (l : JointAction Ψ o W L)
include l


def AtTime (Ψ : Space ≃ₜ Space) (o : CurvedFace) (W : Set Space) (l : (Plane → Space) → ℝ) :=
  ∃ A : ShapeCoefficient →L[ℝ] ℝ,
    ∀ Z : Space → Space, ContDiff ℝ 2 Z → EqOn Z 0 Wᶜ →
    ∀ G : ShapeCoefficient, (∀ x, G x = fderiv ℝ Z x) → l (Z ∘ movedPoint Ψ o) = A G

theorem fixed : ∀ᶠ t in 𝓝 (0:ℝ), AtTime Ψ o W (L t) := by
  obtain ⟨A,_,g⟩ := l 0
  have j : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 (0:Plane)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  filter_upwards [j.eventually g] with t b
  refine ⟨A (t,0),fun Z c d G h => ?_⟩
  simpa [Function.comp_def] using b Z c d G h

variable (r : RegularMove Ψ) (p : IsOpen W) (b : range (movedPoint Ψ o) ⊆ W)
include r p b

theorem component (w : Space) :
    ∃ M : (Plane → ℝ) → ShapeCoefficient, JointOrbit M (fun t h => L t (fun z => h z • w)) := by
  obtain ⟨M,k,j⟩ := angular_lift_on o r p b w
  refine ⟨M,?_,k,?_⟩
  · filter_upwards [l.fixed] with t₀ ht
    obtain ⟨B,t⟩ := ht
    refine ⟨?_,?_,?_⟩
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
    obtain ⟨C,c,y⟩ := k
    refine ⟨‖B‖ * C,by positivity,fun h v g R a m => ?_⟩
    obtain ⟨X,x,s,u,i⟩ := j h v g
    have d : L t₀ (fun z => h z • w) = B (M h) := by
      simpa only [Function.comp_def,u] using (t X x s _ i)
    rw [d,mul_assoc]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (y _ v g _ a m) (norm_nonneg _))
  intro e
  obtain ⟨A,c,d⟩ := l e
  refine ⟨A,c,?_⟩
  filter_upwards [d] with a ha f cf pf
  obtain ⟨X,x,s,h,i⟩ := j f cf pf
  simpa only [h] using ha X x s _ i

end JointAction

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
