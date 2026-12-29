/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchDerivative

/-! # First-order Jacobian and gradient along a drifting sheet label -/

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

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d : ℝ × Space}


theorem drift_rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → Space → E}
    {x : ℝ → Space} {v : Space} {b w : E}
    (h : ContDiff ℝ 1 (Function.uncurry g)) (k : ∀ y, g 0 y = b)
    (a : HasDerivAt x v 0) (e : HasDerivAt (fun s => g s (x 0)) w 0) :
    HasDerivAt (fun t => g t (x t)) w 0 := by
  let L := fderiv ℝ (Function.uncurry g) (0,x 0)
  have d : HasFDerivAt (Function.uncurry g) L (0,x 0) :=
    (h.differentiable one_ne_zero _).hasFDerivAt
  have p : L (1,0) = w := (time_direction h one_ne_zero 0 (x 0)).unique e
  have q : L (0,v) = 0 := by
    have y := d.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk a)
    exact y.unique ((hasDerivAt_const 0 b).congr_of_eventuallyEq
      (Eventually.of_forall (fun _ => k _)))
  have l : L (1,v) = w := by
    rw [show ((1:ℝ),v) = (1,0)+(0,v) by simp,map_add,p,q,add_zero]
  rw [← l]
  exact d.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).prodMk a)

theorem initial_Jdot (c : Regular R) (z : R 0 = Homeomorph.refl _) (x : Space) :
    Material.Jdot R 0 x = fieldDiv (Material.velocity R 0) x := by
  have h : 0 < Material.J R 0 x := by rw [first_J z]; exact zero_lt_one
  have i : spatialVelocity R 0 = Material.velocity R 0 := by rw [spatialVelocity,z]; rfl
  rw [Jdot_div c h,i,first_J z,one_mul,z]
  rfl

theorem inverse_rate (c : Regular R) (z : R 0 = Homeomorph.refl _) (x : Space) :
    HasDerivAt (fun t => (Material.F R t x).inverse) (-fderiv ℝ (Material.velocity R 0) x) 0 := by
  have h : 0 < Material.J R 0 x := by rw [first_J z]; exact zero_lt_one
  have i := invertible h
  have d := ((i.contDiffAt_map_inverse (n:=1)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    0 (rate_F c 0 x)
  let A := fun t => (Material.F R t x).inverse
  have r : DifferentiableAt ℝ A 0 := d.differentiableAt
  have y := (rate_F c 0 x).clm_comp r.hasDerivAt
  have b : (fun t => (Material.F R t x).comp (A t)) =ᶠ[𝓝 (0:ℝ)]
      fun _ => ContinuousLinearMap.id ℝ Space := by
    filter_upwards [(rate_J c 0 x).continuousAt.eventually (lt_mem_nhds h)] with t ht
    exact (invertible ht).self_comp_inverse
  have l := y.unique ((hasDerivAt_const 0 (ContinuousLinearMap.id ℝ Space)).congr_of_eventuallyEq b)
  rw [show A 0 = ContinuousLinearMap.id ℝ Space by simp [A,first_F z],first_F z,
    ContinuousLinearMap.id_comp,ContinuousLinearMap.comp_id,Fdot_eq c] at l
  have g : deriv A 0 = -fderiv ℝ (Material.velocity R 0) x := by
    exact eq_neg_of_add_eq_zero_left (by simpa only [add_comm] using l)
  rw [← g]
  exact r.hasDerivAt

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
