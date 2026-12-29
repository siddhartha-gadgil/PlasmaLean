/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticJet

/-! # The quadratic determinant and flux coefficients forced by balance -/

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

variable {R : ℝ → Space ≃ₜ Space} {V : Space → Space} {x : Space} {Ω : Set Space}


abbrev grad (R : ℝ → Space ≃ₜ Space) (x : Space) : Matrix :=
  fderiv ℝ (Material.velocity R 0) x

abbrev tr (A : Matrix) : ℝ := TauCeti.traceCLM ℝ Space A

abbrev squareTrace (A : Matrix) : ℝ := tr (A.comp A)

variable (c : Regular R) (j : R 0 = Homeomorph.refl _)
    (d : HasDerivAt (fun t => Fdot R t x) 0 0)

include c j d

theorem jacobi :
    Two (fun t => Material.J R t x) 1 (tr (grad R x))
      ((tr (grad R x))^2-squareTrace (grad R x)) := by
  have h : Material.Jdot R 0 x = tr (grad R x) := by
    rw [initial_Jdot c j,fieldDiv,tr,trace_eq_div]
  refine ⟨first_J j _,Eventually.of_forall (fun t => (rate_J c t x).differentiableAt),h,?_⟩
  have i := (inverse_rate c j x).clm_comp d
  have o := (TauCeti.traceCLM ℝ Space).hasFDerivAt.comp_hasDerivAt 0 i
  have p := (rate_J c 0 x).mul o
  have e : (deriv (fun t => Material.J R t x)) =ᶠ[𝓝 (0:ℝ)]
      (fun t => Material.J R t x) * (TauCeti.traceCLM ℝ Space ∘ fun t =>
        (Material.F R t x).inverse.comp (Fdot R t x)) := by
    have b : 0 < Material.J R 0 x := by rw [first_J j]; exact zero_lt_one
    filter_upwards [(rate_J c 0 x).continuousAt.eventually (lt_mem_nhds b)] with t ht
    exact Jdot_eq c ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ e
  simpa [h,first_J j,first_F j,Fdot_eq c,grad,squareTrace,tr,sq,sub_eq_add_neg] using p

theorem carried (B : Space) :
    Two (fun t => Material.F R t x B) B (grad R x B) 0 := by
  have h (t : ℝ) : HasDerivAt (fun s => Material.F R s x B) (Fdot R t x B) t := by
    simpa only [map_zero,add_zero] using (rate_F c t x).clm_apply (hasDerivAt_const t B)
  refine ⟨by rw [first_F j]; rfl,Eventually.of_forall (fun t => (h t).differentiableAt),?_,?_⟩
  · rw [(h 0).deriv,Fdot_eq c]
  refine HasDerivAt.congr_of_eventuallyEq (f:=fun s => Fdot R s x B) ?_
    (Eventually.of_forall fun t => (h t).deriv)
  simpa using d.clm_apply (hasDerivAt_const 0 B)

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
