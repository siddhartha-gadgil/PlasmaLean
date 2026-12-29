/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticFrame

/-! # Algebra of second time derivatives at launch -/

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- Values and the first two (ordinary, unscaled) time derivatives. -/
structure Two (f : ℝ → E) (x y z : E) : Prop where
  value : f 0 = x
  near : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t
  slope : deriv f 0 = y
  twice : HasDerivAt (deriv f) z 0

namespace Two

variable {f : ℝ → E} {x y z : E}

theorem first (a : Two f x y z) : HasDerivAt f y 0 := by
  rw [← a.slope]
  exact a.near.self_of_nhds.hasDerivAt

theorem constant (x : E) : Two (fun _ => x) x 0 0 := by
  refine ⟨rfl,Eventually.of_forall (fun _ => differentiableAt_const _),?_,?_⟩
  · simp
  simpa using hasDerivAt_const (0:ℝ) (0:E)

theorem add {g : ℝ → E} {u v w : E} (a : Two f x y z) (b : Two g u v w) :
    Two (fun t => f t + g t) (x+u) (y+v) (z+w) := by
  refine ⟨by rw [a.value,b.value],?_,(a.first.add b.first).deriv,?_⟩
  · filter_upwards [a.near,b.near] with t i j using i.add j
  apply (a.twice.add b.twice).congr_of_eventuallyEq
  filter_upwards [a.near,b.near] with t i j using (i.hasDerivAt.add j.hasDerivAt).deriv

theorem mul {f g : ℝ → ℝ} {x y z u v w : ℝ} (a : Two f x y z) (b : Two g u v w) :
    Two (fun t => f t * g t) (x*u) (y*u+x*v) (z*u+y*v+(y*v+x*w)) := by
  refine ⟨by rw [a.value,b.value],?_,?_,?_⟩
  · filter_upwards [a.near,b.near] with t i j using i.mul j
  · simpa only [a.value,b.value] using! (a.first.mul b.first).deriv
  have h := (a.twice.mul b.first).add (a.first.mul b.twice)
  rw [a.value,b.value,a.slope,b.slope] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [a.near,b.near] with t i j using (i.hasDerivAt.mul j.hasDerivAt).deriv

theorem rpow {f : ℝ → ℝ} {y z : ℝ} (a : Two f 1 y z) (p : ℝ) :
    Two (fun t => f t ^ p) 1 (y*p) (z*p+y*p*(y*(p-1))) := by
  have n : ∀ᶠ t in 𝓝 (0:ℝ), f t ≠ 0 :=
    a.first.continuousAt.eventually_ne (a.value ▸ one_ne_zero)
  have h (p : ℝ) := a.first.rpow_const (p:=p) (Or.inl n.self_of_nhds)
  refine ⟨by rw [a.value,Real.one_rpow],?_,?_,?_⟩
  · filter_upwards [a.near,n] with t i j
    exact (i.hasDerivAt.rpow_const (p:=p) (Or.inl j)).differentiableAt
  · simpa only [a.value,Real.one_rpow,mul_one] using (h p).deriv
  have l := (a.twice.mul_const p).mul (h (p-1))
  simp only [a.value,a.slope,Real.one_rpow,mul_one] at l
  apply l.congr_of_eventuallyEq
  filter_upwards [a.near,n] with t i j using (i.hasDerivAt.rpow_const (p:=p) (Or.inl j)).deriv

theorem square {f : ℝ → ℝ} {x y z : ℝ} (a : Two f x y z) :
    Two (fun t => f t ^ 2) (x*x) (y*x+x*y) (z*x+y*y+(y*y+x*z)) := by
  simp only [sq]
  exact a.mul a

theorem sq_norm {f : ℝ → Space} {x y : Space} (a : Two f x y 0) :
    Two (fun t => ‖f t‖^2) (‖x‖^2) (⟪x,y⟫+⟪y,x⟫) (‖y‖^2+‖y‖^2) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  refine ⟨by rw [a.value],?_,?_,?_⟩
  · filter_upwards [a.near] with t i
    exact (i.hasDerivAt.inner ℝ i.hasDerivAt).differentiableAt
  · simpa only [a.value] using (a.first.inner ℝ a.first).deriv
  have h := (a.first.inner ℝ a.twice).add (a.twice.inner ℝ a.first)
  simp only [a.slope,inner_zero_left,inner_zero_right,add_zero,zero_add] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [a.near] with t i using (i.hasDerivAt.inner ℝ i.hasDerivAt).deriv

end Two

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
