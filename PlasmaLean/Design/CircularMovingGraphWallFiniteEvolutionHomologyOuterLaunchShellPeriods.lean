/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchShellLabels

/-! # Pairwise magnetic periods along a material relabeling group -/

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

variable {D K W : Set Space} {B Z : Space → Space} {R : ℝ → Space ≃ₜ Space}
open scoped ShapeCoefficient

namespace Sweep
variable (a : Sweep D W R)
include a


theorem family : ChartFamily W (fun p => R p.1) :=
  ⟨a.compact,a.initial,a.reg.comp (contDiff_fst.fst.prodMk contDiff_snd),fun p => a.chart p.1⟩

theorem path (t : ℝ) : MaterialPath D (R t) := by
  obtain ⟨_,c⟩ := a.chart t
  refine ⟨fun r => R (r*t),by simpa using a.initial,by simp,?_,
    fun r _ => a.cell (r*t),fun x _ => ?_⟩
  · exact a.regular.comp ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
  rw [c.jac]
  exact c.pos x

theorem flow (r t : ℝ) (B : Space → Space) :
    pushField (R t) (pushField (R r) B) = pushField (R (r+t)) B := by
  obtain ⟨_,c⟩ := a.chart r
  obtain ⟨_,d⟩ := a.chart t
  rw [← a.add, Euler.push_comp (c.smooth.of_le (by norm_num)) (d.smooth.of_le (by norm_num))]

theorem back (t : ℝ) (B : Space → Space) :
    pushField (R t) (pushField (R (-t)) B) = B := by
  rw [a.flow,neg_add_cancel,a.initial]
  funext x
  simp [pushField,Homeomorph.refl,ContinuousLinearMap.det]

variable (b : Side D B) (j : NoThrough D K B)
include b

def pulled (t : ℝ) : ShellL2 D :=
  ((a.path (-t)).push_mem b).toLp (pushField (R (-t)) B)

include j

/-- Pairings between the transported field at any two times equal
one constant in the metric of the first time. -/
theorem periods (r t : ℝ) :
    (∫ x in D, Gap.form R t x (pushField (R (-t)) B x) (pushField (R (-r)) B x)) =
      ∫ x in D, ⟪B x,B x⟫ := by
  obtain ⟨_,c⟩ := a.chart t
  rw [← Gap.form_integral (R:=R) (t:=t) b.md c,a.cell,a.back,a.flow]
  exact (setIntegral_congr_fun b.md (fun _ _ => real_inner_comm _ _)).trans
    ((a.path _).pairing b j b.ext b.curl)

end Sweep

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
