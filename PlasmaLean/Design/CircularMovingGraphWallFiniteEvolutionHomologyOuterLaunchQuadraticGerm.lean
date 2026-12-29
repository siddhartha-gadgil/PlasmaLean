/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticConvex

/-! # Launch derivatives from a right-hand germ -/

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


variable {f g : ℝ → E} {x y z : E}

theorem right_rate (a : HasDerivAt f y 0) (b : HasDerivAt g z 0)
    (h : f =ᶠ[𝓝[>] (0:ℝ)] g) : y = z := by
  have e : f 0 = g 0 := tendsto_nhds_unique
    ((a.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h)
    (b.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact (a.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
    ((b.hasDerivWithinAt.congr_of_eventuallyEq h e).derivWithin (uniqueDiffWithinAt_Ioi _))

theorem Two.transfer (a : Two f x y z) (b : ContDiffAt ℝ 2 g 0)
    (h : f =ᶠ[𝓝[>] (0:ℝ)] g) : Two g x y z := by
  have i := b.differentiableAt (by norm_num)
  have j := (b.derivWithin (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have e : g 0 = f 0 := tendsto_nhds_unique
    ((i.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' h.symm)
    (a.first.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine ⟨e.trans a.value,?_,(right_rate a.first i.hasDerivAt h).symm,?_⟩
  · exact (b.eventually (by simp)).mono fun _ c => c.differentiableAt (by norm_num)
  have r : deriv f =ᶠ[𝓝[>] (0:ℝ)] deriv g := by
    obtain ⟨d,p,s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
    filter_upwards [Ioo_mem_nhdsGT p] with t ht
    have l : f =ᶠ[𝓝 t] g := (isOpen_Ioo.eventually_mem ht).mono fun _ y => s y
    exact l.deriv_eq
  rw [right_rate a.twice j.hasDerivAt r]
  exact j.hasDerivAt

theorem Two.determinant_transfer {f g : ℝ → ℝ} {x y z : ℝ}
    (a : Two f x y z) (b : ContDiffAt ℝ 2 g 0) (h : f =ᶠ[𝓝[>] (0:ℝ)] g) :
    determinant f = determinant g := by
  have q := a.transfer b h
  rw [determinant,determinant,a.value,q.value,a.slope,q.slope,a.twice.deriv,q.twice.deriv]

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
