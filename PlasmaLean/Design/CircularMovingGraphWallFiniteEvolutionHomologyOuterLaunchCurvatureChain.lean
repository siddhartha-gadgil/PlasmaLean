/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationRotation

/-! # Second derivatives on moving interfaces -/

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



section Calculus

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x v : ℝ → E} {a : E}

/-- The Hessian applied to two copies of one direction. -/
def quad (f : E → F) (p w : E) := fderiv ℝ (fderiv ℝ f) p w w

theorem chain_two (c : ContDiffAt ℝ 2 f (x 0))
    (d : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt x (v t) t)
    (e : HasDerivAt v a 0) :
    HasDerivAt (deriv (f ∘ x)) (quad f (x 0) (v 0) + fderiv ℝ f (x 0) a) 0 := by
  have l := d.self_of_nhds
  have j := ((c.fderiv_right (m:=1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp_hasDerivAt 0 l
  apply (j.clm_apply e).congr_of_eventuallyEq
  filter_upwards [d,l.continuousAt.eventually (c.eventually (by norm_num))] with t ht q
  exact ((q.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t ht).deriv

theorem chain_two_at (c : ContDiffAt ℝ 2 f (x 0)) (d : ContDiffAt ℝ 2 x 0) :
    deriv (deriv (f ∘ x)) 0 =
      quad f (x 0) (deriv x 0) + fderiv ℝ f (x 0) (deriv (deriv x) 0) := by
  have b := (d.derivWithin (m:=1) (by norm_num)).differentiableAt (by norm_num)
  exact (chain_two c ((d.eventually (by norm_num)).mono
    fun _ h => (h.differentiableAt (by norm_num)).hasDerivAt) b.hasDerivAt).deriv

end Calculus

theorem right_zero {f : ℝ → ℝ} {r : ℝ} (d : HasDerivAt f r 0) (z : f 0 = 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t = 0) : r = 0 := by
  exact le_antisymm (sign_right d (h.mono fun _ e => le_of_eq (e.trans z.symm)))
    (neg_nonpos.mp (sign_right d.neg (h.mono fun _ e => by simp [e,z])))

theorem right_first_second {f : ℝ → ℝ} (c : ContDiffAt ℝ 2 f 0) (z : f 0 = 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t = 0) :
    deriv f 0 = 0 ∧ deriv (deriv f) 0 = 0 := by
  have b := right_zero (c.differentiableAt (by norm_num)).hasDerivAt z h
  refine ⟨b,right_zero ((c.derivWithin (m:=1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt b ?_⟩
  obtain ⟨s,p,i⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [Ioo_mem_nhdsGT p] with t ht
  exact ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ j => i j)).deriv

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
