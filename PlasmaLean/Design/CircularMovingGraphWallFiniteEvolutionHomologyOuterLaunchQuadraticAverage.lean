/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchQuadraticColumn

/-! # Regularity of compact angular averages -/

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

theorem mean_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) {f : Plane → ℝ → E} (c : ContDiff ℝ n (Function.uncurry f))
    (r : ℝ) : ContDiff ℝ n (fun z => ∫ t in (0:ℝ)..r, f z t) := by
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      c.continuous continuous_const
  | succ n ih =>
    rw [Nat.cast_succ] at c ⊢
    let g := fun z t => fderiv ℝ (fun x => f x t) z
    have d (z) : HasFDerivAt (fun z => ∫ t in (0:ℝ)..r, f z t) (∫ t in (0:ℝ)..r, g z t) z :=
      intervalIntegral.hasFDerivAt_integral_of_contDiffOn
        (f := f) univ_mem ((c.of_le (by simp)).contDiffOn)
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun z => (d z).differentiableAt,by simp,?_⟩
    rw [funext fun z => (d z).fderiv]
    apply ih (f:=g)
    have j : Function.uncurry g = fun z =>
        (fderiv ℝ (Function.uncurry f) z).comp (ContinuousLinearMap.inl ℝ Plane ℝ) := by
      ext1 ⟨z,t⟩
      have h := (c.differentiable (by simp) (z,t)).hasFDerivAt.comp z
        ((hasFDerivAt_id (𝕜:=ℝ) z).prodMk (hasFDerivAt_const t z))
      exact h.fderiv
    rw [j]
    exact (c.fderiv_right le_rfl).clm_comp contDiff_const

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
