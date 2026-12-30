/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationLocal

/-! # Second-order potentials satisfy the local weak Poisson identity -/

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

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

namespace CollarField
open Geometry Audit.Custom
open CoilControl.Newtonian Newtonian.Smooth
open Fields.QSRank AmbientShift

variable {U D N : Set Space} {x : Space} {B X : Space → Space} {u v d : Space → ℝ}
    {i : CurvedFace} {Ψ : Space ≃ₜ Space} {b : Audit.Custom.Normal Ψ i}

private def pair (c : ContDiff ℝ 2 u) (k : HasCompactSupport u) : Potential univ where
  u := u
  Y := gradient u
  cu := c.of_le (by norm_num)
  cy := (gradient_test c).1
  decay := by
    apply tendsto_const_nhds.congr'
    filter_upwards [k.isCompact.compl_mem_cocompact] with x hx
    exact (image_eq_zero_of_notMem_tsupport hx).symm
  grad := fun _ _ _ => inner_gradient_left.symm

theorem weak (c : ContDiff ℝ 2 u) (k : HasCompactSupport u)
    (h : EqOn (GraphJet.lap u) v U) : WeakPoisson U u v := by
  intro φ r p s
  have a := (gradient_test c).1
  have b := (gradient_test (r.of_le (by norm_num) : ContDiff ℝ 2 φ)).1
  have m : Integrable (fun x => u x * fieldDiv (gradient φ) x) :=
    (c.continuous.mul (continuous_fieldDiv b)).integrable_of_hasCompactSupport
      (show HasCompactSupport (u * fieldDiv (gradient φ)) from k.mul_right)
  have n : Integrable (fun x => φ x * fieldDiv (gradient u) x) :=
    (r.continuous.mul (continuous_fieldDiv a)).integrable_of_hasCompactSupport
      (show HasCompactSupport (φ * fieldDiv (gradient u)) from p.mul_right)
  have t : (fun x => v x * φ x) = fun x => φ x * fieldDiv (gradient u) x := by
    funext x
    by_cases e : x ∈ tsupport φ
    · rw [← h (s e),mul_comm]
      rfl
    simp [image_eq_zero_of_notMem_tsupport e]
  have z : ContDiff ℝ 1 (greenVector u φ) :=
    ((c.of_le (by norm_num)).smul b).sub ((r.of_le (by norm_num)).smul a)
  have w : HasCompactSupport (greenVector u φ) :=
    (show HasCompactSupport (u • gradient φ) from k.smul_right).sub
      (show HasCompactSupport (φ • gradient u) from p.smul_right)
  rw [t,← sub_eq_zero,← integral_sub m n,← integral_fieldDiv_eq_zero z w]
  exact integral_congr_ae (ae_of_all _ fun x => ((pair c k).pair_div
    (pair (r.of_le (by norm_num)) p) x trivial).symm)

theorem lap_congr (e : u =ᶠ[𝓝 x] v) :
    GraphJet.lap u =ᶠ[𝓝 x] GraphJet.lap v := by
  have g : gradient u =ᶠ[𝓝 x] gradient v := by
    filter_upwards [e.eventually_nhds] with y hy
    simp only [_root_.gradient,(show u =ᶠ[𝓝 y] v from hy).fderiv_eq]
  filter_upwards [g.eventually_nhds] with y hy
  rw [GraphJet.lap,GraphJet.lap,fieldDiv,fieldDiv,
    (show gradient u =ᶠ[𝓝 y] gradient v from hy).fderiv_eq]

end CollarField

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
