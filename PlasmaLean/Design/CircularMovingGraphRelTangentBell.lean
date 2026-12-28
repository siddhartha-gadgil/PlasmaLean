/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelTangentPatch
public import PlasmaLean.Design.CircularMovingGraphRelAxialBell
public import PlasmaLean.Design.CircularMovingGraphRelWindowGeometry

/-! # An integrable weight for a moving spatial ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c ε : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}

open Bath.Burn.Retain PlasmaLean.Contract

open Spatial Stress Forms
open scoped RealInnerProductSpace

open Vacuum CoilControl.SmoothBoundary Real
open scoped ContDiff Interval
open MeteredRun
open Fields.QSRank MaxwellGroup Discrepancy.Rays.Maxwell.Actual
namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic


open Design.RationalStellarator

open scoped NNReal
open Flights GraphMetric.Dilation


open PlanarResponse PlanarResponse.Opening
namespace Transit

variable {κ : ℝ≥0} {ρ h : ℝ} {x n : Space} {q : Plane}


theorem bell_smooth : ContDiff ℝ ∞ bell := by
  have h : ContDiff ℝ ∞ (fun x : Space => ‖x‖^2) := contDiff_id.norm_sq (𝕜:=ℝ)
  exact ((contDiff_const.add h).pow 2).inv (by intro x; positivity)

theorem bell_slope (x v : Space) : ‖fderiv ℝ bell x v‖ ≤ 2*bell x*‖v‖ := by
  have d := (((hasDerivAt_id' (‖x‖^2)).const_add 1).pow 2).inv (by dsimp; positivity)
  have e := (hasFDerivAt_id (𝕜:=ℝ) x).norm_sq
  have f : fderiv ℝ bell x v =
      -(2*(1+‖x‖^2))/((1+‖x‖^2)^2)^2 * (2*⟪x,v⟫) := by
    have y := DFunLike.congr_fun (d.comp_hasFDerivAt x e).fderiv v
    simpa [bell,Function.comp_def,two_smul,two_mul,mul_add] using! y
  rw [f,Real.norm_eq_abs,abs_mul,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*(1+‖x‖^2)),
    abs_of_pos (by positivity : 0 < ((1+‖x‖^2)^2)^2),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x v)
    (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ 2*(1+‖x‖^2)/((1+‖x‖^2)^2)^2)).trans ?_
  unfold bell
  field_simp
  nlinarith [mul_nonneg (sq_nonneg (‖x‖-1)) (norm_nonneg v)]

def lamp (p x : Space) := bell ((40:ℝ)⁻¹ • (x-p))

theorem lamp_integrable (p : Space) : Integrable (lamp p) :=
  (bell_integrable.comp_smul (by norm_num : (40:ℝ)⁻¹ ≠ 0)).comp_sub_right p

theorem lamp_slow (p : Space) : Slow (lamp p) := by
  refine ⟨bell_smooth.comp (show ContDiff ℝ ∞ (fun x : Space => (40:ℝ)⁻¹ • (x-p))
    by fun_prop),fun x => ⟨bell_nonneg _,inv_le_one_of_one_le₀
      (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))⟩,?_⟩
  intro x v
  let y := (40:ℝ)⁻¹ • (x-p)
  have d := ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const p).const_smul ((40:ℝ)⁻¹)
  have e : fderiv ℝ (lamp p) x v = fderiv ℝ bell y ((40:ℝ)⁻¹ • v) :=
    DFunLike.congr_fun (((bell_smooth.differentiable (by simp) y).hasFDerivAt.comp x d).fderiv) v
  rw [e]
  refine (bell_slope ..).trans_eq ?_
  rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ (40:ℝ)⁻¹)]
  change 2*bell y*(40⁻¹*‖v‖) = bell y / 20 * ‖v‖
  ring


end Transit

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
