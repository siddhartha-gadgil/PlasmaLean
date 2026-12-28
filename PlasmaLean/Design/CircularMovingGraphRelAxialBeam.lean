/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAxialAngle

/-! # Fourth-order weights for transported particle counts -/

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


open Sample

def transverseL (φ : ℝ) : Space →L[ℝ] ℝ :=
  cos φ • (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ) -
  sin φ • (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ)

theorem transverseL_apply (φ : ℝ) (z : Space) : transverseL φ z = transverse φ z := by
  simp [transverseL,transverse,mul_comm]

def beam (φ : ℝ) (z : Space) : ℝ := ((1+(transverse φ z/40)^2)^2)⁻¹

theorem beam_slow (φ : ℝ) : Slow (beam φ) := by
  refine ⟨?_,?_,?_⟩
  · unfold beam transverse
    fun_prop (disch := intros; positivity)
  · intro z
    unfold beam
    exact ⟨by positivity,inv_le_one_of_one_le₀
      (one_le_pow₀ (le_add_of_nonneg_right (sq_nonneg _)))⟩
  intro z v
  let r := transverse φ z / 40
  let e := transverseL φ
  have d := (((((hasDerivAt_id' (e z)).div_const 40).pow 2).const_add 1).pow 2).inv
    (by dsimp; positivity)
  have g : fderiv ℝ (beam φ) z v =
      -(2*(1+r^2)*(2*r*(1/40))) / ((1 + r^2)^2)^2 * transverse φ v := by
    have k := DFunLike.congr_fun (d.comp_hasFDerivAt z e.hasFDerivAt).fderiv v
    unfold beam
    simpa [Function.comp_def,r,e,transverseL_apply] using k
  rw [g,norm_mul,Real.norm_eq_abs (transverse _ _)]
  have h : ‖-(2*(1+r^2)*(2*r*(1/40))) / ((1 + r^2)^2)^2‖ ≤ beam φ z / 20 := by
    change _ ≤ ((1+r^2)^2)⁻¹ / 20
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by positivity : 0 < ((1+r^2)^2)^2),
      abs_mul,abs_of_pos (by positivity : 0 < 2*(1+r^2)),abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos (by norm_num : (0:ℝ)<1/40)]
    field_simp
    nlinarith [sq_nonneg (|r|-1),sq_abs r]
  exact mul_le_mul h (transverse_norm _ _) (abs_nonneg _) ((norm_nonneg _).trans h)

theorem beam_back (φ : ℝ) (z : Space) :
    beam φ (Spatial.back z) = ((1+(transverse φ z/(40*SI.light))^2)^2)⁻¹ := by
  rw [beam,Spatial.back,transverse_scale,div_eq_inv_mul,div_eq_inv_mul (transverse φ z),
    mul_inv,←mul_assoc]

theorem beam_near {φ : ℝ} {z : Space} (h : |transverse φ z| ≤ 40*SI.light) :
    (1:ℝ)/4 ≤ beam φ (Spatial.back z) := by
  rw [beam_back,one_div]
  have l := light_pos
  have a : |transverse φ z/(40*SI.light)| ≤ 1 := by
    rwa [abs_div,abs_of_pos (by positivity : 0 < 40*SI.light),div_le_iff₀ (by positivity),one_mul]
  have b : 1+(transverse φ z/(40*SI.light))^2 ≤ 2 := by
    have x := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs,one_pow] at x
    linarith
  apply (inv_le_inv₀ (by norm_num) (by positivity)).mpr
  exact (pow_le_pow_left₀ (by positivity) b 2).trans (by norm_num)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
