/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelWindowGeometry

/-! # A moving Cauchy kernel with uniform relative derivative control -/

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


open Sample


/-- Centers and coordinates for this window are measured in light-seconds. -/
def screen (s : ℝ) (x : Space) : ℝ := (1 + ((x 1 - s)/20)^2)⁻¹

theorem screen_slow (s : ℝ) : Slow (screen s) := by
  refine ⟨?_,?_,?_⟩
  · unfold screen
    fun_prop (disch := intros; positivity)
  · intro x
    unfold screen
    exact ⟨by positivity,inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((x 1-s)/20)])⟩
  intro x v
  let e : Space →L[ℝ] ℝ := EuclideanSpace.proj 1
  let r := (x 1 - s) / 20
  have d := (((((hasDerivAt_id' (e x)).sub_const s).div_const 20).pow 2).const_add 1).inv
    (by dsimp; positivity)
  have g : fderiv ℝ (screen s) x v = -(2*r*(1/20)) / (1 + r^2)^2 * v 1 := by
    have k := DFunLike.congr_fun (d.comp_hasFDerivAt x e.hasFDerivAt).fderiv v
    unfold screen
    simpa [Function.comp_def,r,e] using k
  rw [g,norm_mul]
  have h : ‖-(2*r*(1/20)) / (1 + r^2)^2‖ ≤ screen s x / 20 := by
    change ‖-(2*r*(1/20)) / (1 + r^2)^2‖ ≤ (1+r^2)⁻¹ / 20
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by positivity : 0 < (1+r^2)^2),
      abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_pos (by norm_num : (0:ℝ)<1/20)]
    field_simp
    nlinarith [sq_nonneg (|r|-1),sq_abs r]
  exact mul_le_mul h (PiLp.norm_apply_le v 1) (norm_nonneg _) ((norm_nonneg _).trans h)

theorem screen_near {s : ℝ} {x : Space} (h : |x 1 - s| ≤ 20) :
    (1:ℝ)/2 ≤ screen s x := by
  rw [screen, one_div]
  apply (inv_le_inv₀ (by norm_num) (by positivity)).mpr
  obtain ⟨a,b⟩ := abs_le.mp h
  nlinarith [mul_nonneg (by linarith : 0 ≤ 20-(x 1 - s)) (by linarith : 0 ≤ 20+(x 1 - s))]

theorem screen_mass (x : Space) : (∫ s : ℝ, screen s x) = 20 * π := by
  let f := fun t : ℝ => (1 + t^2)⁻¹
  have a := Measure.integral_comp_inv_smul_of_nonneg volume f (by norm_num : (0:ℝ) ≤ 20)
  rw [Module.finrank_self,pow_one,smul_eq_mul,show (∫ t, f t) = π from integral_univ_inv_one_add_sq] at a
  have b := integral_sub_left_eq_self (fun t : ℝ => f ((20:ℝ)⁻¹ • t)) volume (x 1)
  simpa only [screen,f,div_eq_inv_mul,smul_eq_mul] using b.trans a

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
