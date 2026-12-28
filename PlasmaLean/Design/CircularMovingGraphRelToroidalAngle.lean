/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.VacuumBoozerTorus
public import PlasmaLean.Theory.Fields.CylAlgebra
public import PlasmaLean.Design.CircularMovingGraphRelCrossScenarios

/-! # A vacuum probe calibrated by angular periods on every lifted path -/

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

open VacuumBoozer

/-- The harmonic angular form away from the axis, normalized to give turns. -/
def turn : Space → Space := (2*π)⁻¹ • toroidal

theorem turn_harmonic : VacuumField Design.RationalStellarator.domain turn :=
  toroidal_vacuum.smul _

theorem turn_norm (z : Space) (hz : 0 < r2 z) :
    ‖turn z‖ = (2*π)⁻¹ * (√(r2 z))⁻¹ := by
  rw [turn, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  congr 1
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [inv_pow,sq_sqrt hz.le,EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [toroidal,winv,mul_pow]
  rw [← add_mul,add_comm (z 1 ^ 2)]
  change r2 z * (r2 z ^ 2)⁻¹ = _
  field_simp

/-- The circulation is the change in lifted angle in turns. The radius
and height need only make the spatial path differentiable. -/
theorem turn_circulation {ρ ϕ ζ k : ℝ → ℝ} {w : ℝ → Space} {u t : ℝ}
    (hγ : ∀ s ∈ uIcc u t, HasDerivAt (fun a => cylPoint (ρ a) (ϕ a) (ζ a)) (w s) s)
    (hϕ : ∀ s ∈ uIcc u t, HasDerivAt ϕ (k s) s)
    (hρ : ∀ s ∈ uIcc u t, 0 < ρ s) (h : IntervalIntegrable k volume u t) :
    (∫ s in u..t, ⟪turn (cylPoint (ρ s) (ϕ s) (ζ s)), w s⟫) =
      (ϕ t - ϕ u) / (2*π) := by
  rw [div_eq_inv_mul,← intervalIntegral.integral_eq_sub_of_hasDerivAt hϕ h,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [turn,Pi.smul_apply,real_inner_smul_left,
    inner_toroidal_of_hasDerivAt (hγ s hs) (hϕ s hs) (hρ s hs)]

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
