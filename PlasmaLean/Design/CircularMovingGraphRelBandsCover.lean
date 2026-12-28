/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsInterval

/-! # Continuous families of meridional centres on the corrected faces -/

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
open Conduction.Transit
namespace Bands

variable {κ : ℝ≥0} {ρ R K d : ℝ} {x n : Space} {q : Plane}
    {Ψ : Space ≃ₜ Space} {j : CurvedFace}


def radius (κ : ℝ≥0) (ρ : ℝ) := spanCost κ ρ 14 * 3

theorem radius_pos (κ : ℝ≥0) (p : 0 < ρ) : 0 < radius κ ρ :=
  mul_pos (spanCost_pos _ p (by norm_num)) (by norm_num)

structure Cover (Ψ : Space ≃ₜ Space) (j : CurvedFace) (R K : ℝ)
    (P : Fin 4 → ℝ → Space) : Prop where
  cont : ∀ i, Continuous (P i)
  zero : ∀ i v, P i v 1 = 0
  face : ∀ i v, ∃ q, P i v = movedPoint Ψ j q ∧ Admits K (outward Ψ j q)
  many : ∀ d : ℝ, 1 ≤ d → ∀ x ∈ sheetBand Ψ j d 13, |x 1| ≤ 2 →
    ∃ V ⊆ window, MeasurableSet V ∧ volume.real V = d⁻¹ ∧
      ∀ v ∈ V, ∃ i, dist x (d • P i v) ≤ R

theorem angle (i : Fin 4) : meridians 0 i ∈ window ∧ sin (meridians 0 i) = 0 := by
  have p := pi_pos
  fin_cases i <;> simp [meridians,window,sin_two_pi, pi_pos.le, two_pi_pos.le,show π ≤ 2*π by linarith]

def param (i : Fin 4) (v : ℝ) : Plane := (max 0 (min v (2*π)),meridians 0 i)

theorem param_good (i : Fin 4) (v : ℝ) : param i v ∈ window ×ˢ window :=
  ⟨⟨le_max_left .., max_le two_pi_pos.le (min_le_right ..)⟩,(angle i).1⟩


end Bands

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
