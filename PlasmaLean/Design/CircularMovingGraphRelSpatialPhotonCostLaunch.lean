/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialPhotonCostLab

/-! # Spatial launch stocks with moment-preserving perturbations -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace PhotonCost
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic Column MaxwellGroup

variable {τ b c ε Λ tol : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}
    (r : MeteredRun d.v d.H x y ε P P₀ R N Q L s rate d.W C Λ tol)

/-- Actual inner and entire occupied launch regions in metres. -/
def inner (d : Device τ b) (Λ : ℝ) :=
  Dilation.back (SI.light*Λ) ⁻¹' core d.v.R d.v.z

def occupiedZone (d : Device τ b) (Λ : ℝ) :=
  Dilation.back (SI.light*Λ) ⁻¹' core d.v.S d.v.w

theorem inner_sub (d : Device τ b) (Λ : ℝ) : inner d Λ ⊆ occupiedZone d Λ :=
  preimage_mono d.v.dom.nested

theorem inner_meas (d : Device τ b) (Λ : ℝ) : MeasurableSet (inner d Λ) :=
  d.v.dom.oi.measurableSet.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
    unfold Dilation.back; fun_prop).measurable

theorem occupiedZone_meas (d : Device τ b) (Λ : ℝ) : MeasurableSet (occupiedZone d Λ) :=
  d.v.dom.oo.measurableSet.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
    unfold Dilation.back; fun_prop).measurable

/-- Launch energy of the four thermal populations in joules per
cubic metre. The equality is global, including the interface collars. -/
theorem launch_lab :
    r.input.state.signals.lab 0 =ᵐ[volume] (occupiedZone d Λ).indicator
      (nominal (inner d Λ) (Fusion.keV*x.thermal 0) (Fusion.keV*y.thermal 0)) := by
  have e := r.clear.si.initial
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at e
  filter_upwards [e] with z h
  change r.system.lab 0 z = _
  rw [measured_lab r.certified.thermal]
  refine SI.System.Split.eq h (fun i => ?_) (fun o => ?_) (fun u => ?_)
  · rw [cellHeat_same i,cellHeat_inventory]; ring
  · rw [cellHeat_same o,cellHeat_inventory]; ring
  rw [u,cellHeat_zero,mul_zero]

/-- The electron density used for the measured startup denominator. -/
theorem launch_count :
    r.input.state.signals.count .electron 0 =ᵐ[volume]
      (occupiedZone d Λ).indicator (nominal (inner d Λ) 1 1) := by
  have h := r.valid.locality.initial univ .electron
  rw [Measure.restrict_univ] at h
  exact h

end PhotonCost
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
