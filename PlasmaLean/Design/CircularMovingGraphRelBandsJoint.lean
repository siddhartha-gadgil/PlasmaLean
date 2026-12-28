/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelBandsScan

/-! # Integrating a moving patch within a transverse slab -/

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

variable {P : Fin 4 → ℝ → Space} {z u : ℝ} {f : Space → ℝ}


def strip (z u : ℝ) := {x : Space | |x 1-z| ≤ u}

theorem strip_meas (z u : ℝ) : MeasurableSet (strip z u) :=
  measurableSet_le (by fun_prop) measurable_const

theorem hit_meas (l : Cover Ψ j R K P) (d : ℝ) (m : Measurable f) (i : Fin 4) :
    Measurable (Function.uncurry (hit P R d f i)) := by
  let E := {y : ℝ × Space | dist y.2 (d • P i y.1) ≤ R}
  have c : MeasurableSet E := (isClosed_le
    (continuous_snd.dist (((l.cont i).comp continuous_fst).const_smul d))
      continuous_const).measurableSet
  exact (m.comp measurable_snd).indicator c

theorem hit_joint (l : Cover Ψ j R K P) (d z u : ℝ)
    (m : Measurable f) (a : Integrable f) (i : Fin 4) :
    Integrable (Function.uncurry (hit P R d f i))
      ((volume.restrict window).prod (volume.restrict (strip z u))) := by
  let E := {y : ℝ × Space | dist y.2 (d • P i y.1) ≤ R}
  have c : MeasurableSet E := (isClosed_le
    (continuous_snd.dist (((l.cont i).comp continuous_fst).const_smul d))
      continuous_const).measurableSet
  have b : Integrable (fun y : ℝ × Space => f y.2)
      ((volume.restrict window).prod (volume.restrict (strip z u))) := by
    have j : Measurable (fun y : ℝ × Space => f y.2) := m.comp measurable_snd
    have : IsFiniteMeasure (volume.restrict window) := by unfold window; infer_instance
    rw [integrable_prod_iff j.aestronglyMeasurable]
    exact ⟨ae_of_all _ fun _ => a.restrict, integrable_const (∫ y in strip z u, ‖f y‖)⟩
  exact b.indicator c


end Bands

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
