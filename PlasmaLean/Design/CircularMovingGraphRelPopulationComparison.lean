/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionInventory

/-! # A cap-independent estimate on the full six-species distribution -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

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



variable {P : Parameters} {P₀ R N Q L C Λ tol : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {W : Set Space}
variable (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol)

theorem phase_norm (t : ℝ) (z : Space) :
    ‖r.phase t z‖ = countMoment (fun _ => 1) (r.phase t z) := by
  rw [L1.norm_eq_integral_norm,countMoment]
  apply integral_congr_ae
  filter_upwards [r.traces.box t (Spatial.back z)] with p hp
  rw [mul_one]
  exact Real.norm_of_nonneg hp.1

theorem phase_integrable (t : ℝ) : Integrable (r.phase t) := by
  apply (integrable_norm_iff (r.phase_meas t)).mp
  exact (count_integrable r (fun _ => 1) t).congr
    (Eventually.of_forall fun z => (phase_norm r t z).symm)

/-- The same collar inventory is obtained at all times without assuming
that any individual particle stays in the collar. Both neutral and
charged products are included. -/
theorem population_collar (sg : Sample.Singular L rate) (pl : 0 < Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    let S := MeteredRun.collar v (SI.light*Λ) (SI.light*13)
    (∫ z in S, ‖r.phase t z‖) = (∫ z in S, ‖r.phase 0 z‖) ∧
    (∫ z in S, ‖r.phase t z‖) ≤ 2 * volume.real S := by
  simp only [phase_norm r]
  exact count_collar r total_law sg pl ht

variable {H' : Space → Space} {P' : Parameters} {P₀' R' N' Q' L' C' alt ε' : ℝ}
    {s' : Sensors} {rate' : Fin 6 → ℝ → ℝ} {W' : Set Space}
variable (u : MeteredRun v H' x y ε' P' P₀' R' N' Q' L' s' rate' W' C' Λ alt)

theorem same_outside {t : ℝ} (ht : t ∈ Icc 0 10) :
    ∀ᵐ z, z ∉ MeteredRun.collar v (SI.light*Λ) (SI.light*13) →
      r.phase t z = u.phase t z := by
  filter_upwards [r.phase_off ht,u.phase_off ht] with z a b hz
  by_cases w : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w
  · by_cases i : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z
    · exact ((a hz).first i).trans ((b hz).first i).symm
    exact ((a hz).second w i).trans ((b hz).second w i).symm
  exact ((a hz).outside w).trans ((b hz).outside w).symm

/-- Spatial integral of the full L¹ momentum distance, summed over all
six species. There is no matching requirement on collision coefficients,
cutoffs, profile amplitudes, sensors, or subsequence selection. -/
theorem population_pair (sg : Sample.Singular L rate) (sg' : Sample.Singular L' rate')
    (pl : 0 < Λ) {t : ℝ} (ht : t ∈ Icc 0 10) :
    (∫ z, ‖r.phase t z - u.phase t z‖) ≤
      4 * volume.real (MeteredRun.collar v (SI.light*Λ) (SI.light*13)) := by
  let S := MeteredRun.collar v (SI.light*Λ) (SI.light*13)
  have m : MeasurableSet S := (collar_compact v (mul_pos light_pos pl) _).measurableSet
  have i := phase_integrable r t
  have j := phase_integrable u t
  have s : (∫ z in Sᶜ, ‖r.phase t z - u.phase t z‖) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem m.compl,ae_restrict_of_ae (same_outside r u ht)] with z h e
    rw [e h,sub_self,norm_zero,Pi.zero_apply]
  have ij : Integrable (fun z => ‖r.phase t z - u.phase t z‖) := (i.sub j).norm
  have sum : Integrable (fun z => ‖r.phase t z‖ + ‖u.phase t z‖) := i.norm.add j.norm
  rw [← integral_add_compl m ij,s,add_zero]
  refine (integral_mono (μ:=volume.restrict S) ij.restrict
    sum.restrict (fun z => norm_sub_le _ _)).trans ?_
  rw [integral_add i.norm.restrict j.norm.restrict]
  exact (add_le_add (population_collar r sg pl ht).2
    (population_collar u sg' pl ht).2).trans_eq (by ring)

end Conduction

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
