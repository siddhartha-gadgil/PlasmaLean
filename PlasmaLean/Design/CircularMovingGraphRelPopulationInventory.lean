/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPopulationComparison

/-! # Exact total inventory and its contribution from the release layers -/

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

/-- This is the count of all six species in reference-density units.
The formula counts each D–T event as two particles in and two out. -/
def particlesAt (r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol) (t : ℝ) :=
  ∫ z, ‖r.phase t z‖

def referenceCount (v : TraceVacuum l j A₀ B₀ D₀ E₀) :=
  0.2 * volume.real (core v.R v.z) + 1.8 * volume.real (core v.S v.w)

theorem reference_pos (inner : (core v.R v.z).Nonempty) : 0 < referenceCount v := by
  have h := v.dom.oi.measure_pos volume inner
  have p := ENNReal.toReal_pos h.ne' (measure_mono (subset_closure (s:=core v.R v.z))
    |>.trans_lt v.dom.ci.measure_lt_top).ne
  change 0 < volume.real (core v.R v.z) at p
  unfold referenceCount
  exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) p)
    (mul_nonneg (by norm_num) measureReal_nonneg)

theorem population_initial :
    ∀ᵐ z ∂volume, ‖r.phase 0 z‖ =
      (Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z).indicator (fun _ => (0.2:ℝ)) z +
      (Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w).indicator (fun _ => (1.8:ℝ)) z := by
  have m := r.clear.si.initial
  rw [CompleteRun.scale_preimage,CompleteRun.scale_preimage] at m
  filter_upwards [m] with z hz
  have zero : (0:ℝ) ∈ Icc 0 10 := by simp
  rw [phase_norm]
  unfold MeteredRun.phase
  by_cases i : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z
  · rw [count_same _ (hz.first i),total_law.radial _ zero,indicator_of_mem i,
      indicator_of_mem (preimage_mono v.dom.nested i)]
    norm_num
  rw [indicator_of_notMem i]
  by_cases o : z ∈ Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w
  · rw [count_same _ (hz.second o i),total_law.radial _ zero,indicator_of_mem o]
    norm_num
  rw [hz.outside o,moment_zero,indicator_of_notMem o,zero_add]

theorem population_exact (sg : Sample.Singular L rate) (pl : 0 < Λ)
    {t : ℝ} (ht : t ∈ Icc 0 10) :
    particlesAt r t = (SI.light*Λ)^3 * referenceCount v := by
  have pd := mul_pos light_pos pl
  have m : Measurable (Dilation.back (SI.light*Λ)) := by unfold Dilation.back; fun_prop
  have i := m v.dom.oi.measurableSet
  have o := m v.dom.oo.measurableSet
  have ii : volume (closure (Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z)) < ⊤ :=
    (Dilation.scale_compact pd v.dom.ci).measure_lt_top
  have oo : volume (closure (Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w)) < ⊤ :=
    (Dilation.scale_compact pd v.dom.co).measure_lt_top
  have left : Integrable ((Dilation.back (SI.light*Λ) ⁻¹' core v.R v.z).indicator
      (fun _ => (0.2:ℝ))) := (integrable_indicator_iff i).mpr
        (integrableOn_const ((measure_mono subset_closure).trans_lt ii).ne)
  have right : Integrable ((Dilation.back (SI.light*Λ) ⁻¹' core v.S v.w).indicator
      (fun _ => (1.8:ℝ))) := (integrable_indicator_iff o).mpr
        (integrableOn_const ((measure_mono subset_closure).trans_lt oo).ne)
  have eq : particlesAt r t = particlesAt r 0 := by
    simp only [particlesAt,phase_norm r]
    exact count_global r total_law sg ht
  rw [eq,particlesAt,integral_congr_ae (population_initial r),
    integral_add left right,integral_indicator i,integral_indicator o,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,
    Dilation.volume_scale pd v.dom.oi.measurableSet,
    Dilation.volume_scale pd v.dom.oo.measurableSet,referenceCount]
  ring

end Conduction

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
