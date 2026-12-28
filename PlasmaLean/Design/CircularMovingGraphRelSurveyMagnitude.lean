/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSurveySelect

/-! # Exceptional times and modulation for every bounded measurable input -/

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

namespace Sections

open Sample


abbrev onPulse := (volume : Measure ℝ).restrict (Ioc 0 10)

def amount (j : ℝ → ℝ) := ∫ t, ‖j t‖ ∂onPulse

/-- The bound tolerates sign changes as well as arbitrary measurable
time selection. The last inequality bounds the length of a high-current event. -/
structure Small (j : ℝ → ℝ) (T : ℝ) : Prop where
  integrable : Integrable j onPulse
  size : amount j < T
  modulated : ∀ w : ℝ → ℝ, Measurable w → (∀ᵐ t ∂onPulse, |w t| ≤ 1) →
    Integrable (fun t => w t*j t) onPulse ∧ |∫ t, w t*j t ∂onPulse| < T
  high : ∀ H : ℝ, H * onPulse.real {t | H ≤ |j t|} < T

variable {j k : ℝ → ℝ} {T : ℝ}

theorem small (i : Integrable j onPulse) (b : amount j < T) : Small j T := by
  refine ⟨i,b,?_,?_⟩
  · intro w m u
    have e : ∀ᵐ t ∂onPulse, ‖w t*j t‖ ≤ ‖j t‖ := by
      filter_upwards [u] with t c
      rw [norm_mul,Real.norm_eq_abs (w t)]
      exact mul_le_of_le_one_left (norm_nonneg _) c
    refine ⟨i.norm.mono' (m.aestronglyMeasurable.mul i.aestronglyMeasurable) e,?_⟩
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le i.norm e).trans_lt b
  intro H
  simp only [amount,Real.norm_eq_abs] at b
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) i.abs H).trans_lt b

theorem small_of_ae (e : j =ᵐ[onPulse] k) (i : Integrable j onPulse)
    (b : amount j < T) : Small k T := by
  exact small (i.congr e) ((integral_congr_ae (e.mono fun _ m => congrArg norm m.symm)).trans_lt b)


end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
