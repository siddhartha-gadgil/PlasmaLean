/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSectionThreshold
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakTrace

/-! # SI current density from physical momentum support -/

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

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V D W : Set Space}
    {μ p₁ p₂ β C₁ δ : ℝ}
variable {P : Parameters} {P₀ R N Q L C Λ : ℝ} {s : Sensors}
    {rate : Fin 6 → ℝ → ℝ} {r : MeteredRun v H x y ε P P₀ R N Q L s rate W C Λ tol}

variable {ψ : Space → ℝ} {t : ℝ}


variable {κ : ℝ≥0} {ρ h b M u z₀ : ℝ}

open Stability.Peak
variable {X : ℝ}

theorem physical_phase (late : Late r.run M) (c : Continuous H)
    (sg : Sample.Singular L rate) (ht : t ∈ Icc 0 10) :
    ∀ᵐ z, ‖r.phase t z‖ ≤ phaseCap P N M := by
  have m : QuasiMeasurePreserving Spatial.back volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero light_pos.ne')
  filter_upwards [m.ae (late.closed c sg r.traces ht)] with z u
  have h := r.traces.box t (Spatial.back z)
  have b := integralTest_bound (φ := fun _ => (1:ℝ)) h u (C := 1) (fun _ _ => by simp)
  have e : ‖r.phase t z‖ = integralTest (fun _ => 1) (r.phase t z) := by
    rw [L1.norm_eq_integral_norm,integralTest]
    apply integral_congr_ae
    filter_upwards [h] with p hp
    rw [mul_one]
    exact Real.norm_of_nonneg hp.1
  rw [e]
  refine (le_abs_self _).trans ?_
  rw [mul_one,Real.norm_eq_abs] at b
  exact b

theorem physical_flow (late : Late r.run M) (c : Continuous H)
    (sg : Sample.Singular L rate) (he : 0 < ε) (ht : t ∈ Icc 0 10) :
    ∀ᵐ z, ‖flow r t z‖ ≤ cap ε P N M := by
  filter_upwards [physical_phase late c sg ht] with z h
  unfold flow
  split
  · rw [density_restore r he]
    change ‖(ε * electricUnit ε) * axisRead (Discrepancy.Exterior.cellFlow masses
      (charges (chargeUnit ε)) (r.phase t z))‖ ≤ _
    rw [norm_mul,cap,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.trans (le_abs_self _))
      (show 0 ≤ weightCap ε by unfold weightCap; positivity))
    rw [Discrepancy.Exterior.cellFlow,
      ← axisRead.integral_comp_comm (Discrepancy.Exterior.flow_int masses_pos _ _),
      L1.norm_eq_integral_norm,← integral_mul_const]
    apply norm_integral_le_of_norm_le ((L1.integrable_coeFn (r.phase t z)).norm.mul_const _)
    filter_upwards with p
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left ((axisRead.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Species.weight_norm masses _ masses_pos p) (norm_nonneg _)))
      (norm_nonneg _)
  rw [norm_zero]
  exact cap_nonneg _ _ _ _

end Sections

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
