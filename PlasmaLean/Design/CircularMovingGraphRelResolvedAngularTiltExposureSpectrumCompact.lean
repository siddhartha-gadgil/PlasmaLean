/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureSpectrumAveraged

/-! # Compactness of every bounded-dipole sequence and signal readout -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

variable {τ β c ε T M K₀ w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {e : ℝ} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}


open Pulse MaxwellGroup RelJump
open Pulse.Spatial Cuts
variable {α : Fin 6 → ℝ} {b : Family J x (chargeUnit ε) M 10}


variable {d : BalancedPulse b W S w Λ L F hi rate} {C₀ K : ℝ} {D : Set Space}
  {y : Zone v.a c 0.9} {z : ℝ → Space → Cell}
open WaveZone MaxwellGroup.Kirchhoff Discrepancy.Exterior

variable {A B V : MaxwellGroup.State} {I : ℝ → MaxwellGroup.State} {s t δ : ℝ}

namespace Onset
open Angular

variable {dc : BalancedPulse b W S w Λ L F hi (fun i z => α i/z^3)}


namespace Exposure
namespace Spectrum

variable {a : Spectrum} {X Y : ℝ → Species.Phase → ℝ} {T η γ R : ℝ}
    {y : ℕ → ℝ} {α : ℕ → Fin 6 → ℝ}

variable {A B : ℝ} (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem Path.dipole_limit (h : a.Path R y α)
    (u : Tendsto (fun n => α n 0) atTop (𝓝 A))
    (v₁ : Tendsto (fun n => α n 2) atTop (𝓝 B)) :
    Tendsto (fun n => dipoles d₀ (α n) (y n)⁻¹) atTop (𝓝 (shift d₀ A B)) := by
  have w : Tendsto (fun n => pulseSlope d₀.profile.data (α n) 0) atTop
      (𝓝 (shift d₀ A B)) := by
    simp only [pulseSlope_zero,shift]
    exact (u.smul tendsto_const_nhds).add (v₁.smul tendsto_const_nhds)
  have k : Tendsto (fun n =>
      dipoles d₀ (α n) (y n)⁻¹ - pulseSlope d₀.profile.data (α n) 0) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε p
    obtain ⟨σ,l,g⟩ := small_active d₀ (show 0 < max 1 R from zero_lt_one.trans_le
      (le_max_left ..)) (half_pos p)
    filter_upwards [h.high.inv_tendsto_atTop.eventually (gt_mem_nhds l)] with n m
    rw [dist_zero_right]
    exact (g _ (h.pos n) ((h.left n).trans (le_max_right ..))
      ((h.right n).trans (le_max_right ..)) _ ⟨inv_pos.mpr (h.py n),m.le⟩).trans_lt
      (half_lt_self p)
  simpa only [sub_add_cancel,zero_add] using k.add w

theorem Path.model_limit (h : a.Path R y α)
    (u : Tendsto (fun n => α n 0) atTop (𝓝 A))
    (v₁ : Tendsto (fun n => α n 2) atTop (𝓝 B)) :
    Tendsto (fun n => model d₀ (α n) (y n)⁻¹) atTop
      (𝓝 (a.signal d₀ + shift d₀ A B)) :=
  (h.signal_limit d₀).add (h.dipole_limit d₀ u v₁)

set_option maxHeartbeats 600000 in
theorem directions (D : Set Space) {I : ℕ → MaxwellGroup.State} {U : MaxwellGroup.State}
    {e : ℕ → Space} {E : Space} (u : Tendsto I atTop (𝓝 U))
    (j : Tendsto e atTop (𝓝 E)) :
    Tendsto (fun n => Sensor.probe D (e n) (I n)) atTop (𝓝 (Sensor.probe D E U)) :=
  by
    have c : Continuous (fun p : Space × MaxwellGroup.State =>
        Sensor.probeFamily D p.1 p.2) :=
      ((Sensor.probeFamily D).continuous.comp continuous_fst).clm_apply continuous_snd
    have h : Tendsto (fun n => (e n,I n)) atTop (𝓝 (E,U)) := j.prodMk_nhds u
    change Tendsto (fun n => Sensor.probeFamily D (e n) (I n)) atTop
      (𝓝 (Sensor.probeFamily D E U))
    simpa only [Function.comp_def] using (c.tendsto (E,U)).comp h

end Spectrum
end Exposure
end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
