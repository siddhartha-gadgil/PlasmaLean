/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailExpansion
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailDecay
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialSlow
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureVirialNonzero

/-! # On a cold rim the bias is exactly the static tritium signal -/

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

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem damped :
    ∃ B, Damped (fast (chargeUnit ε) L) (source d₀) (finalSource d₀)
      (gap L) ‖current (chargeUnit ε) L‖ B := by
  obtain ⟨B,p,h⟩ := source_decay d₀
  exact ⟨B,gap_pos L,norm_nonneg _,p,source_cont d₀,fast_cont _ _,h,fun _ => fast_bound _ _⟩

def signal :=
  bias (slow (chargeUnit ε) L) (fast (chargeUnit ε) L) (source d₀) (finalSource d₀)

theorem Off.sensor (h : Off d δ) (E : Space) (a : 0 ≤ s) :
    Sensor.probe (Sensor.rim v w Λ δ) E
      (slow (chargeUnit ε) L (source d s - finalSource d)) = 0 := by
  rw [map_sub,map_sub,sub_eq_zero]
  apply Lp.ext
  filter_upwards [Sensor.probe_ae _ E (slow (chargeUnit ε) L (source d s)),
    Sensor.probe_ae _ E (slow (chargeUnit ε) L (finalSource d)),h.slow_eq a] with z u v w
  rw [u,v,w]

theorem Off.signal_eq (h : Off d δ) (E : Space) :
    Sensor.probe (Sensor.rim v w Λ δ) E (signal d) =
      Sensor.probe (Sensor.rim v w Λ δ) E (static (chargeUnit ε) L (finalSource d)) := by
  obtain ⟨B,b⟩ := damped d
  rw [signal,bias,fast_integral,map_add,add_eq_right]
  rw [← (Sensor.probe (Sensor.rim v w Λ δ) E).integral_comp_comm
    (b.slow_tail (slow (chargeUnit ε) L)).integrable]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s u
  exact h.sensor E (le_of_lt u)

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
