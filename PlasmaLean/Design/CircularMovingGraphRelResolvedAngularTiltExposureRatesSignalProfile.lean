/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesSignalCold

/-! # Every subsequential tritium profile survives in every detector -/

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

namespace Rates

variable (a : Rates)

variable (d₀ : BalancedPulse b W S w Λ L F hi rate)

theorem detected (q : 0 < δ) : Mixed.Detected (Sensor.rim v w Λ δ) (a.signal d₀) := by
  obtain ⟨R,r,h⟩ := cold_all b
  obtain ⟨m,i,_,g⟩ := signal_floor d₀ (Sensor.permittivity d₀) (lt_min r q)
  have j : Sensor.rim v w Λ (min R δ) ⊆ Sensor.rim v w Λ δ :=
    fun _ z => ⟨z.1,z.2.trans (min_le_right ..)⟩
  have n (E : Space) (p : ‖E‖ = 1) :
      m ≤ ‖Sensor.probe (Sensor.rim v w Λ (min R δ)) E (a.signal d₀)‖ := by
    rw [a.signal_eq ((h d₀).mono (min_le_left ..))]
    exact g _ Subset.rfl E p
  refine ⟨m,i,?_,fun _ k _ p => (n _ p).trans (Relaxation.probe_mono (j.trans k) _ _)⟩
  exact (n _ (Layer.unit_axis 0)).trans (clm_norm (Relaxation.probe_cap _ (Layer.unit_axis 0)) _)

def profile :=
  response (a.slow (chargeUnit ε) L) (a.fast (chargeUnit ε) L) (source d₀)

theorem separation (q : 0 < δ) :
    Mixed.Separates (Sensor.rim v w Λ δ) (a.profile d₀) := by
  obtain ⟨_,_,_,h⟩ := a.damped d₀
  exact Mixed.separates h (a.detected d₀ q)

end Rates

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
