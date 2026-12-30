/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesDamped
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureRatesCold
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureMixedTestSeparates

/-! # The linear coefficient on a reaction-free rim is independent of all product rates -/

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

def signal (d : BalancedPulse b W S w Λ L F hi rate) :=
  bias (a.slow (chargeUnit ε) L) (a.fast (chargeUnit ε) L) (source d) (finalSource d)

theorem slow_test (h : Off d δ) (E : Space) (e : 0 ≤ s) :
    Sensor.probe (Sensor.rim v w Λ δ) E
      (a.slow (chargeUnit ε) L (source d s - finalSource d)) = 0 := by
  rw [map_sub,map_sub,sub_eq_zero]
  apply Lp.ext
  filter_upwards [Sensor.probe_ae _ E (a.slow (chargeUnit ε) L (source d s)),
    Sensor.probe_ae _ E (a.slow (chargeUnit ε) L (finalSource d)),a.slow_cold h e] with z u v w
  rw [u,v,w]

theorem fast_test (h : Off d δ) (E : Space) (e : 0 ≤ s) :
    Sensor.probe (Sensor.rim v w Λ δ) E (a.fast (chargeUnit ε) L s (finalSource d)) =
      Sensor.probe (Sensor.rim v w Λ δ) E (Exposure.fast (chargeUnit ε) L s (finalSource d)) := by
  apply Lp.ext
  filter_upwards [Sensor.probe_ae _ E (a.fast (chargeUnit ε) L s (finalSource d)),
    Sensor.probe_ae _ E (Exposure.fast (chargeUnit ε) L s (finalSource d)),a.fast_cold h e]
    with z u v w
  rw [u,v,w]

theorem signal_eq (h : Off d δ) (E : Space) :
    Sensor.probe (Sensor.rim v w Λ δ) E (a.signal d) =
    Sensor.probe (Sensor.rim v w Λ δ) E (Exposure.signal d) := by
  obtain ⟨c,A,B,b⟩ := a.damped d
  obtain ⟨_,m⟩ := Exposure.damped d
  let Q := Sensor.probe (Sensor.rim v w Λ δ) E
  rw [signal,bias,map_add,h.signal_eq,← fast_integral,← Q.integral_comp_comm b.fast_tail.integrable,
    ← Q.integral_comp_comm m.fast_tail.integrable,← Q.integral_comp_comm
      (b.slow_tail (a.slow (chargeUnit ε) L)).integrable]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s u
    exact a.slow_test h E (le_of_lt u)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s u
  exact a.fast_test h E (le_of_lt u)

end Rates

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
