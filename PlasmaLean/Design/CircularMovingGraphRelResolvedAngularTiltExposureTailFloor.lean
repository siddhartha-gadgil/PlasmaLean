/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltExposureTailSignal
public import PlasmaLean.Design.CircularMovingGraphRelResolvedRelaxationWindow

/-! # A uniform signal floor for all unit directions and all larger detectors -/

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

theorem signal_nonzero (d : BalancedPulse b W S w Λ L F hi rate)
    (p : 0 < ε) {E : Space} (n : ‖E‖ = 1) (q : 0 < δ) :
    Sensor.probe (Sensor.rim v w Λ δ) E (signal d) ≠ 0 := by
  obtain ⟨R,r,h⟩ := cold_all b
  have j : Sensor.rim v w Λ (min R δ) ⊆ Sensor.rim v w Λ δ :=
    fun _ z => ⟨z.1,z.2.trans (min_le_right ..)⟩
  have m := Relaxation.probe_mono j E (signal d)
  rw [((h d).mono (min_le_left ..)).signal_eq] at m
  exact norm_pos_iff.mp (lt_of_lt_of_le
    (norm_pos_iff.mpr (static_nonzero d p n (lt_min r q))) m)

theorem signal_floor (d : BalancedPulse b W S w Λ L F hi rate)
    (p : 0 < ε) (q : 0 < δ) :
    ∃ m > (0:ℝ), m ≤ ‖signal d‖ ∧
    ∀ D : Set Space, Sensor.rim v w Λ δ ⊆ D →
    ∀ E : Space, ‖E‖ = 1 → m ≤ ‖Sensor.probe D E (signal d)‖ := by
  obtain ⟨m,a,g⟩ := Relaxation.norm_floor _ _ (fun _ n => signal_nonzero d p n q)
  refine ⟨m,a,?_,fun _ u _ n => (g _ n).trans (Relaxation.probe_mono u _ _)⟩
  have k := (Sensor.probe (Sensor.rim v w Λ δ) (Layer.axis 0)).le_of_opNorm_le
    (Relaxation.probe_cap _ (Layer.unit_axis _)) (signal d)
  rw [one_mul] at k
  exact (g _ (Layer.unit_axis _)).trans k

end Exposure

end Onset
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
