/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedSix
public import PlasmaLean.Design.CircularMovingGraphRelEveryGaussRun
public import PlasmaLean.Design.CircularMovingGraphRelEveryEnergyRun
public import PlasmaLean.Design.CircularMovingGraphRelEveryInitial

/-! # Gauss law and energy at every time of the measured smooth solution -/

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


variable {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

theorem Measurement.gauss (r : Measurement d) (pe : 0 < ε) (ha : ∀ i, 0 ≤ α i) :
    Cuts.Gauss (Dilation.back (SI.light*Λ) ⁻¹' v.W) 10 ε
      r.input.state.charge r.system.E := by
  obtain ⟨K,o,h,eq,_⟩ := r.witness
  have p := d.profile.initial d.width d.length b.compatible.1 b.compatible.2.1
    (b.volume d.length d.thin)
  exact Every.si_gauss d.evolution.whole r.traces p b.box d.evolution.meas
    (SheetRun.cube_rates ha rfl L).2.2 pe r.thermal o h eq

theorem Measurement.energy (r : Measurement d) (ha : ∀ i, 0 ≤ α i) :
    Every.EnergyBalance v.a.p b.P r.cells d.profile.data.total
      (field v d.width d.length) (v.H ∘ Dilation.back Λ) d.evolution.J := by
  have h : Continuous (v.H ∘ Dilation.back Λ) := v.field_continuous.comp
    (by unfold Dilation.back; fun_prop)
  exact Every.energy_balance r.traces d.evolution.whole b.box h.measurable
    ((h.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) d.evolution.meas (SheetRun.cube_rates ha rfl L).2.2
    d.evolution.raw d.evolution.total

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
