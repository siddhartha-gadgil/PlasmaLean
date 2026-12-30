/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitFirst

/-! # Simultaneous first-exit controls for a single collection of SI histories -/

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

open Pulse SheetRun Column
open Pulse.Discrepancy Pulse.Discrepancy.Exterior Pulse.Discrepancy.Comparison
open Pulse.Exterior Mollifier
variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10} {a : Space} {z : ℝ → Space → Cell}

open Forms Contract

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)}

variable {A : Set Space} {X : Gross.Angle → Space} {U : Space} {R Z : ℝ → ℝ → ℝ}
    {δ ρ l frac joules : ℝ}

open Gross.Clock Gross.Cone
variable {D : Set Space}

namespace Measurement
variable (r : Measurement d)

/-- The same law for each scalar applies to all cuts. Fractions
refer to the mass present on a time slice or in a source cohort,
counting the event of at least one future exit. -/
structure ExitControl (D : Set Space) (l frac : ℝ) : Prop where
  observed : ∃ A, ObservationDomain v W w Λ A D
  records : Recorded D r.system r.input.state.signals
  paths : Histories D r.system r.input.state.signals
  first : Gross.Clock.Protection D r.system r.input.state.signals
    (Gross.region (core v.pair.R v.pair.z) (SI.light*Λ)) frac
  second : Gross.Clock.Protection D r.system r.input.state.signals
    (Gross.region (core v.pair.S v.pair.w) (SI.light*Λ)) frac
  spheres : ∀ U δ, v.Fits U δ → ∀ ρ ∈ Icc l δ,
    Gross.Clock.Protection D r.system r.input.state.signals (Gross.region (ball U ρ) (SI.light*Λ)) frac

theorem exit_control (h : d.Preserved y r.cells) (k : ObservationDomain v W w Λ A D)
    (pl : 0 < l) (pf : 0 < frac) (marks : v.ExitSize frac Λ) (big : 30/(frac*l) ≤ Λ) :
    r.ExitControl D l frac := by
  have t := r.marked_exits h k marks
  refine ⟨⟨A,k⟩,r.recorded h k,r.histories h k,t.1,t.2,?_⟩
  intro U δ fit ρ hρ
  have pd : 0 < SI.light*Λ := mul_pos light_pos d.length
  have pr := pl.trans_le hρ.1
  have j : (SI.light*Λ)*ρ ∈ Ioc (0:ℝ) ((SI.light*Λ)*δ) :=
    ⟨mul_pos pd pr,mul_le_mul_of_nonneg_left hρ.2 pd.le⟩
  rw [Gross.region,Dilation.scaled_region pd,Gross.scale_ball pd]
  refine r.first_exits h k (subset_closure.trans (r.physical_ball h fit j))
    ((Gross.ball_thin _ j.1).mono ((div_le_iff₀ j.1).mpr ?_))
  have b := (div_le_iff₀ (mul_pos pf pl)).mp big
  have c := mul_le_mul_of_nonneg_left hρ.1 (mul_pos d.length pf).le
  have a : 30 ≤ Λ * frac * ρ := by linarith only [b,c]
  linarith only [mul_le_mul_of_nonneg_left a light_pos.le]

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
