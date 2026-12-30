/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMeasuredForce
public import PlasmaLean.Design.CircularMovingGraphRelMatchedMeasureAbsorbed

/-! # Joint SI bulk, force and absorbed gain for the balanced family -/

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
open MeteredRun Column Rel.Kernel.Local.Reaction Stress
variable {r : Measurement d} {t : ℝ} {g : Radials b y L hi}


open Pulse.Transport

/-- These conclusions apply to one choice of all-time representatives.
The force and mean-square errors decay as the inverse physical length. -/
structure Performance (r : Measurement d) (y : Zone v.a c 0.9)
    (C E B Z R : ℝ) : Prop where
  phase : Compared r.cells x y Λ (C*Λ^2)
  electromagnetic : FieldsCompared d (C*Λ^2)
  paid : Setup.Paid r.cells
  budget : Setup.Budget r.cells Λ
  absorbed : Stability.Absorbed Λ r.cells
    (Stability.released v.v Λ v.a.p b.P r.cells 10)
  joules : 16.398 < 17589 * Fusion.keV *
    (10^20 * (SI.light*Λ)^3 * Stability.released v.v Λ v.a.p b.P r.cells 10) /
      (Setup.kinetic r.cells + ∫ z, Setup.localLoss r.cells z)
  bulk : r.Bulk E B Z
  force : r.WeakForce R

theorem performance (g : Radials b y L hi) (pe : 0 < ε) (K : ℝ) :
    ∃ C > (0:ℝ), ∀ w : ℝ, 0 < w → ∃ E B Z R : ℝ, ∀ᶠ Λ : ℝ in atTop,
      ∀ {W S} {rate : Fin 6 → ℝ → ℝ} {d : BalancedPulse b W S w Λ L F hi rate},
        Sample.Singular L rate → ∀ {r : Measurement d}, ExactFields r K →
          Performance r y (C*(w+14)) E B Z R := by
  obtain ⟨C,p,h⟩ := g.joint
  obtain ⟨A,_,j⟩ := propagated_volume v
  obtain ⟨C₀,bd⟩ := v.cap
  refine ⟨C,p,?_⟩
  intro w pw
  let P := C*(w+14)
  refine ⟨eScale ε ^ 2 * SI.light^3 * P / SI.light^2,
    bScale ε ^ 2 * SI.light^3 * P / SI.light^2,
    Measurement.stressBudget b.P b.N L * P / SI.light^2,
    forcePrice L ε K C₀ P (A*(w+13)) / SI.light^2,?_⟩
  filter_upwards [h w pw,j w pw,eventually_gt_atTop (threshold x y P (eventPrice b hi))]
    with Λ s m t W S rate d sg r f
  obtain ⟨a,i⟩ := s d sg _ r.traces
  exact ⟨a,i,Setup.paid r.traces,Setup.budget r.traces,
    g.absorbed d r.traces a t,g.paid_gain d r.traces a t,
    Measurement.bulk g a i,Measurement.weak_force bd pe g f a i m⟩

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
