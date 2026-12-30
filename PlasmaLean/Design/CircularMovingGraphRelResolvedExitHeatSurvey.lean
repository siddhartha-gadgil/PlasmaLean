/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedExitHeatTori

/-! # Simultaneous Brownian first-exit counts and outgoing kinetic energy -/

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
open Crossing
variable (r : Measurement d)

/-- A common choice of phase-space trajectory laws for all measurements,
one per thermal species. The normalization for heat is initial electron
count. The normalization for particle counts is the initial inventory of
the selected species. -/
structure ThermalSurvey (D : Set Space) (l frac joules : ℝ)
    (P : Fin 4 → Measure Gross.Tree.Kinetic.Book) : Prop where
  laws : ∀ i, ∃ B, Gross.Tree.Kinetic.WeakSDE D r.system i (P i) B
  first : HeatBudget P (Gross.region (core v.pair.R v.pair.z) (SI.light*Λ)) joules ∧
    ∀ j, ExteriorBudget (P (position j)) (Gross.region (core v.pair.R v.pair.z) (SI.light*Λ)) frac
  second : HeatBudget P (Gross.region (core v.pair.S v.pair.w) (SI.light*Λ)) joules ∧
    ∀ j, ExteriorBudget (P (position j)) (Gross.region (core v.pair.S v.pair.w) (SI.light*Λ)) frac
  spheres : ∀ U δ, v.Fits U δ → ∀ ρ ∈ Icc l δ,
    let C := SI.light*Λ
    HeatBudget P (ball (C • U) (C*ρ)) joules ∧
    ∀ j, P (position j) (Crossing.exits (C • U) (C*ρ) I) ≤
      ENNReal.ofReal (frac/2) * P (position j) (residents (ball (C • U) (C*ρ)) 0)

theorem thermal_survey {K C loss : ℝ} (m : Measured r y K C) (w : r.ExitControl D l loss)
    (s : r.Survey l frac joules) (pl : 0 < l) (ha : ∀ i, 0 ≤ α i) :
    ∃ P, r.ThermalSurvey D l frac joules P := by
  obtain ⟨A,k⟩ := w.observed
  choose P B g using fun i => r.kinetic_sde m.preserved k i (ha _)
  have f (i : Fin 4) := (g i).toDynamics
  have t := r.marked_heat_budget m.preserved k m.fields f s
  have c (j : PulseSpecies) := r.marked_budget m.preserved k s j (f _)
  refine ⟨P,fun i => ⟨B i,g i⟩,⟨t.1,fun j => (c j).1⟩,⟨t.2,fun j => (c j).2⟩,?_⟩
  intro U δ a ρ h
  exact ⟨r.sphere_heat_budget m.preserved k m.fields f s pl a h,
    fun j => r.sphere_budget m.preserved k s pl a h j (f _)⟩

end Measurement

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
