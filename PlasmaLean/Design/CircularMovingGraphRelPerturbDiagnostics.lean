/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbScenarios
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdge
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionDevice
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionRelative

/-! # Exterior current measurements for perturbed operating families -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace


namespace Device

variable {τ b c ε : ℝ} (d : Device τ b)

open ExteriorPeriod

/-- Fix the exterior family before specifying either homogeneous burn,
the scattering coefficients, the observer, or the angular perturbation.
The resulting operating records support the same flux, current and
active-boundary diagnostics as the nominal records. -/
theorem robust_diagnostics (burn : d.RobustBurn) :
    ∃ δ, Strip d.v d.W d.o d.Ψ δ ∧
      ∀ {c : ℝ} (x : Zone d.a c 1) (y : Zone d.a c 0.9) (ε : ℝ), 0 < ε →
        d.RobustOperation x y ε (fun Λ E U => d.markedCuts Λ E U ∧
          Clear d.v d.W d.o d.Ψ δ (SI.light*Λ)) := by
  obtain ⟨δ,h,_⟩ := d.exterior_family
  refine ⟨δ,h,?_⟩
  intro c x y ε he
  apply d.robust_operation burn he
  obtain ⟨B,r,sub,l,u,p,lt,g⟩ := (show d.Survey x y d.markedCuts from d.anchored_plans x y)
  refine ⟨B,r,sub,l,u,p,lt,fun C => ?_⟩
  filter_upwards [g C,h.eventually_clear d.wall.reg] with Λ a b
  obtain ⟨q,w⟩ := a
  exact ⟨q,w,b⟩

end Device

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
