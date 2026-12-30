/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedFleetSite

/-! # A common estimate on the pressure interfaces for all angular strengths -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched
namespace Resolved
open Mild Rel.Transfer Mollifier Column
open Mild.Pulse Flight Rel.Kernel.Local.Reaction PhaseData
open scoped Classical
open Spatial Cuts PhotonCost Withdrawal
namespace Removal
open Distributed MeteredRun Forms Contract Vacuum
open scoped Interval

open Gross.Tree.Kinetic
open Orbit.Magnetic

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {S : ℝ → Ray.MatrixField}
    {u : Traces v} {J : Gaps u} {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (chargeUnit ε) M 10} {α : Fin 6 → ℝ}
    {d : BalancedPulse b W S w Λ L F hi (fun i t => α i/t^3)} {r : Measurement d}
    {K C₁ C E B Z R ρ H ζ l joules frac : ℝ} {X : InterfacePrice}

open Gross.Tree.Kinetic.Joint

theorem face_prices (g : Radials b y L hi) (pe : 0 < ε) (p : 0 ≤ L)
    (pw : 0 < w) : ∃ X, FacePrice b y L hi w X := by
  obtain ⟨a,p₀,f⟩ := Interface.all_causal (y:=y) b L
  choose D E r using fun i j => Rapid.pressure_faces g pe p i j pw
  have e := eventually_all.mpr fun i => eventually_thermal fun j => (r i j).2.2
  refine ⟨⟨a,p₀,D,E,fun i j => ⟨(r i j).1,(r i j).2.1⟩⟩,?_⟩
  unfold FacePrice
  filter_upwards [f,e] with Λ u k W S A B α d m Q K C p z o law
  refine ⟨u z o law,?_⟩
  intro i j h
  exact k i j p h z o (law i) (law (position j))

end Removal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
