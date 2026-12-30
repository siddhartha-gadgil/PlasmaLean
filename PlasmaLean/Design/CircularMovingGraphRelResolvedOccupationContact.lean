/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOccupationCharge

/-! # A scale-independent cost per volume for magnetic contact tests -/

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

open Gross.Tree.Kinetic
namespace Occupation
variable {D : Set Space} {i : Fin 4} {G : Space → ℝ≥0∞} {g : Space → ℝ}

variable (r : Measurement d) (h : d.Preserved y r.cells)
include h

theorem localized (reg : Cuts.Regular D) (m : MeasurableSet A)
    (q : A ⊆ protectedSI v W w Λ) (i : Fin 4)
    {b₀ b₁ b₂ a : ℝ} {P : Measure Book} {E : Set Book}
    {u : Gross.Transition.Jet Gross.Tree.Kinetic.State}
    (p : Gross.Tree.Kinetic.Process D r.system i P)
    (l : u ∈ tests r.system i) (pa : 0 < a)
    (j : ∀ᵐ z ∂P, z ∈ E →
      ∃ t ∈ Icc (z first).1 (z last).1 ∩ I, u.1 (travel z t) ≤ a)
    (b : ∀ᵐ s ∂occupied D r.system i 0 10,
      Maximal.collarCost r.system i u a s ≤ charge r.system A i b₀ b₁ b₂ s) :
    P.real E ≤ (Gross.Tree.Kinetic.incoming D r.system i 0 10).real {s | u.1 s < 4*a} +
      volume.real (A ∩ D) * cost x i (α i.castSucc.castSucc) b₀ b₁ b₂ :=
  (Maximal.localized reg p l pa j).trans <| add_le_add le_rfl
    (compare r h reg m q i (Maximal.cost_integrable reg l a) b)

end Occupation

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
