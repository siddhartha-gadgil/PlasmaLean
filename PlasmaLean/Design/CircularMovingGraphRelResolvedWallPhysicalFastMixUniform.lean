/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpacePrice
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMixSupport
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMixPrice
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastLipSeed

/-! # A choice of cells with uniformly bounded transport at every mesh size -/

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
open Forms Contract
open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic Gross.Tree.Kinetic.Joint
open Rel.Kernel.Local.Reaction Rel.Transfer RelJump
open MeteredRun Conduction Planar.Kinetic

namespace WallPhysical
open Occupation.Variable Orbit

variable {τ β c ε M w Λ L F : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9} {rate : Fin 6 → ℝ → ℝ}
    {S : ℝ → Ray.MatrixField} {u : Traces v} {J : Gaps u}
    {W : Set Space} {hi : Rel.Collision.A+7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {α : Fin 6 → ℝ}

namespace Fast
open Angular
variable {d : Loaded b W S w Λ} {η ρ s : ℝ} {χ ψ : Weight} {Y : ℝ → RelJump.Square}

theorem regular_mesh (d : Loaded b W S w Λ) (q : b.Q ≤ L)
    (hi : Rel.Collision.A+7000 ≤ F) {R : ℝ} (p : Λ*b.R ≤ R) :
    ∃ P : Space → Pulse.Exterior.Profile, ∃ B : Space → ℝ → Cell,
      (∀ z, ReferenceCell v.a (Sensors.radial _ b.box F hi) b.P 10 L (P z) (B z)) ∧
      (∀ z y, value (P z) 0 y =
        radialSeed x (Spatial.chargeUnit ε) (J.state w Λ (S (w/Λ))) (z,y)) ∧
      (∀ z i t, t ∈ Icc (0:ℝ) 10 → ∀ u, b.Q < ‖u‖ → P z i (t,u) = 0) ∧
      ∀ C A : ℝ, ∃ T : ℝ, ∀ {h : ℝ} {I : Finset Space} {G : Space → Space → ℝ},
        0 < h → Mesh R h I G C → RadialTrial (mix I G P) →
          Diffusive.DragPrice (mix I G P) (Spatial.chargeUnit ε) A 10 T b.Q := by
  obtain ⟨P,B,r,i,cap,J₀,j,g⟩ := uniform_reference d q hi
  obtain ⟨K,k,l⟩ := spatial_price d L hi
  refine ⟨P,B,r,i,cap,fun C A => ⟨Streaming.cost R C K b.Q J₀ (Spatial.chargeUnit ε) A,?_⟩⟩
  intro h I G ph m t
  refine Streaming.price m (fun z => (r z).smooth) t _ _ ph k.le j g
    (fun z j t ht => (l r i z j t ht).1) cap ?_
  exact fun z e t ht => value_vacant d (r z) (i z) (lt_of_le_of_lt p
    ((lt_add_one R).trans_le e)) ht

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
