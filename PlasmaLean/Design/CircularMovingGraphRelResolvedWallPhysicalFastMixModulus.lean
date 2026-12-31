/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMixUniform
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastModulus
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastMeshExistence

/-! # Reduction to the residual bound for positive interpolation -/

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

theorem mesh_modulus {R C T : ℝ} {P : Space → Pulse.Exterior.Profile}
    (m : ∀ h ∈ Ioc (0:ℝ) 1, ∃ I G, Mesh R h I G C)
    (e : ∀ {h : ℝ} {I G}, h ∈ Ioc (0:ℝ) 1 → Mesh R h I G C →
      LocalError d L hi (T*h) (mix I G P))
    (u : ∀ A : ℝ, ∃ U : ℝ, ∀ {h : ℝ} {I : Finset Space} {G : Space → Space → ℝ},
      0 < h → Mesh R h I G C → RadialTrial (mix I G P) →
        Diffusive.DragPrice (mix I G P) (Spatial.chargeUnit ε) A 10 U b.Q) :
    Modulus d L hi 0 := by
  intro A
  obtain ⟨U,g⟩ := u A
  let X := max 1 (max T U)
  refine ⟨X,le_max_left ..,b.Q,?_⟩
  intro h a
  obtain ⟨I,G,j⟩ := m h a
  obtain ⟨f,c,l,r⟩ := e a j
  have z : T*h ≤ h*X := by
    rw [mul_comm T]
    exact mul_le_mul_of_nonneg_left ((le_max_left ..).trans (le_max_right ..)) a.1.le
  refine ⟨mix I G P,⟨f,c.mono z,l,fun y t w => (r y t w).mono z⟩,?_⟩
  rw [pow_zero,div_one]
  intro D H t w x y
  obtain ⟨v,b⟩ := g a.1 j f D H t w x y
  exact ⟨v.mono ((le_max_right ..).trans (le_max_right ..)),b⟩

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
