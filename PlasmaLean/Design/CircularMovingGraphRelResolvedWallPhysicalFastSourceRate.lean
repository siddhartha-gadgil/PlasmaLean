/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSourcePrefix

/-! # Global strong source limit including the ballistic neutron slot -/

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

namespace Charged

/-- Joint source limit for all six populations. For each fixed launch,
the radial curve and the constants precede the choice of the six angular
rates. The final coefficient may vanish. The time-integrated estimates
are for the uncorrected radial source and start at time zero. -/
theorem Controlled.source_rate (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ V, RadialHistory b Y V ∧ ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∃ Z : ℝ → RelJump.Square,
      (∀ t ∈ Icc (0:ℝ) 10, SourceAt v.a.p b.P (r.cells t) (Z t)) ∧
      Tracking Z V C η ∧ ∀ t ∈ Icc (0:ℝ) 10,
        (∫ s in Ioc (0:ℝ) t, dist (Z s) (V s)) ≤ 10.5*C*η ∧
        (∫ s in Ioc (0:ℝ) t, (dist (Z s) (V s))^2) ≤ 21*(C*η)^2 := by
  obtain ⟨V,j⟩ := radial_source h f y
  obtain ⟨H,p,C,w,g⟩ := c.source_gap h f y j
  refine ⟨V,j,H,p,C,w,?_⟩
  intro η e α n m K r
  obtain ⟨Z,z,i⟩ := actual_source r n f
  have l : Tracking Z V C η := ⟨z,j.1,g η e α n m r Z i⟩
  refine ⟨Z,i,l,?_⟩
  intro t u
  obtain ⟨_,_,k,_,q⟩ := l.prefix w.le e u
  exact ⟨k,q⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
