/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronExact

/-! # Uniform neutron free flight from the radial birth spectrum -/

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
open Ballistic

/-- Zero neutron scattering. A single radial source, fixed before all five
charged rates, predicts the neutron density in the whole physical phase
space on every time slice. The comparison is in L², including the launch. -/
theorem Controlled.ballistic (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ V, RadialHistory b Y V ∧ ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 5 = 0 → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∃ Z : ℝ → RelJump.Square,
      (∀ t ∈ Icc (0:ℝ) 10, SourceAt v.a.p b.P (r.cells t) (Z t)) ∧
      Tracking Z V C η ∧ ∀ t ∈ Icc (0:ℝ) 10,
        (∀ᵐ z, ∀ᵐ w, cloud Z t (z,w) = r.cells t z (5,w)) ∧
        dist (cloud Z t) (cloud V t) ≤ 10.5*C*η := by
  obtain ⟨V,j,H,p,C,w,g⟩ := c.source_rate h f y
  refine ⟨V,j,H,p,C,w,?_⟩
  intro η e α n a m K r
  obtain ⟨Z,z,i,_⟩ := g η e α n m r
  refine ⟨Z,z,i,?_⟩
  intro t u
  obtain ⟨b₁,b₂,k,_⟩ := i.prefix w.le e u
  exact ⟨cloud_actual r n a u b₁ z,(cloud_error b₁ b₂).trans k⟩

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
