/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronExit

/-! # First-exit estimates uniform in the detector region and the scattering rates -/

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
open Ballistic.Passage

/-- For every finite-volume receiver the signed exchange equals internal
emission minus inventory. For a convex receiver the outgoing term is
exactly the first exit of internally born neutrons. The other term counts
outside births still in the receiver at the terminal time. -/
theorem Controlled.neutron_flux (c : Controlled d L hi) (h : Chamber d L hi)
    (f : L ≤ F) (y : Isotropic d L hi Y) :
    ∃ V, RadialHistory b Y V ∧ ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → α 5 = 0 → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc (0:ℝ) 10,
      ∀ A : Set Space, MeasurableSet A → volume A ≠ ⊤ → ∀ q : Space → ℝ, Continuous q →
        (actual r A q true t - actual r A q false t = emitted r A q t - inventory r A q t) ∧
        (∀ o, |actual r A q o t - tally A q o t V| ≤
          Real.sqrt (volume.real A * ∫ v in Ballistic.Passage.band, q v ^2) * (C*η)) ∧
        (Convex ℝ A → |Ballistic.Passage.exit r A q t - tally A q true t V| ≤
          Real.sqrt (volume.real A * ∫ v in Ballistic.Passage.band, q v ^2) * (C*η)) := by
  obtain ⟨V,j,H,p,C,w,g⟩ := c.source_rate h f y
  refine ⟨V,j,H,p,10.5*C,by positivity,?_⟩
  intro η e α n a m K r t u A b k q f
  obtain ⟨Z,z,i,_⟩ := g η e α n m r
  obtain ⟨l,d⟩ := tested r n a z i w.le e h y j u b k f
  refine ⟨l,d,fun v => ?_⟩
  rw [exit_eq r v]
  exact d true

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
