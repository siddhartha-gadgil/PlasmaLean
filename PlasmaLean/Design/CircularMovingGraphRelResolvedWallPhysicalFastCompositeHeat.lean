/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCompositeDeposit

/-! # Global alpha deposition estimate, without a time delay -/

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

/-- No fast alpha is present at launch, even within the pressure
and current ramps. Hence the heat observable needs no initial correction.
The spatial estimate covers the full physical pulse. -/
theorem Controlled.deposit_rate (c : Controlled d L hi) (h : Chamber d L hi)
    (y : Isotropic d L hi Y) :
    ∃ H > (0:ℝ), ∃ C > (0:ℝ), ∀ η ∈ Ioc (0:ℝ) 1,
    ∀ α : Fin 6 → ℝ, (∀ i, 0 ≤ α i) → (∀ i, i ≠ 5 → H / η^2 ≤ α i) →
      ∀ {K} (r : Physical d L hi α K), ∀ t ∈ Icc 0 10, ∃ U : Total,
        ⇑U =ᵐ[Species.ν] ⇑(Y t) ∧
        Across (fun z => Operation.deposit v.a.p (r.cells t z) -
          Operation.deposit v.a.p (atPoint U z)) (min t η * C) := by
  obtain ⟨H,p,B,k,g⟩ := c.pairs h y
  obtain ⟨C,w,i⟩ := (deposit_read b L).energy (hi:=hi) (d:=d) k
  refine ⟨H,p,C,w,?_⟩
  intro η e α n a K r t u
  obtain ⟨X,U,A,Z,q,l₀⟩ := g η e α n a r t u
  refine ⟨U,q.radial,((i u.1 e.1.le q l₀).1).congr ?_⟩
  filter_upwards [no_launch_heat x _ _ q.angular q.initial] with z j
  rw [j.1,j.2,sub_zero,sub_zero]

end Charged

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
