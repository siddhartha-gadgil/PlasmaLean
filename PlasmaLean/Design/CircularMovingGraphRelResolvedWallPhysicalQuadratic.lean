/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalRealized
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalSquare
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallSquareContact

/-! # An inverse-square arrival estimate for the measured pulse -/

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
    {W : Set Space} {hi : Rel.Collision.A + 7000 ≤ F}
    {b : Family J x (Spatial.chargeUnit ε) M 10}
variable {D U : Set Space} {i : Fin 4} {E P : Measure Book}
variable {α : Fin 6 → ℝ} {d : BalancedPulse b W S w Λ L F hi (fun i t => α i / t ^ 3)}

variable {r : Measurement d} {s : SI.System univ} {δ γ θ R : ℝ}
variable {Q : Fin 4 → Measure Book}

/-- Launch data alone price the squared-force estimate. -/
def squareFee (b : Family J x (Spatial.chargeUnit ε) M 10) (S : ℝ → Ray.MatrixField)
    (w Λ L δ : ℝ) (i : Fin 4) :=
  WallDiffusion.squarePrice i L δ (Process.slack (WallBirth.bound b.P))
    (entries b S w Λ i) (forceSq b S w Λ L i)

theorem Global.paid (g : Global r s) (reg : Cuts.Regular D)
    (e : Process D s 2 E) (n : ∀ j, 0 ≤ α j) (i : Fin 4) :
    WallDiffusion.SquareBudget D s i (entries b S w Λ i) (forceSq b S w Λ L i) :=
  ⟨g.incoming_le reg e i, (g.square reg n i).1, (g.square reg n i).2⟩

theorem Global.quadratic (g : Global r s) (reg : Cuts.Regular D)
    (q : Process D s i P) (e : Process D s 2 E) (n : ∀ j, 0 ≤ α j)
    (p : 0 < α i.castSucc.castSucc) (h : 0 < α 2)
    (pos : 0 < δ) (sep : ∀ a ∈ U, ∀ z ∈ launchSet v w Λ, δ ≤ dist a z) :
    WallDiffusion.arrivals P U ≤ 2 * (squareFee b S w Λ L δ i / α i.castSucc.castSucc ^ 2) +
      80 * WallBirth.bound b.P * (squareFee b S w Λ L δ 2 / α 2 ^ 2) := by
  refine WallDiffusion.quadratic reg q e (launch_compact v w d.length) pos sep
    g.gate.1 g.gate.2 (WallBirth.bound_pos _).le ?_ ?_ (aperture d) (g.support reg i)
    (g.support reg 2) p (g.frequency i) h (g.frequency 2) (g.paid reg e n i) (g.paid reg e n 2)
  · rw [g.sample_eq]
    exact launch_support r D i
  rw [g.sample_eq]
  exact launch_support r D 2

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
