/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableLifetime
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOrbitMagneticCost

/-! # The physical detection shell and its moving-field generator cost -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure

namespace Orbit.Magnetic
open Gross.Tree.Kinetic
variable {W D A U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B}
    {ℓ r P V : ℝ} {s : Gross.Tree.Kinetic.State} {R : Measure Book}

def forceWeight (k : Collar B) (ℓ r : ℝ) := 5*k.A/(2*r*ℓ)

theorem forceWeight_nonneg (k : Collar B) (l : 0 < ℓ) (p : 0 < r) :
    0 ≤ forceWeight k ℓ r := by
  have := k.nonnegA
  unfold forceWeight
  positivity

theorem moving_charge (m : Mask k) (u : Window k i ℓ P r)
    (l : 0 < ℓ) (p : 0 ≤ P) (d : 0 ≤ V) (v : Speed i P V) (q : 0 ≤ frequency y i s)
    (j : s ∈ zoneCap k ℓ P) :
    Maximal.collarCost y i (detector m ℓ i y) (r^2) s ≤
      Occupation.Variable.charge B ℓ y (shell k ℓ r) i (baseline k ℓ i P V r)
        (angular k ℓ i r) (variance k ℓ i r) (forceWeight k ℓ r) s := by
  apply (collar_bound m u l p d v q j).trans_eq
  unfold Occupation.Variable.charge
  split
  · unfold budget baseline angular variance forceWeight
    abel
  rfl

theorem shell_closed (k : Collar B) (ℓ r : ℝ) : IsClosed (shell k ℓ r) :=
  (strip_closed k _).preimage (show Continuous (Dilation.back ℓ)
    by unfold Dilation.back; fun_prop)

theorem shell_field (u : Window k i ℓ P r) :
    ContinuousOn (fun x : Space => B (ℓ⁻¹ • x)) (shell k ℓ r) :=
  (Occupation.Variable.strip_regular k
    (show 3*r < k.δ by linarith only [u.1,u.2.2]) ℓ).2

theorem chamber_cap (k : Collar B) (ℓ : ℝ) (q : (y.u i).R ≤ P)
    (j : s ∈ chamber D y i 0 10) : s ∈ zoneCap k ℓ P :=
  fun _ => (mem_closedBall_zero_iff.mp j.2.2).trans q

end Orbit.Magnetic

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
