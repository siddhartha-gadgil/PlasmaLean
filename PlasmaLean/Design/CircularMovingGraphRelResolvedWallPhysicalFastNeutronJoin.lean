/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronBlock

/-! # Combining the charged approximation and the exact free trajectory -/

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

namespace Ballistic
open Pulse.Sample MaxwellGroup
variable {φ : Point → ℝ} {t T K : ℝ} {Z V : ℝ → RelJump.Square}

variable {A B R : Species.Phase → ℝ} {U D : Cloud} {a b₀ : ℝ}

theorem join_bound (g : Bound ((Mild.marked Charged.slots).indicator ((A - B)-R)) a)
    (n : dist U D ≤ b₀) : Bound (join A U - join (B+R) D) (a+b₀) := by
  apply (g.add ((only_bound U D).mono n)).congr
  filter_upwards with z
  by_cases j : z.2.1 = 5
  · simp [Mild.marked,Charged.slots,indicator,j,join,only]
  simp [Mild.marked,Charged.slots,indicator,j,join,only]
  abel

theorem join_actual (r : Physical d L hi α K)
    (u : ∀ᵐ z, ∀ᵐ w ∂Species.μ, A (z,w) = r.cells t z w)
    (n : ∀ᵐ z, ∀ᵐ w, U (z,w) = r.cells t z (5,w)) :
    ∀ᵐ z, ∀ᵐ w ∂Species.μ, join A U (z,w) = r.cells t z w := by
  filter_upwards [u,n] with z x f
  have j : ∀ᵐ w ∂Species.μ, U (z,w.2) = r.cells t z (5,w.2) :=
    Measure.quasiMeasurePreserving_snd.ae f
  filter_upwards [x,j] with w h k
  rcases w with ⟨i,w⟩
  by_cases e : i = 5
  · subst i
    simpa [join,Mild.marked,Charged.slots,indicator,only] using k
  simpa [join,Mild.marked,Charged.slots,indicator,only,e] using h

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
