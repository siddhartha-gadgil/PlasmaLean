/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialReference
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialJoin

/-! # A radial local comparison at the fixed prepared launch -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular


open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open Mollifier
open Pulse.Exterior

variable {τ β e K₀ w Λ c L F : ℝ} {v : Device τ β} {u : Traces v}
    {J : Gaps u} {x : Zone v.a c 1} {b : Family J x e K₀ 10} {W : Set Space}
    {S : ℝ → Ray.MatrixField}

/-- At a fixed preparation, radial cells can be chosen with arbitrarily
small joint L² error in their initial condition and kinetic residual. -/
theorem approx (d : Loaded b W S w Λ) (ql : b.Q ≤ L)
    (hi : Rel.Collision.A+7000 ≤ F) {η : ℝ} (p : 0 < η) :
    let s := Sensors.radial _ b.box F hi
    Approx (combined b.P (s.theta v.a.p) (s.gain v.a.p b.P)) (charges e)
      10 (b.P.loss+shift b.P) b.P.A b.N b.Q L
      (radialSeed x e (J.state w Λ (S (w/Λ)))) η := by
  choose Y V h using reference d ql hi
  obtain ⟨A,f⟩ := radial_datum d.profile.data
  exact f.approximate (Y:=Y) (V:=V) (fun j => (h j).1)
    (fun z => (h z).2.1) (fun z i t m p j => (h z).2.2 i t m p (ql.trans_lt j))
    (charges e) b.N b.Q p

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
