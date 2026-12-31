/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronScreen

/-! # Transporting a finite-volume receiver back to each emission time -/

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

namespace Passage
variable {A : Set Space} {q : Space → ℝ} {R : Cloud}

def passed (A : Set Space) (outward : Bool) (t s : ℝ) (z : Point) : Prop :=
  if outward then z.1 ∈ A ∧ (shift (t-s) z).1 ∉ A
  else z.1 ∉ A ∧ (shift (t-s) z).1 ∈ A

def gate (a : MeasurableSet A) (R : Cloud) (outward : Bool) (t s : ℝ) : Cloud :=
  (if outward then R else move (-(t-s)) R) - trim a (move (-(t-s)) R)

theorem gate_cont (a : MeasurableSet A) (R : Cloud) (o : Bool) (t : ℝ) :
    Continuous (gate a R o t) := by
  have j : Continuous (fun s : ℝ => (-(t-s),R)) :=
    (show Continuous (fun s : ℝ => -(t-s)) by fun_prop).prodMk continuous_const
  have h := move_cont.comp j
  simp only [Function.comp_def] at h
  cases o
  · exact h.sub ((trim_cont a).comp h)
  exact continuous_const.sub ((trim_cont a).comp h)

theorem flight_ae (e : ⇑R =ᵐ[volume] screen A q) (u : ℝ) :
    ∀ᵐ z, move (-u) R z = if (shift u z).1 ∈ A then q z.2 else 0 := by
  filter_upwards [move_ae (-u) R,(shift_mp u).quasiMeasurePreserving.ae e] with z h b
  rw [h,Function.comp_apply,neg_neg,b]
  rfl

theorem gate_ae (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q)
    (o : Bool) (t s : ℝ) :
    ∀ᵐ z, gate a R o t s z = if passed A o t s z then q z.2 else 0 := by
  filter_upwards [Lp.coeFn_sub (if o then R else move (-(t-s)) R)
    (trim a (move (-(t-s)) R)),trim_ae a (move (-(t-s)) R),flight_ae e (t-s),e]
    with z i j k h
  rw [gate,i,Pi.sub_apply,j,k]
  cases o <;> by_cases x : z.1 ∈ A <;> by_cases y : (shift (t-s) z).1 ∈ A <;>
    simp [-neg_sub,k,h,screen,passed,x,y]

theorem gate_norm (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q)
    (o : Bool) (t s : ℝ) : ‖gate a R o t s‖ ≤ ‖R‖ := by
  let U := if o then R else move (-(t-s)) R
  have j : ‖U‖ = ‖R‖ := by cases o <;> simp [U]
  refine le_trans ?_ j.le
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [gate_ae a e o t s,flight_ae e (t-s),e] with z i k h
  rw [i]
  cases o <;> by_cases x : z.1 ∈ A <;> by_cases y : (shift (t-s) z).1 ∈ A <;>
    simp [U,-neg_sub,k,h,screen,passed,x,y]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
