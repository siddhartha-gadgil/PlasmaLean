/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronGates
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronCounter

/-! # Exact count of outward emissions and retained inflows -/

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

theorem adjoint (t : ℝ) (R U : Cloud) : ⟪R,move t U⟫ = ⟪move (-t) R,U⟫ := by
  rw [dual_shift t (EventuallyEq.rfl : ⇑R =ᵐ[volume] ⇑R),MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  apply integral_congr_ae
  filter_upwards [move_ae (-t) R] with z h
  rw [h,Function.comp_apply,neg_neg]

theorem balance (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q)
    (i : IntegrableOn Z (Ioc 0 t)) :
    count (gate a R true t) Z t - count (gate a R false t) Z t =
      count (fun _ => R) Z t - ⟪R,cloud Z t⟫ := by
  have h (o) := count_int (gate_cont a R o t) (gate_norm a e o t) i
  have j := count_int (G:=fun _ => R) continuous_const (fun _ => le_rfl) i
  have b : IntegrableOn (fun s => ⟪R,flight Z t s⟫) (Ioc (0:ℝ) t) :=
    ((flight_int i).norm.const_mul ‖R‖).mono'
      (aestronglyMeasurable_const.inner (flight_int i).aestronglyMeasurable)
      (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  rw [count,count,count,cloud,← integral_inner (flight_int i) R,
    ← integral_sub (h true) (h false),← integral_sub j b]
  apply integral_congr_ae
  filter_upwards with s
  simp only [gate,ite_true,Bool.false_eq_true,ite_false,inner_sub_left,flight,adjoint]
  abel

def tally (A : Set Space) (q : Space → ℝ) (o : Bool) (t : ℝ)
    (Z : ℝ → RelJump.Square) :=
  ∫ s in Ioc (0:ℝ) t, ∫ z : Point, neutron (Z s) z *
    (if passed A o t s z then q z.2 else 0)

theorem count_eq_tally (a : MeasurableSet A) (e : ⇑R =ᵐ[volume] screen A q)
    (o : Bool) (Z : ℝ → RelJump.Square) (t : ℝ) :
    count (gate a R o t) Z t = tally A q o t Z := by
  apply integral_congr_ae
  filter_upwards with s
  rw [MeasureTheory.L2.inner_def]
  simp only [RCLike.inner_apply,conj_trivial]
  apply integral_congr_ae
  filter_upwards [gate_ae a e o t s] with z h
  rw [h]

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
