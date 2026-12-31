/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastNeutronLeakRates

/-! # Late reactions and reactions outside the receiver -/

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

open Charged
variable {r : Physical d L hi α K} {D : ℝ} {U : Set Space}

theorem exterior (o : Charged.Readings r y η)
    (a : MeasurableSet A) (p : scaledOuter v.v Λ ⊆ A) (u : expand Λ W ⊆ A)
    (e : t ∈ Icc (0:ℝ) 10) :
    Stability.burn v.a.p b.P r.cells univ t ≤ Stability.burn v.a.p b.P r.cells A t + η*t := by
  have j : scaledInner v.v Λ ⊆ scaledOuter v.v Λ := preimage_mono v.v.dom.nested
  have g : referenceYield x y Λ Aᶜ t = 0 := by
    have i : Aᶜ ∩ scaledInner v.v Λ = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ m => m.1 (p (j m.2))
    have k : Aᶜ ∩ (scaledOuter v.v Λ \ scaledInner v.v Λ) = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ m => m.1 (p m.2.1)
    simp [referenceYield,i,k]
  have l := (abs_le.mp (o.burn (compl_subset_compl.mpr u) e)).2
  rw [g,sub_zero] at l
  have h : Stability.burn v.a.p b.P r.cells univ t = Stability.burn v.a.p b.P r.cells A t +
      Stability.burn v.a.p b.P r.cells Aᶜ t := by
    have c := Charged.split_meter r
      (Operation.events_meter (P:=b.P) (L:=L) v.a.p b.box) e a univ
    rw [inter_univ,inter_univ] at c
    exact c
  exact h.trans_le (add_le_add_right l _)

theorem recent (o : Charged.Readings r y η) (mw : MeasurableSet W)
    (v₀ : volume (expand Λ W) ≠ ⊤) (p : t ∈ Icc (0:ℝ) 10) (k : s ∈ Icc (0:ℝ) t) :
    Stability.burn v.a.p b.P r.cells univ t - Stability.burn v.a.p b.P r.cells univ s ≤
      (t-s) * (ceiling v W Λ + η) := by
  have j := Operation.events_meter (P:=b.P) (L:=L) v.a.p b.box
  have i := Charged.meter_interval r j p univ
  have h := Charged.meter_interval r j (Icc_subset_Icc_right p.2 k) univ
  have g := h.symm.trans i
  unfold Stability.burn Stability.count
  rw [← intervalIntegral.integral_add_adjacent_intervals h g,add_sub_cancel_left]
  have l := intervalIntegral.integral_mono_on k.2 g
    (intervalIntegrable_const (c:=ceiling v W Λ + η)) (fun x u =>
      readings_upper o mw v₀ ⟨k.1.trans u.1,u.2.trans p.2⟩)
  rwa [intervalIntegral.integral_const,smul_eq_mul] at l

end Passage

end Ballistic

end Fast

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
