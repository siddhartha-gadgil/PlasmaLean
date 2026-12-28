/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossJoinInstants

/-! # Joining two causal paths without changing the light-speed bound -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Splice
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join
open Cuts.PhaseMoment


variable {D : Set Space} {a b c s t : ℝ} {X Y : ℝ → Space}

def append (X Y : ℝ → Space) (b t : ℝ) := X t + (Y t - Y b)

theorem append_left (m : Trajectory D b c Y) (p : t ≤ b) :
    append X Y b t = X t := by
  rw [append,m.waiting _ p,sub_self,add_zero]

theorem append_right (m : Trajectory D a b X) (k : X b = Y b) (p : b ≤ t) :
    append X Y b t = Y t := by
  rw [append,m.removed _ p,k,add_comm,sub_add_cancel]

theorem append_speed (m : Trajectory D a b X) (n : Trajectory D b c Y)
    (k : X b = Y b) (l : s ≤ t) :
    dist (append X Y b s) (append X Y b t) ≤ SI.light * (t-s) := by
  rcases le_total t b with p|p
  · rw [append_left n (l.trans p),append_left n p]
    exact m.speed _ _ l
  rw [append_right m k p]
  rcases le_total b s with q|q
  · rw [append_right m k q]
    exact n.speed _ _ l
  rw [append_left n q]
  have r := dist_triangle (X s) (X b) (Y t)
  have w : dist (X b) (Y t) ≤ SI.light * (t-b) := k.symm ▸ n.speed _ _ p
  exact (r.trans (add_le_add (m.speed _ _ q) w)).trans_eq (by ring)

theorem append_path (m : Trajectory D a b X) (n : Trajectory D b c Y) (k : X b = Y b) :
    Trajectory D a c (append X Y b) := by
  refine ⟨m.first,n.last,m.order.trans n.order,?_,fun _ _ => append_speed m n k,?_,?_⟩
  · intro t
    rcases le_total t b with p|p
    · rw [append_left n p]
      exact m.stays t
    rw [append_right m k p]
    exact n.stays t
  · intro t p
    rw [append_left n (p.trans m.order),append_left n m.order,m.waiting _ p]
  intro t p
  rw [append_right m k (n.order.trans p),append_right m k n.order,n.removed _ p]

end Gross.Splice

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
