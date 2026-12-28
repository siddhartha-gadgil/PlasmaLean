/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeRemainder

/-! # A deterministic loss estimate for concatenation -/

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
open Rel.Kernel hiding left right
open Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal

namespace Gross.Tree
open scoped Interval
open Gross.Clock Gross.Cone Gross.Current Gross.Action Gross.Marks Gross.Windows Gross.Join Gross.Splice
open Cuts.PhaseMoment

variable {W D : Set Space} {i : Fin 4} {w : Space → ℝ}
    {t : ℝ} {x v : Space} {δ : ℝ} {y : SI.System W}
variable {S : Finset Space} {h : Space → ℝ} {g : Space → Space → ℝ}
variable {μ ν : Measure Code} {P : Measure Stack} {u : Code} {H : Stack}
variable {n : ℕ}
variable {F : Probe} {s r : ℝ}

theorem Orderly.run_eq (q : Orderly D H) (k : n < Join.length H)
    (F : Probe) (l : 0 ≤ s) (a : beginAt (entry H n) < t) (b : t+s ≤ endAt (entry H n)) :
    Tree.run F s (flatten H) t = Tree.run F s (entry H n) t := by
  have j : t ≤ t+s := le_add_of_nonneg_right l
  change F.test ((t,trace H t),s⁻¹ • (trace H (t+s) - trace H t)) = _
  rw [q.agrees k ⟨a.le,j.trans b⟩,q.agrees k ⟨a.le.trans j,b⟩]
  rfl

theorem Orderly.bound (q : Orderly D H) (k : n < Join.length H)
    (F : Probe) (l : 0 ≤ s) :
    ‖(∫ t in instant H n..instant H (n+1), run F s (flatten H) t) - cost F s (entry H n)‖ ≤
      2 * F.bound * s := by
  have z := remainder (s:=s) (B:=F.bound) (ε:=0) (q.motion n k).order l
    (run_at F s (flatten H)) (run_at F s (entry H n))
    (fun _ => F.bounded _) (fun _ => F.bounded _) le_rfl
    (fun _ a b => by rw [q.run_eq k F l a b,sub_self,norm_zero])
  rw [zero_mul,zero_add,q.begin k] at z
  rw [cost,q.begin k]
  exact z

theorem Orderly.defect (q : Orderly D H) (F : Probe) (l : 0 ≤ s) :
    ‖cost F s (flatten H) - tally (cost F s) H‖ ≤ 2 * F.bound * s * (Join.length H : ℝ) := by
  have b (n) (_ : n < Join.length H) : IntervalIntegrable (run F s (flatten H)) volume
      (instant H n) (instant H (n+1)) := (run_at _ _ _).intervalIntegrable _ _
  have e := intervalIntegral.sum_integral_adjacent_intervals b
  rw [q.complete] at e
  change _ = cost F s (flatten H) at e
  rw [← e,tally,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun n hn => q.bound (Finset.mem_range.mp hn) F l)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
