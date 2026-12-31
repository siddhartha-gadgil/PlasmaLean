/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftOccupation

/-! # Martingale variance over the whole lived interval -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

def clockEnd : I := ⟨10,by norm_num [I]⟩

def jump (u : Jet Kinetic.State) (z : Book) :=
  realCorrected u clockEnd z - realCorrected u clockZero z

theorem jump_int (q : Kinetic.Covariant D y i Q) {u : Jet Kinetic.State}
    (h : u ∈ tests y i) : Integrable (fun z => jump u z ^ 2) Q :=
  ((q.second u h clockEnd).sub (q.second u h clockZero)).integrable_sq

theorem jump_variance (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    {u : Jet Kinetic.State} (h : u ∈ tests y i) :
    (∫ z, jump u z ^ 2 ∂Q) = ∫ z, rateCov y i u u z ∂occupied D y i 0 10 := by
  have e := q.covariance u h u h clockZero clockEnd (show (0:ℝ) ≤ 10 by norm_num)
    univ MeasurableSet.univ
  have a := q.rate u h u h
  rw [setIntegral_univ, setIntegral_univ] at e
  simp only [jump, sq]
  rw [e, ← q.toProcess.mean o a.1 a.2]
  apply integral_congr_ae
  filter_upwards [q.toProcess.support] with z hz
  exact congrArg (fun s => ∫ t in s, rateCov y i u u (travel z t))
    (inter_eq_self_of_subset_right hz)

def jumpTrace (y : SI.System W) (i : Fin 4) (α r P : ℝ) (z : Book) :=
  ∑ j, jump (tracer y i α r P j) z ^ 2

theorem jumpTrace_int (q : Kinetic.Covariant D y i Q) (α : ℝ) (hr : 0 < r) (P : ℝ) :
    Integrable (jumpTrace y i α r P) Q :=
  integrable_finsetSum _ fun _ _ => jump_int q (tracer_mem _ _ _ hr _ _)

theorem covTrace_int (q : Kinetic.Covariant D y i Q) (α : ℝ) (hr : 0 < r) (P : ℝ) :
    Integrable (covTrace y i α r P) (occupied D y i 0 10) :=
  integrable_finsetSum _ fun j _ => (q.rate _ (tracer_mem _ _ _ hr _ j) _
    (tracer_mem _ _ _ hr _ j)).2

theorem variance_trace (o : Cuts.Regular D) (q : Kinetic.Covariant D y i Q)
    (α : ℝ) (hr : 0 < r) (P : ℝ) :
    (∫ z, jumpTrace y i α r P z ∂Q) =
      ∫ z, covTrace y i α r P z ∂occupied D y i 0 10 := by
  have h := tracer_mem y i α hr P
  unfold jumpTrace covTrace
  rw [integral_finsetSum _ (fun j _ => jump_int q (h j)),
      integral_finsetSum _ (fun j _ => (q.rate _ (h j) _ (h j)).2)]
  exact Finset.sum_congr rfl fun j _ => jump_variance o q (h j)

end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
