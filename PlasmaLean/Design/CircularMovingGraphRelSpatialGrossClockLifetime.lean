/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossClockBracket

/-! # Causal Lipschitz paths with waiting and absorption -/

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

namespace Gross.Clock
open scoped Interval
open Gross.Cone

variable {K : Set (ℝ × Space)} {x y z : ℝ × Space}


/-- Projection onto a lifetime. -/
def middle (a b t : ℝ) := min b (max a t)

theorem middle_mono (a b : ℝ) : Monotone (middle a b) :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

theorem middle_step (a b : ℝ) {s t : ℝ} (h : s ≤ t) :
    middle a b t - middle a b s ≤ t - s := by
  have e : max a t - max a s ≤ t - s := by
    rw [sub_le_iff_le_add]
    apply max_le <;> linarith only [h,le_max_left a s,le_max_right a s]
  unfold middle
  rcases le_total b (max a s) with l|l
  · rw [min_eq_left l]
    linarith only [h,min_le_left b (max a t)]
  rw [min_eq_right l]
  exact (sub_le_sub (min_le_right _ _) le_rfl).trans e

def fit (u : ℝ) : Time :=
  ⟨middle 0 10 u,le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

theorem fit_val (u : Time) : fit u.val = u :=
  Subtype.ext (by simp only [fit,middle,max_eq_right u.property.1,min_eq_right u.property.2])

def positionAt (γ : Time → ℝ × Space) (t : ℝ) := (γ (fit t)).2

structure Timed (D : Set Space) (γ : Time → ℝ × Space) : Prop where
  chain : γ ∈ paths (box D)
  exact : ∀ t, Exact γ t

variable {D : Set Space} {γ : Time → ℝ × Space}

theorem Timed.clock (h : Timed D γ) (t : Time) :
    (γ t).1 = middle (γ launch).1 (γ finish).1 t.val := by
  have a := Before.time (h.chain.2 launch t t.property.1)
  have b := Before.time (h.chain.2 t finish t.property.2)
  refine le_antisymm (le_min b (h.exact t).1) ?_
  unfold middle
  rcases le_total (γ launch).1 t.val with l|l
  · rw [max_eq_right l]
    exact (h.exact t).2
  rw [max_eq_left l]
  exact (min_le_right _ _).trans a

theorem Timed.speed (h : Timed D γ) (s t : ℝ) (l : s ≤ t) :
    dist (positionAt γ s) (positionAt γ t) ≤ SI.light * (t-s) := by
  have m : fit s ≤ fit t := middle_mono _ _ l
  refine le_trans (h.chain.2 _ _ m) (mul_le_mul_of_nonneg_left ?_ light_pos.le)
  rw [h.clock (fit t),h.clock (fit s)]
  exact (middle_step _ _ (show (fit s).val ≤ (fit t).val from m)).trans (middle_step _ _ l)

theorem Timed.active (h : Timed D γ) (t : Time) :
    (γ t).1 = t.val ↔ (γ launch).1 ≤ t.val ∧ t.val ≤ (γ finish).1 := by
  constructor
  · intro e
    rw [← e]
    exact ⟨Before.time (h.chain.2 launch t t.property.1),Before.time (h.chain.2 t finish t.property.2)⟩
  rintro ⟨l,r⟩
  rw [h.clock,middle,max_eq_right l,min_eq_right r]

end Gross.Clock

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
