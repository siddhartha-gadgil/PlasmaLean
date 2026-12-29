/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossTreeCouplingItoLimit

/-! # The deterministic mesh stopped at any observation time -/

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

namespace Kinetic

open ProbabilityTheory
open scoped ProbabilityTheory

variable {W D : Set Space} {y : SI.System W} {i : Fin 4} {r s t : ℝ}
variable {φ ψ θ ξ : Space → ℝ} {α β : ℝ → ℝ} {R : Measure (Tree.Path D)}
variable {τ : ℕ → ℝ} {H : Measure (ℕ → State)} {K L : ℕ → Kernel State State}
    {n m : ℕ} {u : Transition.Jet State}
variable {F : Finset Stamp} {a b c : Stamp} {P : Measure Book} {Q : Measure Marked}
variable {g : State → ℝ} {z : Book} {v w : I}
variable {u' : Transition.Jet State} {V : Set Book}
variable {f h X Y : Book → ℝ} {A B : Fin 3 → Marked → ℝ}
    {G : Fin 3 → State → ℝ} {a' : I}

def clipTick (v : I) (n k : ℕ) : I := min v ⟨instant (tick n k),(tick n k).property⟩

@[simp] theorem clip_start (v : I) (n : ℕ) : clipTick v n 0 = clockZero := by
  apply Subtype.ext
  change min v.val (instant (tick n 0)) = 0
  rw [tick_start,min_eq_right v.property.1]

@[simp] theorem clip_end (v : I) (n : ℕ) : clipTick v n (10*(n+1)) = v := by
  apply Subtype.ext
  change min v.val (instant (tick n (10*(n+1)))) = v.val
  rw [tick_end,min_eq_left v.property.2]

theorem clip_step (v : I) {k : ℕ} (h : k < 10*(n+1)) :
    clipTick v n k ≤ clipTick v n (k+1) :=
  min_le_min le_rfl (instant_le.mpr (tick_step h).1)

theorem clip_mark (v : I) {k : ℕ} (h : k < 10*(n+1)) {z : Marked}
    (a : z ∈ during (clipTick v n k).val (clipTick v n (k+1)).val) :
    leftMark n z = travel z.1 (clipTick v n k).val := by
  change z.2.1 ∈ Ioc (min v.val (instant (tick n k)))
    (min v.val (instant (tick n (k+1)))) at a
  have b := le_min_iff.mp a.2
  have d := (min_lt_iff.mp a.1).resolve_left b.1.not_gt
  rw [leftMark,preceding_eq h ⟨d,b.2⟩]
  change travel z.1 _ = travel z.1 (min v.val (instant (tick n k)))
  rw [min_eq_right (d.le.trans b.1)]

end Kinetic

end Gross.Tree

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
