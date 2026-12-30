/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedMaximalWindow

/-! # The occupation cost of entering the detection window -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
namespace Maximal
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t : ℝ}

open Gross.Tree Gross.Transition
variable {u : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}

variable {g : Gross.Tree.Kinetic.State → ℝ}

def collarCost (y : SI.System W) (i : Fin 4)
    (u : Gross.Transition.Jet Gross.Tree.Kinetic.State) (a : ℝ) :=
  (u.1 ⁻¹' Ioo a (4*a)).indicator fun s =>
    5/(8*a) * max (-u.2.1 s) 0 +
    2/(3*a^2) * |Gross.Transition.Jet.bracket (frequency y i) u u s|

theorem cost_integrable (d : Cuts.Regular D) (h : u ∈ tests y i) (a : ℝ) :
    Integrable (collarCost y i u a) (occupied D y i 0 10) := by
  obtain ⟨c,_,k⟩ := regularity d h
  exact ((k.neg.pos_part.const_mul (5/(8*a))).add
    ((bracket_integrable d h).abs.const_mul (2/(3*a^2)))).indicator
    (measurableSet_Ioo.preimage c.measurable)

theorem chain_bound (y : SI.System W) (i : Fin 4)
    (u : Gross.Transition.Jet Gross.Tree.Kinetic.State) (p : 0 < a)
    (s : Gross.Tree.Kinetic.State) :
    max (chain y i u (Window.cut a) s) 0 ≤ collarCost y i u a s := by
  by_cases m : u.1 s ∈ Ioo a (4*a)
  · rw [collarCost,indicator_of_mem (mem_preimage.mpr m),chain]
    apply max_le _ (by positivity)
    apply add_le_add
    · rw [← neg_mul_neg]
      have h := Window.cut_steep p (u.1 s)
      rw [abs_of_nonpos (Window.cut_falling p _)] at h
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (neg_nonneg.mpr
        (Window.cut_falling p _))).trans (mul_le_mul_of_nonneg_right h (le_max_right _ _))
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (Window.cut_curved p _) (abs_nonneg _))
  obtain ⟨d,e⟩ := Window.cut_flat p m
  rw [collarCost,indicator_of_notMem (fun i => m (mem_preimage.mp i)),chain,d,e]
  simp

end Maximal

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
