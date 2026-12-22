/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingCompare

/-! # Compact coefficient ranges from two discriminant margins -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl.Newton
open Set Filter Topology Fields MeasureTheory Real Metric JetData
open scoped Interval

namespace MetricSheet

namespace Packet

def region (B μ : ℝ) : Set Packet :=
  closedBall 0 B ∩ ({p | μ ≤ (before p).re} ∩ {p | μ ≤ (after p).re})

theorem compact (B μ : ℝ) : IsCompact (region B μ) := by
  apply (isCompact_closedBall (0:Packet) B).inter_right
  apply IsClosed.inter
  · apply isClosed_le continuous_const
    unfold before det mom
    fun_prop
  apply isClosed_le continuous_const
  unfold after level det mom
  fun_prop

theorem region_valid {B μ : ℝ} (pos : 0 < μ) (p : Packet) (h : p ∈ region B μ) :
    valid p := by
  have left : before p ∈ Complex.slitPlane := Or.inl (pos.trans_le h.2.1)
  have right : after p ∈ Complex.slitPlane := Or.inl (pos.trans_le h.2.2)
  refine ⟨left,right,?_⟩
  intro zero
  have same : after p = before p := by
    have sq : finish p ^ 2 = start p ^ 2 := by rw [eq_neg_of_add_eq_zero_left zero,neg_sq]
    simpa only [finish,start,ComplexMetric.square] using sq
  unfold finish start at zero
  rw [same] at zero
  have nz := Complex.slitPlane_ne_zero left
  apply nz
  have z := (show Complex.sqrt (before p) = 0 by linear_combination zero/2)
  rw [← ComplexMetric.square (before p),z]
  norm_num

end Packet

end MetricSheet
end PlasmaLean.Circular.CoilControl.Newton
