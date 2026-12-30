/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedKernelVolume

/-! # A sixth-order volume lower bound from a single interior ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
namespace Mollifier
variable {μ : Measure Space} {Ω O : Set Space} {r s : ℝ} {x : Space}

/-- The cap in kernel units has radius `s²/16`; its centre is
at most `s²/8` inward of a closest point. -/
def Cap (O : Set Space) (r s : ℝ) (x : Space) : Prop :=
  ∃ z, closedBall z (r*s^2/16) ⊆ O ∧ dist x z ≤ r*(1-s) + r*s^2/8

theorem Cap.lower_distance (p : 0 < r) (h : s ∈ Ioc (0:ℝ) 1)
    {z y : Space} (e : dist x z ≤ r*(1-s) + r*s^2/8)
    (l : y ∈ closedBall z (r*s^2/16)) :
    factor/r^3 * (Real.exp (-1)*tail s) ≤ density r (x-y) := by
  apply (mul_le_mul_of_nonneg_left (offset_tail h)
    (div_nonneg factor_pos.le (by positivity : 0 ≤ r^3))).trans
  apply density_lower p (offset_range h).1
  rw [← dist_eq_norm,offset]
  apply (dist_triangle_right x y z).trans
  linarith only [e,mem_closedBall.mp l]

theorem mass_lower (p : 0 < r) (h : s ∈ Ioc (0:ℝ) 1) (e : Cap O r s x) :
    lower * s^6 * tail s ≤ fraction r O x := by
  obtain ⟨z,i,j⟩ := e
  have k : 0 ≤ r*s^2/16 := by positivity
  let D := factor/r^3 * (Real.exp (-1)*tail s)
  have b := setIntegral_mono_on (f:=fun _ => D)
    (integrableOn_const (measure_closedBall_lt_top (r:=r*s^2/16) (x:=z)).ne)
    (shift p x).integrableOn measurableSet_closedBall
    (fun _ a => Cap.lower_distance p h j a)
  apply le_trans _ (setIntegral_mono_set (s:=closedBall z (r*s^2/16))
    (t:=O) (shift p x).integrableOn (Eventually.of_forall (fun y => nonneg p (x-y)))
    (Eventually.of_forall (fun _ => @i _)))
  apply le_trans _ b
  rw [setIntegral_const,volume.addHaar_real_closedBall z k,dimension,smul_eq_mul]
  unfold D lower upper
  apply le_of_eq
  field_simp

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
