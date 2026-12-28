/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossLimit

/-! # One-sided detector readings on short translation strips -/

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


namespace Grey


namespace Aperture

variable {D : Set Space} {C H r : ℝ} {v w : Space} {f : Space → ℝ}

/-- The forward and backward differences are kept separate. -/
def outgoing (D : Set Space) (f : Space → ℝ) (w : Space) :=
  ∫ z in shift D w \ D, f z

def incoming (D : Set Space) (f : Space → ℝ) (w : Space) :=
  ∫ z in D \ shift D w, f z

theorem both_bounded (pc : 0 < C) (k : LayerBound D C) (hr : r ∈ Ioc (0:ℝ) 1)
    (small : ‖w‖ < r) (b : ∀ z, f z ∈ Icc 0 H) :
    outgoing D f w ∈ Icc 0 (H*(C*r)) ∧ incoming D f w ∈ Icc 0 (H*(C*r)) := by
  obtain ⟨a,d⟩ := near_strips (D:=D) small
  obtain ⟨j,l⟩ := strip_size pc k hr small
  have upper {U : Set Space} (sub : U ⊆ thickening r (frontier D))
      (size : volume.real U ≤ C*r) :
      (∫ z in U, f z) ∈ Icc 0 (H*(C*r)) := by
    have finite := (measure_mono sub).trans_lt ((k r hr).trans_lt ENNReal.ofReal_lt_top)
    refine ⟨integral_nonneg fun z => (b z).1, (le_abs_self _).trans ?_⟩
    rw [← Real.norm_eq_abs]
    exact (norm_setIntegral_le_of_norm_le_const finite (fun z _ => by
      rw [Real.norm_of_nonneg (b z).1]; exact (b z).2)).trans
      (mul_le_mul_of_nonneg_left size ((b 0).1.trans (b 0).2))
  exact ⟨upper a j,upper d l⟩

theorem both_zero (D : Set Space) (f : Space → ℝ) :
    outgoing D f 0 = 0 ∧ incoming D f 0 = 0 := by simp [outgoing,incoming,shift]

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
