/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStripLayer

/-! # Transport of a uniform part cancels exactly -/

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


open Bath

namespace Aperture

variable {D : Set Space} {C l : ℝ} {w : Space}

theorem small_change (reg : Cuts.Regular D) (pc : 0 < C) (k : LayerBound D C)
    (hl : l ∈ Ioc (0:ℝ) 1) (p : ‖w‖ < l) {f : Space → ℝ} (c : Continuous f)
    {A R : ℝ} (pr : 0 ≤ R) (b : ∀ z, |f z-A| ≤ R) :
    |(∫ z in D, f (z+w)) - (∫ z in D, f z)| ≤ 2*R*(C*l) := by
  let g (z : Space) := f z - A
  have cg : Continuous g := c.sub continuous_const
  have e := strips reg.op.measurableSet reg.bd cg w
  have i : IntegrableOn f D :=
    (c.continuousOn.integrableOn_compact reg.bd.isCompact_closure).mono_set subset_closure
  have j : IntegrableOn (fun z => f (z+w)) D :=
    ((c.comp (show Continuous (fun z : Space => z+w) by fun_prop)).continuousOn.integrableOn_compact
      reg.bd.isCompact_closure).mono_set subset_closure
  have a : IntegrableOn (fun _ => A) D := integrableOn_const reg.bd.measure_lt_top.ne
  unfold g at e
  rw [integral_sub j a,integral_sub i a,sub_sub_sub_cancel_right] at e
  rw [← e]
  have up {S : Set Space} (s : S ⊆ thickening l (frontier D)) (v : volume.real S ≤ C*l) :
      |∫ z in S, f z-A| ≤ R*(C*l) := by
    have finite := (measure_mono s).trans_lt ((k l hl).trans_lt ENNReal.ofReal_lt_top)
    rw [← Real.norm_eq_abs]
    exact (norm_setIntegral_le_of_norm_le_const finite (fun z _ => by
      rw [Real.norm_eq_abs]; exact b z)).trans (mul_le_mul_of_nonneg_left v pr)
  obtain ⟨v,q⟩ := strip_size pc k hl p
  exact (abs_sub _ _).trans ((add_le_add (up (near_strips p).1 v)
    (up (near_strips p).2 q)).trans_eq (by ring))

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
