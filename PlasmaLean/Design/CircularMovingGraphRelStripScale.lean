/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStripArea

/-! # The boundary constant scales quadratically even on irregular cuts -/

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

open GraphMetric.Dilation

theorem LayerBound.scale (a : Cuts.Regular D) (pc : 0 < C)
    (bound : LayerBound D C) (h : 1 ≤ l) :
    LayerBound (Dilation.back l ⁻¹' D) (l^2*C) := by
  have p := zero_lt_one.trans_le h
  intro t ht
  have v : t/l ∈ Ioc (0:ℝ) 1 := ⟨div_pos ht.1 p,(div_le_one p).mpr (ht.2.trans h)⟩
  have i := ENNReal.toReal_mono ENNReal.ofReal_ne_top (bound _ v)
  rw [ENNReal.toReal_ofReal (mul_pos pc v.1).le] at i
  have k := thickening_scale p (frontier D) (t/l)
  rw [mul_div_cancel₀ _ p.ne'] at k
  have fin := ((a.scale h).bd.closure.subset frontier_subset_closure).thickening (δ:=t)
  rw [← ENNReal.ofReal_toReal fin.measure_lt_top.ne]
  apply ENNReal.ofReal_le_ofReal
  change volume.real _ ≤ _
  rw [frontier_scale p,k,volume_scale p isOpen_thickening.measurableSet]
  exact (mul_le_mul_of_nonneg_left i (pow_pos p 3).le).trans_eq (by field_simp)

theorem volume_positive (a : Cuts.Regular D) (ne : D.Nonempty) : 0 < volume.real D :=
  ENNReal.toReal_pos (a.op.measure_pos volume ne).ne' a.bd.measure_lt_top.ne

end Aperture

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
