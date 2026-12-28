/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelCrossSigned

/-! # Each direction of photon traffic costs at most an area term -/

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


open Bath Aperture

namespace Regime

variable {m : Medium} {S : ℝ → ℝ} {R L C t b : ℝ} {D : Set Space} (r : Regime m S R L)
include r

open GraphMetric.Dilation

theorem gross_per_volume (reg : Cuts.Regular D) (ne : D.Nonempty)
    (pc : 0 < C) (k : LayerBound D C) {Λ : ℝ} (big : 1 ≤ SI.light*Λ)
    (hb : b ∈ Icc 0 (S 0)) (ht : t ∈ Icc (0:ℝ) 10) (out : Bool) :
    let A := Dilation.back (SI.light*Λ) ⁻¹' D
    m.grossFlux A b t out / volume.real A ∈ Icc 0 (2*C*(L+R)*t / (volume.real D*Λ)) := by
  intro A
  have p := zero_lt_one.trans_le big
  have pl := light_pos
  have q := pos_of_mul_pos_right p pl.le
  have d := volume_positive reg ne
  have a := r.gross_bound (reg.scale big) (mul_pos (pow_pos p 2) pc)
    (k.scale reg pc big) hb ht out
  have v : volume.real A = (SI.light*Λ)^3*volume.real D := volume_scale p reg.op.measurableSet
  rw [v]
  have h := mul_pos (pow_pos p 3) d
  refine ⟨div_nonneg a.1 h.le,(div_le_div_of_nonneg_right a.2 h.le).trans_eq ?_⟩
  field_simp

end Regime

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
