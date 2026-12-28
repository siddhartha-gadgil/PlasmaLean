/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStripScale

/-! # Inverse-size net transport on every fixed nonempty regular reference cut -/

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

variable {m : Medium} {S : ℝ → ℝ} {R L C h t : ℝ} {D : Set Space} (r : Regime m S R L)
include r

open GraphMetric.Dilation

/-- The speed of light in the area estimate cancels the corresponding
factor in the physical length scale. The relative bound is independent
of emission, opacity and the absolute intensity. -/
theorem per_volume (reg : Cuts.Regular D) (ne : D.Nonempty)
    (pc : 0 < C) (k : LayerBound D C)
    {Λ : ℝ} (big : 1 ≤ SI.light*Λ) (ht : t ∈ Icc (0:ℝ) 10) :
    let A := Dilation.back (SI.light*Λ) ⁻¹' D
    |m.outward A (S 0) 0 t| / volume.real A ≤ 4*C*R*t / (volume.real D*Λ) := by
  intro A
  have p := zero_lt_one.trans_le big
  have pl := light_pos
  have q := pos_of_mul_pos_right p pl.le
  have d := volume_positive reg ne
  have a := r.outward_bound (reg.scale big) (mul_pos (pow_pos p 2) pc)
    (k.scale reg pc big) ht
  have v : volume.real A = (SI.light*Λ)^3*volume.real D := volume_scale p reg.op.measurableSet
  rw [v]
  exact (div_le_div_of_nonneg_right a (mul_pos (pow_pos p 3) d).le).trans_eq
    (by field_simp)

end Regime

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
