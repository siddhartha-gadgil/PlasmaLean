/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStripVolume

/-! # A fixed reference control volume surrounding the entire magnetic axis -/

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


open Aperture Conduction GraphMetric.Dilation

/-- The reference cut contains the whole quarter-radius tube, with
its closure inside the half-radius observation tube. -/
structure ControlVolume (ρ : ℝ) (D : Set Space) (C : ℝ) : Prop where
  regular : Cuts.Regular D
  inner : thickening (ρ/4) mirrorAxis ⊆ D
  outer : closure D ⊆ thickening (ρ/2) mirrorAxis
  positive : 0 < C
  layer : LayerBound D C

variable {ρ C Λ : ℝ} {D : Set Space}

theorem control_volume (p : 0 < ρ) :
    ∃ D : Set Space, ∃ C : ℝ, ControlVolume ρ D C := by
  let a : ℝ≥0 := ⟨ρ/4,by positivity⟩
  have q : (a:ℝ) < ρ/2 := by change ρ/4 < ρ/2; linarith
  obtain ⟨D,reg,i,o⟩ := Cuts.buffered mirrorAxis_compact.cthickening isOpen_thickening
    (cthickening_subset_thickening q mirrorAxis)
  obtain ⟨C,u,k⟩ := reg.layer
  exact ⟨D,C,reg,(thickening_subset_cthickening _ _).trans i,o,u,k⟩

theorem ControlVolume.reference (w : ControlVolume ρ D C) (p : 0 < ρ) :
    D.Nonempty :=
  mirrorAxis_nonempty.mono ((self_subset_thickening (show 0 < ρ/4 by positivity)
    mirrorAxis).trans w.inner)

theorem ControlVolume.located (w : ControlVolume ρ D C) (p : 0 < ρ)
    (big : 1 ≤ SI.light*Λ) :
    let E := Dilation.back (SI.light*Λ) ⁻¹' D
    axisTube (ρ/4) Λ ⊆ E ∧ E ⊆ axisTube (ρ/2) Λ ∧
      Cuts.Regular E ∧ 0 < volume.real E := by
  have a := zero_lt_one.trans_le big
  have i := volume_positive w.regular (w.reference p)
  refine ⟨preimage_mono w.inner,preimage_mono (subset_closure.trans w.outer),
    w.regular.scale big,?_⟩
  rw [volume_scale a w.regular.op.measurableSet]
  exact mul_pos (pow_pos a 3) i

end Grey

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
