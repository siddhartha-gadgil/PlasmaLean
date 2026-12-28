/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagnetic

/-! # The SI volume occupied by the protected magnetic tube -/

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

namespace Conduction
open Rel.Transfer Rel.Kernel.Local.Reaction Planar.Kinetic

open Metric Axis

variable {τ b Λ r : ℝ} {d : Device τ b}

/-- The strictly positive reference volume is independent of the
physical size. The tube may depend on the device chosen. -/
theorem axis_ref_pos (pr : 0 < r) : 0 < volume.real (thickening r mirrorAxis) := by
  have q : circle 0 ∈ thickening r mirrorAxis :=
    self_subset_thickening pr mirrorAxis
      ⟨0,⟨neg_nonpos.mpr Real.pi_pos.le,Real.pi_pos.le⟩,rfl⟩
  have k : volume (thickening r mirrorAxis) < ⊤ :=
    (measure_mono (thickening_subset_cthickening _ _)).trans_lt
      mirrorAxis_compact.cthickening.measure_lt_top
  exact ENNReal.toReal_pos
    (isOpen_thickening.measure_pos volume ⟨_,q⟩).ne' k.ne

/-- Cubic scaling in the physical size. -/
theorem axis_volume (r : ℝ) (pl : 0 < Λ) :
    volume.real (axisTube r Λ) = (SI.light*Λ)^3 * volume.real (thickening r mirrorAxis) := by
  have p := mul_pos light_pos pl
  have eq := Measure.addHaar_preimage_smul volume (inv_ne_zero p.ne') (thickening r mirrorAxis)
  rw [show Module.finrank ℝ Space = 3 from finrank_euclideanSpace_fin,inv_pow,inv_inv,
    abs_of_pos (pow_pos p 3)] at eq
  unfold axisTube Dilation.back
  rw [measureReal_def,eq,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_pos p 3).le,measureReal_def]

/-- The available high-field volume grows without bound as the
physical size increases, even at fixed reference width. -/
theorem axis_volume_atTop (pr : 0 < r) :
    Tendsto (fun Λ : ℝ => volume.real (axisTube r Λ)) atTop atTop := by
  have s : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  refine (((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp s).atTop_mul_const
    (axis_ref_pos pr)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with Λ p
  exact (axis_volume r p).symm

theorem MagneticTube.volume_pos (tube : MagneticTube d r Λ) :
    0 < volume.real (axisTube r Λ) := by
  rw [axis_volume r tube.scale]
  exact mul_pos (pow_pos (mul_pos light_pos tube.scale) _) (axis_ref_pos tube.radius)

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
