/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialConductionMagneticDevices

/-! # An explicit open tube with a uniform magnetic field floor -/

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

variable {τ b c ε h η U Λ r A : ℝ} {d : Device τ b}
    {x : Zone d.a c 1} {y : Zone d.a c 0.9}
    {P : Parameters} {P₀ R N Q L C tol : ℝ} {s : Sensors} {rate : Fin 6 → ℝ → ℝ}

/-- In physical space the reference axis tube is dilated by cΛ.
Its reference width r is fixed before Λ, the sensors and the run. -/
def axisTube (r Λ : ℝ) : Set Space :=
  Dilation.back (SI.light*Λ) ⁻¹' thickening r mirrorAxis

/-- The tube has positive SI volume and is contained in the undisturbed
part of the core. The field estimate is stated before the SI conversion. -/
structure MagneticTube (d : Device τ b) (r Λ : ℝ) : Prop where
  radius : 0 < r
  scale : 0 < Λ
  op : IsOpen (axisTube r Λ)
  positive : 0 < volume (axisTube r Λ)
  quiet : axisTube r Λ ⊆ quietCore d.v (SI.light*Λ)
  lower : ∀ z ∈ axisTube r Λ,
    d.l/2 < ‖d.v.field d.H (Dilation.back (SI.light*Λ) z)‖

/-- The tube is nonempty for any positive width and dilation. -/
theorem axis_mem (pr : 0 < r) (pl : 0 < Λ) :
    (SI.light*Λ) • circle 0 ∈ axisTube r Λ := by
  change (SI.light*Λ)⁻¹ • (SI.light*Λ) • circle 0 ∈ thickening r mirrorAxis
  rw [inv_smul_smul₀ (mul_pos light_pos pl).ne']
  exact self_subset_thickening pr mirrorAxis
    ⟨0,⟨neg_nonpos.mpr Real.pi_pos.le,Real.pi_pos.le⟩,rfl⟩

/-- A nonpositive prescribed width is excluded. -/
theorem axis_empty (h : r ≤ 0) (Λ : ℝ) : axisTube r Λ = ∅ := by
  ext x
  simp [axisTube,thickening_of_nonpos h]

/-- The same reference tube stays in the protected core for every
sufficiently large physical size. -/
theorem strength_tube (d : Device τ b)
    (a : CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H)) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ Λ : ℝ in atTop, MagneticTube d r Λ := by
  obtain ⟨r,p,s,k⟩ := a.tube
  have u := s.trans inter_subset_left
  have scales : Tendsto (fun Λ : ℝ => SI.light*Λ) atTop atTop :=
    tendsto_id.const_mul_atTop light_pos
  have g := scales.eventually (deep d.v mirrorAxis_compact.cthickening u (SI.light*23))
  refine ⟨r,p,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),g] with Λ pl e
  have o : IsOpen (axisTube r Λ) :=
    isOpen_thickening.preimage (show Continuous (Dilation.back (SI.light*Λ)) by
      unfold Dilation.back; fun_prop)
  have t : axisTube r Λ ⊆ Dilation.back (SI.light*Λ) ⁻¹' cthickening r mirrorAxis :=
    preimage_mono (thickening_subset_cthickening _ _)
  refine ⟨p,pl,o,o.measure_pos volume ⟨_,axis_mem p pl⟩,
    fun _ h => ⟨u (t h),e (t h)⟩,?_⟩
  intro z hz
  have h := (k _ (t hz)).1
  have a := d.wall.pressure.1
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr a).le,
    lt_inv_mul_iff₀ a] at h
  simpa only [mul_one_div] using h

end Conduction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
