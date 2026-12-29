/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinKAMWitness

/-! # A sufficient amplitude interval for the measured inverse-frequency test -/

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


namespace Device

open Bath.Burn.Rel.Einstein Grey

open Conduction Axis

variable {τ b : ℝ} {d : Device τ b}

theorem unit_upper : magneticUnit Gyro.epsVac < 0.142 := by
  rw [magneticUnit,div_lt_iff₀ light_pos,electricUnit]
  apply Real.sqrt_lt' (by have := light_pos; positivity) |>.mpr
  norm_num [SI.light,Fusion.keV,Gyro.epsVac]

theorem moderate_axis
    (a : CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H))
    (g : d.l ≤ 11000) (t : ℝ) :
    ‖magneticUnit Gyro.epsVac • d.v.field d.H (circle t)‖ < 5300 := by
  have p := magnetic_positive Gyro.eps_pos
  have j := d.wall.pressure.1
  have q := mul_pos p j
  have eq : ‖magneticUnit Gyro.epsVac • d.v.field d.H (circle t)‖ =
      (magneticUnit Gyro.epsVac*d.l) * ‖(d.l⁻¹ • d.v.field d.H) (circle t)‖ := by
    rw [← Real.norm_of_nonneg q.le,← norm_smul,Pi.smul_apply,smul_smul,
      mul_assoc,mul_inv_cancel₀ j.ne',mul_one]
  have u : ‖(d.l⁻¹ • d.v.field d.H) (circle t)‖ ≤ 3.25 := by
    linarith only [(abs_lt.mp (a.axis t)).2,Real.neg_one_le_cos t]
  rw [eq]
  have l := unit_upper.le
  refine lt_of_le_of_lt (b := 0.142*11000*3.25) ?_ (by norm_num)
  gcongr

theorem moderate_peak
    (a : CoreStrength (core d.v.R d.v.z) (d.l⁻¹ • d.v.field d.H))
    (g : d.l ≤ 11000) :
    ∃ ρ : ℝ, 0 < ρ ∧ Conduction.peak d Gyro.epsVac ρ ≤ 5300^2 ∧
      ∀ᶠ Λ in atTop, MagneticTube d ρ Λ := by
  obtain ⟨r,pr,tubes⟩ := strength_tube d a
  obtain ⟨_,F,_,cf,_,k⟩ := reference_extension d Gyro.epsVac
  let S := core d.v.R d.v.z ∩ F ⁻¹' Iio (5300^2)
  have op : IsOpen S := d.v.dom.oi.inter (isOpen_Iio.preimage cf)
  have sub : mirrorAxis ⊆ S := by
    obtain ⟨q,pq,x,_⟩ := a.tube
    rintro _ ⟨t,ht,rfl⟩
    have w := (x (thickening_subset_cthickening _ _ (self_subset_thickening pq mirrorAxis ⟨t,ht,rfl⟩))).1
    refine ⟨w,?_⟩
    change F (circle t) < 5300^2
    rw [k _ w]
    exact max_lt (by norm_num) (pow_lt_pow_left₀ (moderate_axis a g t) (norm_nonneg _) (by norm_num))
  obtain ⟨u,pu,h⟩ := mirrorAxis_compact.exists_cthickening_subset_open op sub
  have p := lt_min pr pu
  refine ⟨_,p,?_,tubes.mono fun _ t => t.shrink p (min_le_left _ _)⟩
  have n : circle 0 ∈ thickening (min r u) mirrorAxis :=
    self_subset_thickening p mirrorAxis ⟨0,⟨neg_nonpos.mpr Real.pi_pos.le,Real.pi_pos.le⟩,rfl⟩
  apply csSup_le (Nonempty.image _ ⟨_,n⟩)
  rintro _ ⟨z,hz,rfl⟩
  have m := h (thickening_subset_cthickening _ _
    (thickening_mono (min_le_right r u) mirrorAxis hz))
  have l : F z < 5300^2 := m.2
  rw [k z m.1] at l
  exact (max_lt_iff.mp l).2.le


end Device
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
