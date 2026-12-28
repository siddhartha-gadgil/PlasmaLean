/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossSphere
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossChartFamily

/-! # Surface and volume formulas for a continuum of round probes -/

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


namespace Gross
open Real

def sphereChart (u : Space) (r : ℝ) := resize u r ∘ spherePoint

variable {u : Space} {r : ℝ}

theorem ball_volume (u : Space) (p : 0 ≤ r) :
    volume.real (ball u r) = r^3 * (π*4/3) := by
  rw [measureReal_def,EuclideanSpace.volume_ball_fin_three,ENNReal.toReal_mul,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal p,ENNReal.toReal_ofReal (by positivity)]

theorem ball_volume_pos (u : Space) (p : 0 < r) :
    0 < volume.real (ball u r) := by
  rw [ball_volume _ p.le]
  positivity

theorem sphere_range (u : Space) (p : 0 < r) :
    range (sphereChart u r) ⊆ frontier (ball u r) := by
  rw [frontier_ball _ p.ne']
  rintro _ ⟨q,rfl⟩
  rw [sphereChart,Function.comp_apply,resize,mem_sphere,dist_eq_norm,add_sub_cancel_right,
    norm_smul,Real.norm_of_nonneg p.le,sphere_norm,mul_one]

theorem sphere_boundary (u : Space) (p : 0 < r) :
    frontier (ball u r) = sphereChart u r '' angularCell := by
  apply Subset.antisymm _ (image_subset_range _ _ |>.trans (sphere_range u p))
  rw [frontier_ball _ p.ne']
  intro y hy
  have e : ‖r⁻¹ • (y-u)‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,← dist_eq_norm,mem_sphere.mp hy,
      inv_mul_cancel₀ p.ne']
  obtain ⟨q,m,h⟩ := sphere_onto e
  exact ⟨q,m,by rw [sphereChart,Function.comp_apply,h,resize,
    smul_inv_smul₀ p.ne',sub_add_cancel]⟩

theorem area_resize (X : Angle → Space) (u : Space) (d : ℝ) :
    area (resize u d ∘ X) = d^2 * area X := by
  rw [area,area,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  have e : normal (resize u d ∘ X) z = normal (d • X) z := by
    have q : fderiv ℝ (resize u d ∘ X) z = fderiv ℝ (d • X) z := by
      change fderiv ℝ (fun y => (d • X) y + u) z = _
      rw [fderiv_add_const]
    rw [normal,normal,q]
  rw [e,normal_scale,norm_smul,Real.norm_of_nonneg (sq_nonneg d)]

def roundBound (a : ℝ) := area spherePoint / (a * (π*4/3))

theorem ball_chart (u : Space) {a : ℝ} (p : 0 < a) (h : a ≤ r) :
    Chart (sphereChart u r) (ball u r) (roundBound a) := by
  have q := p.trans_le h
  refine ⟨((contDiff_const (c:=r)).smul sphere_smooth).add (contDiff_const (c:=u)),regular_ball _ q.le,
    ball_volume_pos _ q,sphere_boundary _ q,?_⟩
  rw [sphereChart,area_resize,roundBound,ball_volume _ q.le]
  have m : 0 ≤ area spherePoint := integral_nonneg (fun _ => norm_nonneg _)
  have y := mul_le_mul_of_nonneg_right h m
  field_simp
  nlinarith only [y]

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
