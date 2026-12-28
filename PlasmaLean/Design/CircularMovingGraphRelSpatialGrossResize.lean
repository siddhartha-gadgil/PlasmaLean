/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialGrossPositiveAmount

/-! # Geometry of arbitrarily small translated observation regions -/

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

def resize (a : Space) (d : ℝ) (z : Space) := d • z + a

variable {a : Space} {d : ℝ} {A U : Set Space}

def resizeMap (a : Space) (pd : 0 < d) : Space ≃ₜ Space :=
  (Homeomorph.smulOfNeZero d pd.ne').trans (Homeomorph.addRight a)

theorem resize_frontier (a : Space) (pd : 0 < d) (A : Set Space) :
    frontier (resize a d '' A) = resize a d '' frontier A :=
  ((resizeMap a pd).image_frontier A).symm

theorem resize_volume (a : Space) (pd : 0 < d) (ma : MeasurableSet A) :
    volume.real (resize a d '' A) = d^3 * volume.real A := by
  have eq : resize a d '' A = (fun x : Space => x + -a) ⁻¹' region A d := by
    ext x
    change (∃ y ∈ A, d • y + a = x) ↔ ∃ y ∈ A, d • y = x + -a
    simp only [← sub_eq_add_neg,eq_sub_iff_add_eq]
  rw [eq,measureReal_def,measure_preimage_add_right,← measureReal_def,region,
    Dilation.scaled_region pd,Dilation.volume_scale pd ma]

theorem resize_layer (a : Space) (pd : 0 < d) (t : ℝ) (A : Set Space) :
    thickening t (resize a d '' A) = resize a d '' thickening (t/d) A := by
  have eq (x y : Space) : dist (resize a d x) (resize a d y) = d * dist x y := by
    rw [resize,resize,dist_add_right,dist_smul₀,Real.norm_of_nonneg pd.le]
  ext x
  rw [mem_thickening_iff]
  constructor
  · rintro ⟨_,⟨y,m,rfl⟩,h⟩
    obtain ⟨z,rfl⟩ := (resizeMap a pd).surjective x
    refine ⟨z,mem_thickening_iff.mpr ⟨y,m,(lt_div_iff₀ pd).mpr ?_⟩,rfl⟩
    rwa [mul_comm,← eq]
  rintro ⟨z,h,rfl⟩
  obtain ⟨y,m,l⟩ := mem_thickening_iff.mp h
  refine ⟨_,⟨y,m,rfl⟩,?_⟩
  rw [eq,mul_comm]
  exact (lt_div_iff₀ pd).mp l

theorem eventually_inside (h : Bornology.IsBounded A) (u : IsOpen U) (ha : a ∈ U) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, resize a d '' A ⊆ U := by
  obtain ⟨r,p,b⟩ := Metric.isOpen_iff.mp u a ha
  obtain ⟨M,m,k⟩ := h.subset_ball_lt 0 0
  filter_upwards [Ioc_mem_nhdsGT (div_pos p m)] with d e
  rintro _ ⟨z,hz,rfl⟩
  apply b
  rw [mem_ball,resize,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg e.1.le]
  have l := mem_ball_zero_iff.mp (k hz)
  exact (mul_lt_mul_of_pos_left l e.1).trans_le ((le_div_iff₀ m).mp e.2)

end Gross

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
