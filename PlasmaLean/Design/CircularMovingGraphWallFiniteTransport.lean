/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteVacuum

/-! # Square-integrable fluxes on a moved measurable region -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

open WallVacuum

variable {D W : Set Space} {B X Y V : Space → Space} {Φ : Space ≃ₜ Space}

/-- A fixed smooth diffeomorphism is bounded on the flux space for
any measurable region with compact closure. No condition on the
measure of the boundary is required. -/
theorem transport_mem (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (c : ContDiff ℝ 1 Φ) (d : ContDiff ℝ 1 Φ.symm)
    (m : MemLp B 2 (volume.restrict D)) :
    MemLp (pushField Φ B) 2 (volume.restrict (Φ '' D)) := by
  have nz := homeo_nz Φ c d
  have r := c.continuous_fderiv one_ne_zero
  have cont : Continuous (fun x => ‖fderiv ℝ Φ x‖^2 / |(fderiv ℝ Φ x).det|) :=
    (r.norm.pow 2).div (ContinuousLinearMap.continuous_det.comp r).abs
      (fun x => abs_ne_zero.mpr (nz x))
  obtain ⟨K,k⟩ := cp.exists_bound_of_continuousOn cont.continuousOn
  have bd (x) (hx : x ∈ closure D) (w : Space) :
      ‖fderiv ℝ Φ x w‖^2 ≤ K * |(fderiv ℝ Φ x).det| * ‖w‖^2 := by
    have z := (div_le_iff₀ (abs_pos.mpr (nz x))).mp ((le_abs_self _).trans (k x hx))
    refine (pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ Φ x).le_opNorm w) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right z (sq_nonneg _)
  have a := (memLp_indicator_iff_restrict md.nullMeasurableSet).mpr m
  have b := (push_norm cp Φ _ c (fun x _ => nz x) (a.restrict (closure D)) bd).1
  have u := b.mono_measure (Measure.restrict_mono (image_mono (subset_closure (s:=D))) le_rfl)
  refine (memLp_congr_ae ?_).mp u
  filter_upwards [ae_restrict_mem (Φ.measurableEmbedding.measurableSet_image' md)] with y hy
  rw [Φ.image_eq_preimage_symm] at hy
  simp only [pushField,indicator_of_mem (show Φ.symm y ∈ D from hy)]

end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
