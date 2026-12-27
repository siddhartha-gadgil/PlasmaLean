/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelConeCover
public import PlasmaLean.Design.CircularMovingGraphJumpDilation

/-! # Uniform squared-distance density bounds on surface charts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank


open Burn.Operating Bath.Burn
open Bath.Burn.Rel.Kernel



open Rel.Flight.Species Rel.Mild RelBackground MaxwellGroup
open Metric
namespace ConeGeometry

theorem continuous_area {F : Plane → Space} (c : ContDiff ℝ 2 F) : Continuous (faceJac F) := by
  have d := c.continuous_fderiv (by norm_num)
  unfold faceJac
  dsimp only
  fun_prop

theorem band_dilate (F : Plane → Space) {L : ℝ} (p : 0 < L) (X : Space) (a b : ℝ) :
    band (L • F) X a b = band F (L⁻¹ • X) (a/L^2) (b/L^2) := by
  ext x
  have e : F x - L⁻¹ • X = L⁻¹ • ((L • F) x-X) := by
    rw [smul_sub,Pi.smul_apply,inv_smul_smul₀ p.ne']
  simp only [band,mem_ofPred_eq,mem_Ioc,e,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.le),
    div_pow,inv_mul_eq_div,div_lt_div_iff_of_pos_right (sq_pos_of_pos p),
    div_le_div_iff_of_pos_right (sq_pos_of_pos p)]

theorem cell_bound (D : Set Plane) (d : MeasurableSet D) :
    cellMeasure.real D ≤ volume.real (angularCell ∩ D) := by
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  rw [measureReal_def,cellMeasure,Measure.prod_restrict,Measure.restrict_apply d]
  apply ENNReal.toReal_mono
  · exact ((measure_mono inter_subset_left).trans_lt cp.measure_lt_top).ne
  exact measure_mono (fun _ h => ⟨⟨Ioc_subset_Icc_self h.2.1,Ioc_subset_Icc_self h.2.2⟩,h.1⟩)

def AreaDensity (F : Plane → Space) (S : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ X : Space, ∀ a b : ℝ, a ≤ b → b ≤ S^2 →
    (∫ z in band (L • F) X a b, faceJac (L • F) z ∂cellMeasure) ≤ C*(b-a)

theorem area (F : Plane → Space) (c : ContDiff ℝ 2 F)
    (inj : ∀ z, Function.Injective (fderiv ℝ F z)) (S : ℝ) : AreaDensity F S := by
  obtain ⟨C,h,g⟩ := cover F c inj S
  have cp : IsCompact angularCell := isCompact_Icc.prod isCompact_Icc
  have ca := continuous_area c
  obtain ⟨M,l⟩ := cp.exists_bound_of_continuousOn ca.continuousOn
  have j : ∀ᵐ z ∂cellMeasure, faceJac F z ≤ |M| := by
    rw [cellMeasure,Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with z t
    exact (le_abs_self _).trans ((l z ⟨Ioc_subset_Icc_self t.1,Ioc_subset_Icc_self t.2⟩).trans
      (le_abs_self _))
  refine ⟨|M| * C,by positivity,?_⟩
  filter_upwards [g,eventually_gt_atTop 0] with L k p X a b ab sb
  rw [band_dilate F p,faceJac_dilate]
  let Y := band F (L⁻¹ • X) (a/L^2) (b/L^2)
  have m : MeasurableSet Y := by
    have cf := c.continuous
    exact (show Continuous (fun x => ‖F x-L⁻¹ • X‖^2) by fun_prop).measurable measurableSet_Ioc
  have w := (cell_bound Y m).trans (k _ _ _ (div_le_div_of_nonneg_right ab (sq_nonneg _))
    (div_le_div_of_nonneg_right sb (sq_nonneg _)))
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]
  have b₁ : (∫ z in Y, faceJac F z ∂cellMeasure) ≤ cellMeasure.real Y * |M| := by
    refine (integral_mono_ae (cell_integrable ca).integrableOn (integrable_const |M|)
      (ae_restrict_of_ae j)).trans ?_
    rw [setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left b₁ (sq_nonneg L)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w (abs_nonneg M))
    (sq_nonneg L)).trans ?_
  exact le_of_eq (by field_simp)

theorem wall {K : Set Space} {l : ℝ} {j : Jet K 0} {A B D E : AnglePoint → Space}
    {v : TraceVacuum l j A B D E} {H : Space → Space}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V G W : Set Space}
    {μ p₁ p₂ β C : ℝ} (u : WallData v H μ p₁ p₂ β i o U V G W Ψ C) (S : ℝ) :
    AreaDensity (torusMap v.R v.z) S ∧ AreaDensity (torusMap v.S v.w) S := by
  constructor
  · apply area _ _ v.dom.inner.immersion
    rw [← u.first]
    exact (u.reg.point_smooth i).of_le (by norm_num)
  apply area _ _ v.dom.outer.immersion
  rw [← u.last]
  exact (u.reg.point_smooth o).of_le (by norm_num)

end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
