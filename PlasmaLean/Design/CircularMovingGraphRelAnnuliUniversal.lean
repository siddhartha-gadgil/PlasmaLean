/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelAnnuliBox

/-! # Universal Kirchhoff coefficient for embedded tori after dilation -/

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


/-- Squared-distance density with the coefficient specified in advance. -/
theorem wave_bound {F : Plane → Space} {S C : ℝ} (c : ContDiff ℝ 2 F)
    (p : 0 ≤ S) (hC : 0 ≤ C)
    (e : ∀ᶠ L : ℝ in atTop, ∀ X : Space, ∀ a b : ℝ, a ≤ b → b ≤ S^2 →
      (∫ z in band (L • F) X a b, faceJac (L • F) z ∂cellMeasure) ≤ C*(b-a)) :
    UniformM7 F S (C*2) := by
  filter_upwards [e] with L k X φ
  have cl : ContDiff ℝ 2 (L • F) := contDiff_const.smul c
  have := squared_finite cl X
  have hL : (squared (L • F) X).restrict (Iic (S^2)) ≤ ENNReal.ofReal C • volume := by
    apply density hC
    intro a b ab
    rw [measureReal_def, Measure.restrict_apply measurableSet_Ioc,Ioc_inter_Iic]
    by_cases j : a ≤ b ⊓ S^2
    · rw [squared_apply cl]
      apply ENNReal.toReal_le_of_le_ofReal (by exact mul_nonneg hC (sub_nonneg.mpr ab))
      exact ENNReal.ofReal_le_ofReal ((k X a _ j inf_le_right).trans
        (mul_le_mul_of_nonneg_left (sub_le_sub inf_le_left le_rfl) hC))
    rw [Ioc_eq_empty (not_lt.mpr (not_le.mp j).le), measure_empty, ENNReal.toReal_zero]
    exact mul_nonneg hC (sub_nonneg.mpr ab)
  have g := Measure.restrict_mono (s := Ioc 0 (S^2)) (s' := Ioc 0 (S^2)) Subset.rfl hL
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr Ioc_subset_Iic_self,
    Measure.restrict_smul] at g
  unfold wave
  refine (lintegral_mono' g le_rfl).trans ?_
  rw [lintegral_smul_measure,smul_eq_mul,change S p φ,ENNReal.ofReal_mul hC,mul_assoc]
  norm_num

/-- Absolute coefficient for either embedded winding surface. -/
def sheetConstant : ℝ := 4 * price * 2

theorem sheetConstant_nonneg : 0 ≤ sheetConstant :=
  mul_nonneg (mul_nonneg (by norm_num) price_nonneg) (by norm_num)

/-- The time horizon and geometry enter only the threshold scale.
Neither enters the coefficient multiplying the one-dimensional integral. -/
theorem universal_m7 {R z : ℝ → ℝ → ℝ} (h : EmbeddedTorus R z) {S : ℝ} (p : 0 ≤ S) :
    UniformM7 (torusMap R z) S sheetConstant := by
  apply wave_bound h.toPeriodicC2Torus.contDiff_torusMap p
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) price_nonneg)
  filter_upwards [fixed_price h S,eventually_gt_atTop 0] with L k l X a b ab sb
  rw [band_dilate _ l,faceJac_dilate]
  have w := k (L⁻¹ • X) _ _ (div_le_div_of_nonneg_right ab (sq_nonneg L))
    (div_le_div_of_nonneg_right sb (sq_nonneg L))
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left w (sq_nonneg L)).trans ?_
  exact le_of_eq (by field_simp)


end ConeGeometry
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
