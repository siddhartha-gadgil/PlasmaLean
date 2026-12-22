/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSampleShellEndpoints

/-! # Comparison of chart derivative integrals with cylinder energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open MeasureTheory

open Filter

open Topology Metric

private theorem cylinder_cost {G : ℝ → Plane → ℂ} {h : ℝ}
    (c : Continuous (Function.uncurry G)) (ph : 0 < h) :
    (∫ p in cutBox h, ‖G p.1 p.2‖^2) = (2*π)^2 * ∫ r in (0:ℝ)..h, faceCost (G r) := by
  have int : IntegrableOn (fun p : BoxPoint => ‖G p.1 p.2‖^2) (cutBox h) :=
    (c.norm.pow 2).continuousOn.integrableOn_compact (compact_cutBox h)
  unfold IntegrableOn at int
  rw [cutBox, Measure.volume_eq_prod ℝ Plane, ← Measure.prod_restrict,
    Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at int ⊢
  rw [integral_prod _ int,intervalIntegral.integral_of_le ph.le,← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro r _
  have cg : Continuous (fun q : Plane => ‖G r q‖^2) :=
    (c.comp (continuous_const.prodMk continuous_id)).norm.pow 2
  have ig := cg.continuousOn.integrableOn_compact (μ := volume)
    (isCompact_Icc.prod isCompact_Icc : IsCompact angularCell)
  unfold IntegrableOn at ig
  rw [Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict] at ig
  dsimp only
  rw [integral_prod _ ig,faceCost_real,← mul_assoc,← mul_pow,mul_inv_cancel₀ two_pi_pos.ne',
    one_pow,one_mul]
  simp only [intervalIntegral.integral_of_le two_pi_pos.le,integral_Icc_eq_integral_Ioc]

theorem cylinder_integral {F : ℝ → Plane → ℂ} {h : ℝ}
    (cf : ContDiff ℝ 1 (Function.uncurry F)) (ph : 0 < h) :
    (∫ p in cutBox h, ‖faceDx (F p.1) (1,0) p.2‖^2 + ‖faceDx (F p.1) (0,1) p.2‖^2 +
      ‖normalDx F p.1 p.2‖^2) ≤ (2*π)^2 * ∫ r in (0:ℝ)..h, cylinderFirst F r := by
  obtain ⟨d,e⟩ := cylinder_smooth cf
  let A := fun r => faceDx (F r) (1,0)
  let B := fun r => faceDx (F r) (0,1)
  have ca : Continuous (Function.uncurry A) := d _
  have cb : Continuous (Function.uncurry B) := d _
  have int {G : ℝ → Plane → ℂ} (c : Continuous (Function.uncurry G)) :
      IntegrableOn (fun p : BoxPoint => ‖G p.1 p.2‖^2) (cutBox h) :=
    (c.norm.pow 2).continuousOn.integrableOn_compact (compact_cutBox h)
  have ia := (faceCost_continuous (F := A) ca).intervalIntegrable (μ := volume) 0 h
  have ib := (faceCost_continuous (F := B) cb).intervalIntegrable (μ := volume) 0 h
  have ic := (faceCost_continuous (F := normalDx F) e).intervalIntegrable (μ := volume) 0 h
  change (∫ p in cutBox h, ‖A p.1 p.2‖^2 + ‖B p.1 p.2‖^2 + ‖normalDx F p.1 p.2‖^2) ≤ _
  erw [integral_add ((int ca).add (int cb)) (int e),integral_add (int ca) (int cb),
    cylinder_cost ca ph,cylinder_cost cb ph,cylinder_cost e ph,← mul_add,← mul_add,
    ← intervalIntegral.integral_add ia ib,← intervalIntegral.integral_add (ia.add ib) ic]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply intervalIntegral.integral_mono_on ph.le ((ia.add ib).add ic)
    ((cylinder_continuous cf).intervalIntegrable ..)
  intro r _
  exact add_le_add_left (add_le_add_left
    (le_add_of_nonneg_left (faceCost_nonneg (smooth_face cf r).continuous)) _) _

end Persist

end PlasmaLean.Circular.Construction.Flow
