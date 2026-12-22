/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallScalarProbe
public import PlasmaLean.Design.CircularWallTubeBulk
public import PlasmaLean.Design.CircularWallCylinderBound

/-! # Uniform energy control of physical test fields on subcollars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

namespace CurvedFace

theorem probe_cost (i : CurvedFace) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (h : ℝ), 0 < h → h < d → ∀ D ⊆ i.tube '' cutBox h,
    ∀ F : ℝ → Plane → ℂ, ContDiff ℝ 2 (Function.uncurry F) →
    (∀ r, FacePeriodic (F r)) → ∀ L : ℂ →L[ℝ] ℝ, ‖L‖ ≤ 1 →
    ∃ A : Space → Space, ClosedTest univ A ∧
      (∀ q w, inner ℝ (fderiv ℝ i.toTestFace.map q w) (A (i.toTestFace.map q)) =
        L (fderiv ℝ (F 0) q w)) ∧
      (∫ x in D, ‖A x‖^2) ≤ C * ∫ r in (0:ℝ)..h, cylinderFirst F r := by
  obtain ⟨a,M,pa,pm,probe⟩ := i.scalar_probe
  obtain ⟨b,B,pb,pp,bulk⟩ := i.tube_bulk
  refine ⟨min a b,B*(M^2*(3*(2*π)^2)),lt_min pa pb,by positivity,?_⟩
  intro h ph hd D sub F cf per L le
  obtain ⟨A,c,t,eq,bd⟩ := probe F cf per L le
  refine ⟨A,t,eq,?_⟩
  apply (bulk h ph (lt_min_iff.mp hd).2 D sub (fun x => ‖A x‖^2)
    (c.norm.pow 2) (fun _ => sq_nonneg _)).trans
  rw [mul_assoc B,mul_assoc (M^2)]
  apply mul_le_mul_of_nonneg_left _ pp.le
  have c1 : ContDiff ℝ 1 (Function.uncurry F) := cf.of_le (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left (cylinder_derivative_bound c1 ph) (sq_nonneg M))
  rw [← integral_const_mul]
  have cp := compact_cutBox h
  have cc := c.comp (i.tube_analytic i.normal_analytic).continuous
  apply setIntegral_mono_on (cc.norm.pow 2 |>.continuousOn.integrableOn_compact cp)
    ((continuous_const.mul ((c1.continuous_fderiv one_ne_zero).norm.pow 2)).continuousOn.integrableOn_compact cp)
    cp.measurableSet
  intro p hp
  have lt : |p.1| < a := by
    rw [abs_of_nonneg hp.1.1]
    exact hp.1.2.trans_lt (lt_min_iff.mp hd).1
  simp only [Pi.pow_apply,Pi.mul_apply,Function.comp_apply]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (bd p lt hp.2) 2

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
