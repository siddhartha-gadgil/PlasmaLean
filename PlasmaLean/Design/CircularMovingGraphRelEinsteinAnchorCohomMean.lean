/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorCohomFields

/-! # Zero mean of a derivative on the angular torus -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

namespace Predictor

variable {f g : Newton.Angular}

def ctrace (f : Newton.Angular) := Continuous (fun p : Plane => f (p.1,p.2))

structure Periodic (f : Newton.Angular) : Prop where
  smooth : ∀ x y : ℝ, ContDiffAt ℂ 1 f (x,y)
  pa : ∀ x y, f (x+2*π,y) = f (x,y)
  pu : ∀ x y, f (x,y+2*π) = f (x,y)

theorem mean_formula (f : Newton.Angular) :
    mean f = (2*(π:ℂ))⁻¹ * ((2*(π:ℂ))⁻¹ *
      ∫ y in (0:ℝ)..2*π, ∫ x in (0:ℝ)..2*π, f (x,y)) := by
  simp [mean,coeff2,Newton.row,coeff1,intervalIntegral.integral_const_mul]

theorem mean_swap (h : ctrace f) :
    mean f = (2*(π:ℂ))⁻¹ * ((2*(π:ℂ))⁻¹ *
      ∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, f (x,y)) := by
  rw [mean_formula]
  let K := Ioc (0:ℝ) (2*π)
  let F := fun y x : ℝ => f (x,y)
  have cont : Continuous (Function.uncurry F) := h.comp continuous_swap
  have i : Integrable (Function.uncurry F) ((volume.restrict K).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact (cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  simp only [intervalIntegral.integral_of_le two_pi_pos.le]
  exact congrArg (fun z : ℂ => (2*(π:ℂ))⁻¹ * ((2*(π:ℂ))⁻¹ * z)) (integral_integral_swap (f := F) i)

namespace Periodic
variable (h : Periodic f)
include h

theorem trace : ctrace f :=
  continuous_iff_continuousAt.mpr fun z =>
    (h.smooth _ _).continuousAt.comp (f := fun p : Plane => ((p.1:ℂ),(p.2:ℂ))) (by fun_prop)

theorem derivative (v : Newton.Angles) : ctrace (fun z => fderiv ℂ f z v) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have d := ((h.smooth p.1 p.2).fderiv_right (m := 0) (by simp)).continuousAt
  exact (d.clm_apply continuousAt_const).comp (f := fun z : Plane => ((z.1:ℂ),(z.2:ℂ)))
    (by fun_prop)

theorem mx : mean (dx f) = 0 := by
  have integral (y : ℝ) : (∫ x in (0:ℝ)..2*π, dx f (x,y)) = 0 := by
    have cont : Continuous (fun x : ℝ => dx f (x,y)) :=
      (h.derivative (1,0)).comp (continuous_id.prodMk continuous_const)
    have d (x : ℝ) : HasDerivAt (fun t : ℝ => f (t,y)) (dx f (x,y)) x := by
      have u := ((h.smooth x y).differentiableAt one_ne_zero).hasFDerivAt.restrictScalars ℝ
      have v : HasDerivAt (fun t : ℝ => ((t:ℂ),(y:ℂ))) ((1,0) : Newton.Angles) x := by
        simpa using (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt.prodMk
          (hasDerivAt_const x (y:ℂ))
      exact u.comp_hasDerivAt x v
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (cont.intervalIntegrable _ _)]
    simpa using sub_eq_zero.mpr (h.pa 0 y)
  simp only [mean_formula,integral,intervalIntegral.integral_zero,mul_zero]

theorem mt : mean (dt f) = 0 := by
  have integral (x : ℝ) : (∫ y in (0:ℝ)..2*π, dt f (x,y)) = 0 := by
    have cont : Continuous (fun y : ℝ => dt f (x,y)) :=
      (h.derivative (0,1)).comp (continuous_const.prodMk continuous_id)
    have d (y : ℝ) : HasDerivAt (fun t : ℝ => f (x,t)) (dt f (x,y)) y := by
      have u := ((h.smooth x y).differentiableAt one_ne_zero).hasFDerivAt.restrictScalars ℝ
      have v : HasDerivAt (fun t : ℝ => ((x:ℂ),(t:ℂ))) ((0,1) : Newton.Angles) y := by
        simpa using (hasDerivAt_const y (x:ℂ)).prodMk
          (Complex.ofRealCLM.hasFDerivAt (x := y)).hasDerivAt
      exact u.comp_hasDerivAt y v
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (cont.intervalIntegrable _ _)]
    simpa using sub_eq_zero.mpr (h.pu x 0)
  rw [mean_swap (f := dt f) (h.derivative (0,1))]
  simp only [integral,intervalIntegral.integral_zero,mul_zero]

end Periodic

end Predictor


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
