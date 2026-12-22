/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSmallAction

/-! # The complex Fourier action as two physical flux integrals -/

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

theorem speed_continuous (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} (m : SmoothPath Φ) :
    Continuous (i.normalSpeed Φ) := by
  let F := fun p : ℝ × Space => Φ p.1 p.2
  have cf : Continuous (fderiv ℝ F) := m.forward.continuous_fderiv (by norm_num)
  have eq (x : Space) : deriv (fun t => Φ t x) 0 = fderiv ℝ F (0,x) (1,0) :=
    ((m.forward.differentiable (by norm_num) (0,x)).hasFDerivAt.comp_hasDerivAt
      (l := F) (f := fun t : ℝ => (t,x)) 0
      ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x))).deriv
  unfold normalSpeed
  simp_rw [eq]
  exact Complex.continuous_ofReal.comp
    (((cf.comp (continuous_const.prodMk i.ak.continuous)).clm_apply continuous_const).inner i.cn.neg)

theorem real_action (i : CurvedFace) {Φ : ℝ → Space ≃ₜ Space} (m : SmoothPath Φ)
    {P : Space → ℝ} (cp : Continuous (P ∘ i.toTestFace.map)) :
    faceMean (i.density (i.normalSpeed Φ) * fun q => (P (i.toTestFace.map q) : ℂ)) =
      ((((2*π)⁻¹)^2 * i.surfaceRate Φ P : ℝ) : ℂ) := by
  have c := cell_integrable ((jac_cont i.toClockFace).mul (cp.mul (Complex.continuous_re.comp (i.speed_continuous m))))
  unfold surfaceRate
  have e := integral_prod _ c
  simp only [Pi.mul_apply,Function.comp_apply] at e
  unfold cellMeasure area
  rw [e]
  simp only [faceMean,intervalIntegral.integral_of_le two_pi_pos.le,Pi.mul_apply,
    density,normalSpeed,Complex.ofReal_re,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_inv,Complex.ofReal_ofNat,← integral_complex_ofReal,area]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  ring

end CurvedFace

end Persist

end PlasmaLean.Circular.Construction.Flow
