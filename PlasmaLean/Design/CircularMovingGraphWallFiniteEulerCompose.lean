/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAdmissible

/-! # Composition of material slides and graph charts -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear


variable {D W : Set Space} {V B : Space → Space} {T Φ : Space ≃ₜ Space}

namespace Euler

theorem deriv_comp (t : ContDiff ℝ 1 T) (c : ContDiff ℝ 1 Φ) (x : Space) :
    fderiv ℝ (T.trans Φ) x = (fderiv ℝ Φ (T x)).comp (fderiv ℝ T x) :=
  fderiv_comp x (c.differentiable one_ne_zero (T x)) (t.differentiable one_ne_zero x)

theorem det_comp (t : ContDiff ℝ 1 T) (c : ContDiff ℝ 1 Φ) (x : Space) :
    (fderiv ℝ (T.trans Φ) x).det = (fderiv ℝ Φ (T x)).det * (fderiv ℝ T x).det := by
  rw [deriv_comp t c x]
  exact LinearMap.det_comp (fderiv ℝ Φ (T x)).toLinearMap (fderiv ℝ T x).toLinearMap

theorem density_comp (t : ContDiff ℝ 1 T) (c : ContDiff ℝ 1 Φ) (x : Space) :
    density (T.trans Φ) (Φ x) = density T x / (fderiv ℝ Φ x).det := by
  have e : (T.trans Φ).symm (Φ x) = T.symm x := congrArg T.symm (Φ.symm_apply_apply x)
  rw [density,e,det_comp t c,T.apply_symm_apply,mul_inv_rev,density,div_eq_mul_inv]

/-- Push the magnetic two-form by the composed map, or in two stages. -/
theorem push_comp (t : ContDiff ℝ 1 T) (c : ContDiff ℝ 1 Φ) (B : Space → Space) :
    pushField (T.trans Φ) B = pushField Φ (pushField T B) := by
  funext y
  have e : (T.trans Φ).symm y = T.symm (Φ.symm y) := rfl
  unfold pushField
  rw [e,det_comp t c,deriv_comp t c,T.apply_symm_apply,abs_mul,mul_inv,
    ContinuousLinearMap.comp_apply,map_smul,mul_smul]

end Euler

namespace MaterialPath

theorem moved (a : MaterialPath D T) (Φ : Space ≃ₜ Space) :
    T.trans Φ '' D = Φ '' D := by
  change (fun x => Φ (T x)) '' D = _
  rw [← image_image,a.endpoint.2.1]

theorem moved_positive (a : MaterialPath D T) (w : Chart W V Φ) :
    ∀ x ∈ closure D, 0 < (fderiv ℝ (T.trans Φ) x).det := by
  intro x hx
  rw [Euler.det_comp a.endpoint.1 (w.smooth.of_le (by norm_num)),w.jac]
  exact mul_pos (w.pos _) (a.endpoint.2.2 x hx)

end MaterialPath

theorem Chart.apply_deriv (w : Chart W V Φ) (x y : Space) :
    fderiv ℝ Φ x y = y + fderiv ℝ V x y := by
  have e : V = ⇑Φ - id := by
    ext1 z
    rw [Pi.sub_apply,w.chart,id_eq,add_sub_cancel_left]
  rw [e,fderiv_sub (w.smooth.differentiable (by norm_num) x) differentiableAt_id,
    fderiv_id]
  change _ = y + (fderiv ℝ Φ x y - y)
  abel

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
