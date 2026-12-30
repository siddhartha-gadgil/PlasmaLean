/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewCalibrationIdentity
public import PlasmaLean.Design.CircularMovingGraphWallFiniteReviewCells

/-! # Material laws without a small displacement or isotopy requirement -/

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

namespace Calibration
open Audit
open scoped Classical ENNReal NNReal
open FiniteLift WallVacuum

variable {D W : Set Space} {A B V X : Space → Space} {Φ : Space ≃ₜ Space}
    {η h γ p : ℝ} {n : Space → ℝ}

variable {T : Space ≃ₜ Space}

/-- The material map acts on one plasma cell. No estimate on its size
and no extension of the motion to a path are required. -/
structure Motion (D : Set Space) (T : Space ≃ₜ Space) : Prop where
  smooth : ContDiff ℝ 2 T
  pos : ∀ x, 0 < (fderiv ℝ T x).det
  keep : T '' D = D

theorem Motion.mass (m : Motion D T) (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (γ : ℝ) : Mass D γ (density T) := by
  have c : ContDiff ℝ 1 T := m.smooth.of_le (by norm_num)
  have det := ContinuousLinearMap.continuous_det.comp (c.continuous_fderiv one_ne_zero)
  have p (x) : 0 < density T x := inv_pos.mpr (m.pos _)
  have cd : Continuous (density T) :=
    (det.comp T.symm.continuous).inv₀ (fun _ => (m.pos _).ne')
  have d : IntegrableOn (density T) D :=
    (cd.continuousOn.integrableOn_compact cp).mono_set subset_closure
  have r := cd.rpow_const (p := γ) (fun x => Or.inl (p x).ne')
  refine ⟨ae_of_all _ (fun x => (p x).le),d,
    (r.continuousOn.integrableOn_compact cp).mono_set subset_closure,?_⟩
  have k : IntegrableOn (fun _ : Space => (1:ℝ)) D :=
    integrableOn_const (measure_ne_top_of_subset subset_closure cp.measure_lt_top.ne)
  rw [integral_sub d k]
  exact sub_eq_zero.mpr (advect_mass c m.keep md (fun x _ => m.pos x))

/-- The stated density and two-form laws hold pointwise, also on the
boundary. The common map may have a tangential component. -/
def MaterialLaw (D : Set Space) (B : Space → Space) (T Φ : Space ≃ₜ Space) : Prop :=
  let L := T.trans Φ
  L '' D = Φ '' D ∧ ∀ x,
    density T (T x) = (fderiv ℝ T x).det⁻¹ ∧
    (B + (pushField T B - B)) (T x) =
      (fderiv ℝ T x).det⁻¹ • fderiv ℝ T x (B x) ∧
    pushMass Φ (density T) (L x) = (fderiv ℝ L x).det⁻¹ ∧
    pushField Φ (B + (pushField T B - B)) (L x) =
      (fderiv ℝ L x).det⁻¹ • fderiv ℝ L x (B x)

theorem Motion.law (m : Motion D T) (w : Chart W V Φ) (B : Space → Space) :
    MaterialLaw D B T Φ := by
  have z : ContDiff ℝ 1 T := m.smooth.of_le (by norm_num)
  have c : ContDiff ℝ 1 Φ := w.smooth.of_le (by norm_num)
  constructor
  · change (fun x => Φ (T x)) '' D = _
    rw [← image_image,m.keep]
  intro x
  have p : 0 < (fderiv ℝ (T.trans Φ) x).det := by
    rw [Euler.det_comp z c,w.jac]
    exact mul_pos (w.pos _) (m.pos _)
  have e : pushMass Φ (density T) ((T.trans Φ) x) = density (T.trans Φ) ((T.trans Φ) x) := by
    change pushMass Φ (density T) (Φ (T x)) = density _ (Φ (T x))
    rw [pushMass,Φ.symm_apply_apply,Euler.density_comp z c]
  rw [add_sub_cancel,← Euler.push_comp z c,e]
  simp [density,pushField,abs_of_pos p,abs_of_pos (m.pos x)]

end Calibration
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
