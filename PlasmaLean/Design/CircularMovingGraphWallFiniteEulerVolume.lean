/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEulerEnergy

/-! # Finite moved energy and conservation of mass on the image cell -/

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

theorem density_pos (j : ∀ x ∈ closure D, 0 < (fderiv ℝ T x).det) :
    ∀ y ∈ T '' closure D, 0 < density T y := by
  rintro _ ⟨x,hx,rfl⟩
  rw [density,T.symm_apply_apply]
  exact inv_pos.mpr (j x hx)

theorem density_cont (c : ContDiff ℝ 1 T)
    (j : ∀ x ∈ closure D, 0 < (fderiv ℝ T x).det) :
    ContinuousOn (density T) (T '' closure D) := by
  have d := ContinuousLinearMap.continuous_det.comp (c.continuous_fderiv one_ne_zero)
  refine (d.comp T.symm.continuous).continuousOn.inv₀ ?_
  rintro _ ⟨x,hx,rfl⟩
  simpa using (j x hx).ne'

theorem integrable (s : Side D B) (c : ContDiff ℝ 1 T)
    (j : ∀ x ∈ closure D, 0 < (fderiv ℝ T x).det) (p γ : ℝ) :
    IntegrableOn (plasmaDensity B T p γ) (T '' D) := by
  have e := push_cont c (fun x hx => (j x hx).ne') s.cont
  have f : ContinuousOn (plasmaDensity B T p γ) (T '' closure D) :=
    (e.norm.pow 2).add (continuousOn_const.mul
      ((density_cont c j).rpow continuousOn_const (fun y hy => Or.inl (density_pos j y hy).ne')))
  exact (f.integrableOn_compact (s.cp.image T.continuous)).mono_set (image_mono subset_closure)

theorem mass (md : MeasurableSet D) (c : ContDiff ℝ 1 T)
    (j : ∀ x ∈ closure D, 0 < (fderiv ℝ T x).det) :
    (∫ y in T '' D, density T y) = volume.real D := by
  have d (x : Space) (_ : x ∈ D) :=
    (c.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt (s := D)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md d T.injective.injOn]
  have k : (∫ _ in D, (1:ℝ)) = volume.real D := by rw [setIntegral_const,smul_eq_mul,mul_one]
  refine Eq.trans (setIntegral_congr_fun md ?_) k
  intro x hx
  have h := j x (subset_closure hx)
  change |(fderiv ℝ T x).det| • density T (T x) = 1
  rw [density,T.symm_apply_apply,abs_of_pos h,smul_eq_mul,mul_inv_cancel₀ h.ne']

end Euler

namespace MaterialPath

/-- Both integrals over the physical volume are finite. Particle number is
unchanged by the slip and by the subsequent change of shape. -/
theorem physical (a : MaterialPath D T) (w : Chart W V Φ) (s : Side D B) (p γ : ℝ) :
    IntegrableOn (plasmaDensity B (T.trans Φ) p γ) (Φ '' D) ∧
    IntegrableOn (density (T.trans Φ)) (Φ '' D) ∧
    (∫ y in Φ '' D, density (T.trans Φ) y) = volume.real D := by
  have c : ContDiff ℝ 1 (T.trans Φ) := (w.smooth.of_le (by norm_num)).comp a.endpoint.1
  have j := a.moved_positive w
  rw [← a.moved]
  exact ⟨Euler.integrable s c j p γ,
    ((Euler.density_cont c j).integrableOn_compact
      (s.cp.image (T.trans Φ).continuous)).mono_set (image_mono subset_closure),
    Euler.mass s.md c j⟩

theorem refl (D : Set Space) : MaterialPath D (Homeomorph.refl _) := by
  refine ⟨fun _ => Homeomorph.refl _,rfl,rfl,contDiff_snd,?_,?_⟩
  · intro _ _
    exact image_id D
  · intro x _
    simp [Homeomorph.refl,ContinuousLinearMap.det]

end MaterialPath

theorem Chart.reference_change (w : Chart W V Φ) (s : Side D B) (p γ : ℝ) :
    excess D V B 0 (fun _ => 1) p γ =
      plasmaEnergy D B Φ p γ - plasmaEnergy D B (Homeomorph.refl _) p γ := by
  have xb : pushField (Homeomorph.refl Space) B = B := by
    funext x
    simp [pushField,Homeomorph.refl,ContinuousLinearMap.det]
  have d : density (Homeomorph.refl Space) = fun _ => 1 := by
    funext x
    simp [density,Homeomorph.refl,ContinuousLinearMap.det]
  have e := (MaterialPath.refl D).change w s p γ
  rw [xb,d,sub_self] at e
  exact e

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
