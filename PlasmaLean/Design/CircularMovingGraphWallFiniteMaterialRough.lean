/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialTransport

/-! # Integrability of virtual work with square-integrable magnetic fields -/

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

namespace Material

variable {R : ℝ → Space ≃ₜ Space} {D : Set Space} {B : Space → Space}
    {t γ : ℝ}

theorem first_integrable (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (m : MemLp B 2 (volume.restrict D)) {P : Space → ℝ} (p : ContinuousOn P (closure D))
    {U : Space → Space} (u : ∀ x ∈ closure D, ContDiffAt ℝ 1 U x) :
    IntegrableOn (fun x => first U B (P x) x) D := by
  have a : ContinuousOn (fderiv ℝ U) (closure D) :=
    fun x hx => ((u x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt
  have q : ContinuousOn (fieldDiv U) (closure D) := by
    unfold fieldDiv
    simp only [← trace_eq_div]
    exact (TauCeti.traceCLM ℝ Space).continuous.comp_continuousOn a
  have k := pair_int (matrix_mem cp md a m) m
  have b : IntegrableOn (fun x => total B (P x) x) D :=
    ((pair_int m m).div_const 2).add ((p.integrableOn_compact cp).mono_set subset_closure)
  refine IntegrableOn.congr_fun (k.sub (bounded_weight cp md q b)) ?_ md
  intro x _
  simp only [Pi.sub_apply,first,mul_comm]

variable (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ x ∈ closure D, 0 < J R t x)
include c j

theorem density_regular :
    ContinuousOn (density (R t)) (closure ((R t) '' D)) ∧
      ∀ y ∈ closure ((R t) '' D), 0 < density (R t) y := by
  have b : Continuous (J R t) := (smooth_J c).continuous.comp
    (continuous_const.prodMk continuous_id)
  have q : ∀ y ∈ closure ((R t) '' D), 0 < J R t ((R t).symm y) := by
    rw [← (R t).image_closure,(R t).image_eq_preimage_symm]
    exact fun _ hy => j _ hy
  exact ⟨(b.comp (R t).symm.continuous).continuousOn.inv₀
    (fun y hy => (q y hy).ne'),fun y hy => inv_pos.mpr (q y hy)⟩

theorem spatial_integrable (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (m : MemLp B 2 (volume.restrict D)) (μ p ρ γ : ℝ)
    {U : Space → Space} (u : ∀ y ∈ closure ((R t) '' D), ContDiffAt ℝ 1 U y) :
    IntegrableOn (spatialWork B R μ p ρ γ t U) ((R t) '' D) := by
  have k : IsCompact (closure ((R t) '' D)) := by
    rw [← (R t).image_closure]
    exact cp.image (R t).continuous
  have d : MeasurableSet ((R t) '' D) :=
    ((R t).toMeasurableEquiv.measurableSet_image).mpr md
  obtain ⟨a,b⟩ := density_regular c j
  have g : ContinuousOn (fun y => μ*p*(density (R t) y)^γ) (closure ((R t) '' D)) :=
    continuousOn_const.mul (a.rpow_const fun y hy => Or.inl (b _ hy).ne')
  have cu : ContinuousOn U (closure ((R t) '' D)) :=
    fun y hy => (u y hy).continuousAt.continuousWithinAt
  have z : Continuous (spatialAcceleration R t) :=
    ((continuous_acceleration c).comp (continuous_const.prodMk continuous_id)).comp
      (R t).symm.continuous
  have v : ContinuousOn (fun y => μ*ρ*density (R t) y * ⟪U y,spatialAcceleration R t y⟫)
      (closure ((R t) '' D)) :=
    (continuousOn_const.mul a).mul (cu.inner z.continuousOn)
  exact (first_integrable k d (push_mem c cp md j m) g u).add
    ((v.integrableOn_compact k).mono_set subset_closure)

theorem virtual_regular {W : Space → Space} (w : ∀ x ∈ closure D, ContDiffAt ℝ 1 W x) :
    ∀ y ∈ closure ((R t) '' D), ContDiffAt ℝ 1 (W ∘ (R t).symm) y := by
  rw [← (R t).image_closure]
  rintro _ ⟨x,hx,rfl⟩
  exact ContDiffAt.comp _ (by simpa using w x hx)
    ((smooth_inverse c (j x hx)).of_le (by norm_num))

theorem piola_integrable (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (m : MemLp B 2 (volume.restrict D)) (μ p ρ γ : ℝ)
    {W : Space → Space} (w : ∀ x ∈ closure D, ContDiffAt ℝ 1 W x) :
    IntegrableOn (piolaWork B R μ p ρ γ t W) D := by
  have ct : ContDiff ℝ 2 (R t) := c.comp (contDiff_const.prodMk contDiff_id)
  have d (x : Space) (_ : x ∈ D) :=
    (ct.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  have q := spatial_integrable c j cp md m μ p ρ γ (virtual_regular c j w)
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume md d
    (R t).injective.injOn] at q
  exact q.congr_fun (fun x hx => (piola_spatial_point c (j x (subset_closure hx))
    B μ p ρ γ ((w x (subset_closure hx)).differentiableAt one_ne_zero)).symm) md

theorem power_rough_integrable (cp : IsCompact (closure D)) (md : MeasurableSet D)
    (m : MemLp B 2 (volume.restrict D)) (μ p ρ γ : ℝ) :
    IntegrableOn (powerAt B R μ p ρ γ t) D := by
  have v : ContDiff ℝ 1 (velocity R t) :=
    (smooth_velocity c).comp (contDiff_const.prodMk contDiff_id)
  exact (piola_integrable c j cp md m μ p ρ γ (fun _ _ => v.contDiffAt)).congr_fun
    (fun _ hx => (power_piola_point c (j _ (subset_closure hx)) B μ p ρ γ).symm) md

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
