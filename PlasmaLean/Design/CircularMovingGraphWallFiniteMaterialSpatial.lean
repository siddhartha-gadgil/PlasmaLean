/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialPiola

/-! # Spatial virtual work and exact transformation of the stress integral -/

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

/-- Eulerian stress work against a virtual velocity U, with the material
acceleration expressed at the current position. -/
def spatialWork (B : Space → Space) (R : ℝ → Space ≃ₜ Space) (μ p ρ γ t : ℝ)
    (U : Space → Space) (y : Space) :=
  first U (pushField (R t) B) (μ*p*(density (R t) y)^γ) y +
    μ*ρ*density (R t) y*⟪U y,spatialAcceleration R t y⟫

theorem spatial_contraction (B : Space → Space) (R : ℝ → Space ≃ₜ Space)
    (μ p ρ γ t : ℝ) (U : Space → Space) (y : Space) :
    spatialWork B R μ p ρ γ t U y =
      contract (stressAt B R μ p γ t y) (fderiv ℝ U y) +
      μ*ρ*density (R t) y*⟪U y,spatialAcceleration R t y⟫ := by
  rw [spatialWork,stressAt,contract_first]

theorem piola_spatial_point (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    {x : Space} (j : 0 < J R t x) (B : Space → Space) (μ p ρ γ : ℝ)
    {W : Space → Space} (dw : DifferentiableAt ℝ W x) :
    piolaWork B R μ p ρ γ t W x = |(fderiv ℝ (R t) x).det| •
      spatialWork B R μ p ρ γ t (W ∘ (R t).symm) (R t x) := by
  have di := inverse_gradient c j
  have w : DifferentiableAt ℝ W ((R t).symm (R t x)) := by simpa using dw
  rw [piolaWork,piolaAt,contract_piola,spatial_contraction,
    fderiv_comp _ w di.differentiableAt,di.fderiv,Function.comp_apply,spatialAcceleration,
    Function.comp_apply,density,(R t).symm_apply_apply,smul_eq_mul,
    abs_of_pos (show 0 < (fderiv ℝ (R t) x).det from j)]
  have n : (fderiv ℝ (R t) x).det ≠ 0 := j.ne'
  change (fderiv ℝ (R t) x).det * _ + _ = _
  field_simp

theorem piola_spatial (md : MeasurableSet D)
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ x ∈ closure D, 0 < J R t x) (B : Space → Space) (μ p ρ γ : ℝ)
    {W : Space → Space} (dw : ∀ x ∈ D, DifferentiableAt ℝ W x) :
    (∫ x in D, piolaWork B R μ p ρ γ t W x) =
      ∫ y in (R t) '' D, spatialWork B R μ p ρ γ t (W ∘ (R t).symm) y := by
  have ct : ContDiff ℝ 2 (R t) := c.comp (contDiff_const.prodMk contDiff_id)
  have d (x : Space) (_ : x ∈ D) :=
    (ct.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt (s := D)
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume md d (R t).injective.injOn]
  exact setIntegral_congr_fun md fun x hx =>
    piola_spatial_point c (j _ (subset_closure hx)) B μ p ρ γ (dw _ hx)

theorem power_spatial (md : MeasurableSet D)
    (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
    (j : ∀ x ∈ closure D, 0 < J R t x) (B : Space → Space) (μ p ρ γ : ℝ) :
    power D B R μ p ρ γ t =
      ∫ y in (R t) '' D, spatialWork B R μ p ρ γ t (spatialVelocity R t) y := by
  have v : ContDiff ℝ 1 (velocity R t) :=
    (smooth_velocity c).comp (contDiff_const.prodMk contDiff_id)
  exact (power_piola md c j B μ p ρ γ).trans
    (piola_spatial md c j B μ p ρ γ (fun x _ => v.differentiable one_ne_zero x))

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
