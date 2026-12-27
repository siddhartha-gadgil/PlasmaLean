/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphInteriorCurrent

/-! # Spatial dilation of embedded current-free invariant tori -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist
open scoped RealInnerProductSpace

variable {L μ ι κ φ ψ : ℝ} {B : Space → Space} {R z S w : ℝ → ℝ → ℝ}

theorem cylPoint_dilate (L r θ y : ℝ) :
    cylPoint (L*r) θ (L*y) = L • cylPoint r θ y := by
  ext k
  fin_cases k <;> simp [cylPoint,mul_assoc]

theorem torusMap_dilate (L : ℝ) (R z : ℝ → ℝ → ℝ) :
    torusMap (L • R) (L • z) = fun q => L • torusMap R z q := by
  funext q
  exact cylPoint_dilate L (R q.1 q.2) q.2 (z q.1 q.2)

theorem range_dilate (L : ℝ) (R z : ℝ → ℝ → ℝ) :
    range (torusMap (L • R) (L • z)) = (fun x : Space => L • x) '' range (torusMap R z) := by
  rw [torusMap_dilate,← range_comp]
  rfl

theorem embedded_dilate (h : EmbeddedTorus R z) (pL : 0 < L) :
    EmbeddedTorus (L • R) (L • z) := by
  refine ⟨⟨contDiff_const.mul h.contDiff_R,contDiff_const.mul h.contDiff_z,
    fun x y => congrArg (L * ·) (h.per_θ_R x y),fun x y => congrArg (L * ·) (h.per_θ_z x y),
    fun x y => congrArg (L * ·) (h.per_φ_R x y),fun x y => congrArg (L * ·) (h.per_φ_z x y)⟩,?_,?_⟩
  · intro x y he
    rw [torusMap_dilate] at he
    exact h.injective x y (smul_right_injective _ pL.ne' he)
  · intro x y w he
    have d := h.toPeriodicC2Torus.contDiff_torusMap.differentiable (by norm_num) x
    rw [torusMap_dilate] at he
    change fderiv ℝ (L • torusMap R z) x y = fderiv ℝ (L • torusMap R z) x w at he
    rw [fderiv_const_smul d] at he
    change L • fderiv ℝ (torusMap R z) x y = L • fderiv ℝ (torusMap R z) x w at he
    exact h.immersion x (smul_right_injective _ pL.ne' he)

theorem field_dilate (h : FieldTorus B R z ι) (pL : 0 < L) :
    FieldTorus (fun x => B (L⁻¹ • x)) (L • R) (L • z) ι := by
  refine ⟨continuous_const.mul h.continuous_R,continuous_const.mul h.continuous_z,
    fun x y => mul_pos pL (h.R_pos x y),
    fun x y => congrArg (L * ·) (h.per_θ_R x y),fun x y => congrArg (L * ·) (h.per_θ_z x y),
    fun x y => congrArg (L * ·) (h.per_φ_R x y),fun x y => congrArg (L * ·) (h.per_φ_z x y),?_⟩
  intro x y
  obtain ⟨c,hc⟩ := h.flow x y
  refine ⟨L*c,?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,cylPoint_dilate,inv_smul_smul₀ pL.ne',mul_smul]
  exact hc.const_smul L

theorem iota_dilate (h : IotaOnTorus B R z ι) (pL : 0 < L) :
    IotaOnTorus (fun x => B (L⁻¹ • x)) (L • R) (L • z) ι := by
  obtain ⟨t,r,y,Θ,a⟩ := h
  refine ⟨field_dilate t pL,L • r,L • y,Θ,continuous_const.mul a.continuous_R₀,
    continuous_const.mul a.continuous_z₀,fun x => congrArg (L * ·) (a.per_R₀ x),
    fun x => congrArg (L * ·) (a.per_z₀ x),a.continuous,?_,a.wind_θ,a.wind_φ⟩
  intro x u
  obtain ⟨d,pd,ex,ey⟩ := a.polar x u
  exact ⟨L*d,mul_pos pL pd,by simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,ex,mul_assoc],
    by simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,ey,mul_assoc]⟩

/-- Ampère current acquires one factor of length under spatial dilation
without changing magnetic amplitude. -/
theorem loopCurrent_dilate (pL : 0 < L) (c : ContDiff ℝ 1 (fun t => R t φ))
    (d : ContDiff ℝ 1 (fun t => z t φ)) (μ : ℝ) (B : Space → Space) :
    loopCurrent μ (fun x => B (L⁻¹ • x)) (L • R) (L • z) φ =
      L * loopCurrent μ B R z φ := by
  have e : poloidalLoop (L • R) (L • z) φ = fun t => L • poloidalLoop R z φ t := by
    funext t
    exact cylPoint_dilate _ _ _ _
  have f := (contDiff_poloidalLoop c d).differentiable one_ne_zero
  have de (t) : deriv (fun t => L • poloidalLoop R z φ t) t = L • deriv (poloidalLoop R z φ) t :=
    deriv_const_smul L (f t)
  simp only [loopCurrent,poloidalCirculation,lineIntegral,e,inv_smul_smul₀ pL.ne',
    de,real_inner_smul_right,intervalIntegral.integral_const_mul,
    mul_div_assoc]


def dilatedSurface (L : ℝ) (s : SurfaceData) : SurfaceData :=
  ⟨L • s.R,L • s.z,s.iota,s.φ₀⟩

/-- Spatial dilation preserves the transform threshold on an arbitrary family
of embedded surfaces. The allowed current scales linearly with length. -/
theorem dilate_family {U : Set SurfaceData} {I m : ℝ}
    (h : EmbeddedCurrentFreeTransform μ B U I m) (pL : 0 < L) :
    EmbeddedCurrentFreeTransform μ (fun x => B (L⁻¹ • x)) (dilatedSurface L '' U) (L*I) m := by
  refine ⟨⟨h.mu0_pos,h.nonempty.image _,h.iotaMin_pos,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact iota_dilate (h.torus s hs) pL
  · rintro _ ⟨s,hs,rfl⟩
    exact contDiff_const.mul (h.loop_R s hs)
  · rintro _ ⟨s,hs,rfl⟩
    exact contDiff_const.mul (h.loop_z s hs)
  · rintro _ ⟨s,hs,rfl⟩ t
    apply ContinuousAt.comp (f := fun x : Space => L⁻¹ • x)
    · rw [show (dilatedSurface L s).loop t = L • s.loop t from
        cylPoint_dilate L (s.R t s.φ₀) s.φ₀ (s.z t s.φ₀),inv_smul_smul₀ pL.ne']
      exact h.field_continuous s hs t
    · fun_prop
  · rintro _ ⟨s,hs,rfl⟩
    change |loopCurrent μ _ (L • s.R) (L • s.z) s.φ₀| ≤ _
    rw [loopCurrent_dilate pL (h.loop_R s hs) (h.loop_z s hs),abs_mul,abs_of_pos pL]
    exact mul_le_mul_of_nonneg_left (h.current_le s hs) pL.le
  · rintro _ ⟨s,hs,rfl⟩
    exact h.iota_ge s hs
  · rintro _ ⟨s,hs,rfl⟩
    exact embedded_dilate (h.embedded s hs) pL

/-- The two interior surfaces retain embedded current-free transform at every
positive spatial scale. -/
theorem dilate_transform
    (h : EmbeddedCurrentFreeTransform μ B {⟨R,z,ι,φ⟩,⟨S,w,κ,ψ⟩} 0 (1/3)) (pL : 0 < L) :
    EmbeddedCurrentFreeTransform μ (fun x => B (L⁻¹ • x))
      {⟨L • R,L • z,ι,φ⟩,⟨L • S,L • w,κ,ψ⟩} 0 (1/3) := by
  have u := dilate_family h pL
  rw [image_insert_eq,image_singleton,mul_zero] at u
  exact u

end Persist
end PlasmaLean.Circular.Construction.Flow
