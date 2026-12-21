/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCoilDetection
public import PlasmaLean.Design.CircularMeridianControl

/-! # Normalizing the pressure pairing for a unit-current physical meridian -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology MeasureTheory Real Forms

variable {T X H Y : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The field response is paired before any assertion about its periods.
The potential v accounts for the exact boundary correction. -/
def SurfacePairing (r z : ℝ → ℝ → ℝ) (μ : ℝ) (L : X →L[ℝ] Y) (R : T →L[ℝ] Y) (m : Y) (ω : ℝ) : Prop :=
  ∀ ℓ : Y →L[ℝ] ℝ, (∀ y ∈ L.range, ℓ y = 0) →
    ∃ (w ρ g v : ℝ × ℝ → ℝ) (test : T),
      (g = 0 → ℓ = 0) ∧ (∀ z, w z = ρ z * g z) ∧ (∀ z, 0 < ρ z) ∧
      ContDiff ℝ 2 w ∧ (∀ x y, w (x+2*π,y) = w (x,y)) ∧ (∀ x y, w (x,y+2*π) = w (x,y)) ∧
      ContDiff ℝ 1 v ∧ (∀ x y, v (x+2*π,y) = v (x,y)) ∧ (∀ x y, v (x,y+2*π) = v (x,y)) ∧
      (let u := fun z => fderiv ℝ w z (ω,1)
       (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π, w (x,y) * fderiv ℝ u (x,y) (ω,1)) =
        ℓ (R test)) ∧
      (∫ x in (0:ℝ)..2*π, ∫ y in (0:ℝ)..2*π,
        w (x,y) * (torusForm (linkField μ 1) r z (x,y) (ω,1) + fderiv ℝ v (x,y) (ω,1))) = ℓ m


theorem normalize_link {r z : ℝ → ℝ → ℝ} {μ ω : ℝ} {L : X →L[ℝ] Y}
    {R : T →L[ℝ] Y} {m : Y}
    (tor : PeriodicC2Torus r z) (thin : Thin r z) (hp : 0 < μ)
    (data : SurfacePairing r z μ L R m ω) :
    PressurePairing L R m ω := by
  let a := axisPeriod (linkField μ 1)/(2*π)
  have ha : a ≠ 0 := div_ne_zero (link_axis_neg hp).ne two_pi_pos.ne'
  intro ℓ shape
  obtain ⟨w,ρ,g,v,t,nz,weight,pos,cw,pa,pu,cv,va,vu,test,pair⟩ := data ℓ shape
  obtain ⟨j,cj,ja,ju,form⟩ := normalized_link tor thin hp ω cv va vu
  refine ⟨a • w,ρ,a • g,j,(a*a) • t,
    fun e => nz ((smul_eq_zero.mp e).resolve_left ha),?_,pos,
    cw.const_smul a,?_,?_,cj,ja,ju,?_,?_⟩
  · intro p
    simp only [Pi.smul_apply,smul_eq_mul,weight]
    ring
  · intros; simp [pa]
  · intros; simp [pu]
  · let u := fun z => fderiv ℝ w z (ω,1)
    have du : Differentiable ℝ u :=
      ((cw.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
        contDiff_const).differentiable one_ne_zero
    have e : (fun p => fderiv ℝ (a • w) p (ω,1)) = a • u := by
      funext p
      rw [fderiv_const_smul (cw.differentiable (by norm_num) p)]
      rfl
    dsimp only
    rw [e,map_smul,map_smul,smul_eq_mul,← test]
    simp_rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [fderiv_const_smul (du (x,y))]
    simp only [smul_apply,Pi.smul_apply,smul_eq_mul,u]
    ring
  · rw [← pair]
    apply intervalIntegral.integral_congr
    intro x _
    apply intervalIntegral.integral_congr
    intro y _
    dsimp only
    rw [form,Pi.smul_apply,smul_eq_mul]
    unfold a
    ring

end PlasmaLean.Circular.CoilControl
