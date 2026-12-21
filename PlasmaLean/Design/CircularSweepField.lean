/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSixOrdered

/-! # Field tori swept by arbitrary angular velocities -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist

open Set Filter Topology Fields Real Vacuum Axis Design.RationalStellarator


private theorem components (B : Euclid3) (t : ℝ) :
    B = angular t B • tangent t + Axis.radial t B • circle t + B 2 • coordVec 2 := by
  ext i
  fin_cases i <;> simp [angular,Axis.radial,circle,tangent,coordVec]
  · linear_combination -(B 0) * Real.sin_sq_add_cos_sq t
  · linear_combination -(B 1) * Real.sin_sq_add_cos_sq t

theorem sweep_parallel {F : Space → Space} {t : ℝ} {z : Plane} (ha : 0 < angular t (F (point (t,z)))) :
    (1+z.1) • tangent t + (speedOf F t z).1 • circle t +
      (speedOf F t z).2 • coordVec 2 = ((1+z.1)/angular t (F (point (t,z)))) • F (point (t,z)) := by
  let B := F (point (t,z))
  change (1+z.1) • tangent t + ((1+z.1)*Axis.radial t B / angular t B) • circle t +
    ((1+z.1)*B 2 / angular t B) • coordVec 2 = ((1+z.1)/angular t B) • B
  have hn : angular t B ≠ 0 := ha.ne'
  calc
    _ = ((1+z.1)/angular t B) •
        (angular t B • tangent t + Axis.radial t B • circle t + B 2 • coordVec 2) := by
      rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,div_mul_cancel₀ _ hn,
        div_mul_eq_mul_div,div_mul_eq_mul_div]
    _ = _ := by rw [← components]

theorem sweep_field {B : Space → Space} {L ι : ℝ} {Y : ℝ → ℝ → Plane} (hL : 0 < L)
    (cy : Continuous (Function.uncurry Y))
    (px : ∀ x φ, Y (x+2*π) φ = Y x φ)
    (py : ∀ x φ, Y x (φ+2*π) = Y x φ)
    (pr : ∀ x φ, 0 < 1+(Y x φ).1)
    (ha : ∀ x φ, 0 < angular φ (B (point (φ,Y x φ))))
    (dy : ∀ x φ, HasDerivAt (fun t => Y (x+t*ι) (φ+t)) (speedOf B φ (Y x φ)) 0) :
    Contract.FieldTorus (L • B) (fun x φ => 1+(Y x φ).1)
      (fun x φ => (Y x φ).2) ι := by
  refine ⟨continuous_const.add cy.fst,cy.snd,pr,?_,?_,?_,?_,?_⟩
  · intro x φ; rw [px]
  · intro x φ; rw [px]
  · intro x φ; rw [py]
  · intro x φ; rw [py]
  intro x φ
  let V := fun t => Y (x+t*ι) (φ+t)
  have e : V 0 = Y x φ := by simp [V]
  have d : HasDerivAt V (speedOf B φ (Y x φ)) 0 := dy x φ
  have dx : HasDerivAt (fun t => (V t).1) (speedOf B φ (Y x φ)).1 0 := d.fst
  have dz : HasDerivAt (fun t => (V t).2) (speedOf B φ (Y x φ)).2 0 := d.snd
  have dc : HasDerivAt (fun t => circle (φ+t)) (tangent φ) 0 := by
    simpa only [add_zero,one_smul] using!
      (circle_deriv (φ+0)).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_add φ)
  have D := (((dx.const_add 1).fun_smul dc).fun_add (dz.smul_const (coordVec 2)))
  have da : HasDerivAt (fun t => position (φ+t) (V t).1 (V t).2)
      ((1+(Y x φ).1) • tangent φ + (speedOf B φ (Y x φ)).1 • circle φ +
        (speedOf B φ (Y x φ)).2 • coordVec 2) 0 := by
    simpa only [e,add_zero] using! D
  rw [sweep_parallel (ha x φ)] at da
  refine ⟨((1+(Y x φ).1)/angular φ (B (point (φ,Y x φ))))/L,?_⟩
  simp_rw [cyl_position,Pi.smul_apply,smul_smul,div_mul_cancel₀ _ hL.ne']
  exact da

end PlasmaLean.Circular.Construction.Flow.Persist
