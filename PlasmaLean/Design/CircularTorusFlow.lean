/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWidthConstruction
public import PlasmaLean.Theory.Contract.StellaratorContract

/-! # Straight angular flow yields a field torus in cylindrical coordinates -/

public section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

theorem cyl_position (φ : ℝ) (z : Plane) :
    Contract.cylPoint (1+z.1) φ z.2 = position φ z.1 z.2 := by
  ext i
  fin_cases i <;> simp [Contract.cylPoint,position,circle,coordVec]

theorem field_torus {p : Poly} {L ι : ℝ} {Y : ℝ → ℝ → Plane} (hL : 0 < L)
    (cy : Continuous (Function.uncurry Y))
    (px : ∀ x φ, Y (x+2*π) φ = Y x φ)
    (py : ∀ x φ, Y x (φ+2*π) = Y x φ)
    (pr : ∀ x φ, 0 < 1+(Y x φ).1)
    (ha : ∀ x φ, 0 < angular φ (field p (φ,Y x φ)))
    (dy : ∀ x φ, HasDerivAt (fun t => Y (x+t*ι) (φ+t)) (speed p φ (Y x φ)) 0) :
    Contract.FieldTorus (L • target p) (fun x φ => 1+(Y x φ).1)
      (fun x φ => (Y x φ).2) ι := by
  refine ⟨continuous_const.add cy.fst,cy.snd,pr,?_,?_,?_,?_,?_⟩
  · intro x φ; rw [px]
  · intro x φ; rw [px]
  · intro x φ; rw [py]
  · intro x φ; rw [py]
  intro x φ
  let V := fun t => Y (x+t*ι) (φ+t)
  have e : V 0 = Y x φ := by simp [V]
  have d : HasDerivAt V (speed p φ (Y x φ)) 0 := dy x φ
  have dx : HasDerivAt (fun t => (V t).1) (speed p φ (Y x φ)).1 0 := d.fst
  have dz : HasDerivAt (fun t => (V t).2) (speed p φ (Y x φ)).2 0 := d.snd
  have dc : HasDerivAt (fun t => circle (φ+t)) (tangent φ) 0 := by
    simpa only [add_zero,one_smul] using!
      (circle_deriv (φ+0)).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_add φ)
  have D := (((dx.const_add 1).fun_smul dc).fun_add (dz.smul_const (coordVec 2)))
  have da : HasDerivAt (fun t => position (φ+t) (V t).1 (V t).2) (arc p (φ,Y x φ)) 0 := by
    simpa only [e,add_zero] using! D
  rw [PhaseData.arc_parallel (ha x φ)] at da
  refine ⟨((1+(Y x φ).1)/angular φ (field p (φ,Y x φ)))/L,?_⟩
  simp_rw [cyl_position,Pi.smul_apply,smul_smul,div_mul_cancel₀ _ hL.ne']
  exact da

end PlasmaLean.Circular.Construction.Flow
