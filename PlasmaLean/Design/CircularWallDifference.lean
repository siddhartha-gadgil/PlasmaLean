/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallDifferenceDefs

/-! # The triangular equations for differences of exact translated curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.RotationSeries
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory



theorem translated_difference {P : Angles → Angles} {X Y : ℂ → Angles} {a b : Angles}
    {Ω w : ℝ} {f₀ g₀ T : ℂ → ℂ}
    (frame : FrameStep (fun x => P x+a) X (moving X (fun _ => 1)) (jac P X) f₀ g₀ T Ω w 0)
    (reg : ∀ z : ℂ, |z.im| < w → (deriv X z).1 ≠ 0)
    {z : ℂ} (hz : |z.im| < w)
    (ex : P (X z)+a = X (z+Ω)) (ey : P (Y z)+b = Y (z+Ω)) :
    (deltaFrame X Y (z+Ω)).2 - (deltaFrame X Y z).2 =
      (deltaForce P X Y Ω z).2 + (b-a).2*(deriv X (z+Ω)).1 + (b-a).1*(-(deriv X (z+Ω)).2) ∧
    (deltaFrame X Y (z+Ω)).1 - (deltaFrame X Y z).1 =
      (deltaForce P X Y Ω z).1 + T z*(deltaFrame X Y z).2 + (b-a).1*(deriv X (z+Ω)).1⁻¹ := by
  let A := moving X (fun _ => 1) z
  let u := deriv X (z+Ω)
  let B := basis u 1
  let C := deltaFrame X Y z
  let D := deltaForce P X Y Ω z
  have nz : u.1 ≠ 0 := reg _ (by simpa using hz)
  have inj : Function.Injective B := by
    apply (LinearMap.injective_iff_surjective (f := B.toLinearMap)).mpr
    exact fun y => ⟨components u 1 y,basis_components nz one_ne_zero y⟩
  have f : jac P X z (A (1,0)) = B (1,0) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (frame.first z hz))
  have g : jac P X z (A (0,1)) = B (T z,1) :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (frame.second z hz))
  have act : jac P X z (Y z-X z) = B (C.1+T z*C.2,C.2) := by
    have ec : A C = Y z-X z := basis_components (reg z hz) one_ne_zero _
    have split : C = C.1 • ((1,0):Angles) + C.2 • ((0,1):Angles) := by ext1 <;> simp
    rw [← ec]
    calc
      _ = jac P X z (A (C.1 • ((1,0):Angles) + C.2 • ((0,1):Angles))) :=
        congrArg (fun v => jac P X z (A v)) split
      _ = _ := by
        rw [map_add,map_smul,map_smul,map_add,map_smul,map_smul,f,g,
          ← map_smul,← map_smul,← map_add]
        congr 1
        ext1 <;> simp [mul_comm]
  have ev : B (deltaFrame X Y (z+Ω)) = Y (z+Ω)-X (z+Ω) :=
    basis_components nz one_ne_zero _
  have ed : B D = P (Y z)-(P (X z)+jac P X z (Y z-X z)) :=
    basis_components nz one_ne_zero _
  have eq : deltaFrame X Y (z+Ω) = D + (C.1+T z*C.2,C.2) +
      ((b-a).1*u.1⁻¹,(b-a).2*u.1+(b-a).1*(-u.2)) := by
    apply inj
    rw [map_add,map_add,ev,ed,← act,← ex,← ey]
    have col : B ((b-a).1*u.1⁻¹,(b-a).2*u.1+(b-a).1*(-u.2)) = b-a :=
      translation_column nz _ _
    rw [col]
    abel
  rw [eq]
  change (D.2+C.2+((b-a).2*u.1+(b-a).1*(-u.2))) - C.2 =
      D.2+(b-a).2*u.1+(b-a).1*(-u.2) ∧
    (D.1+(C.1+T z*C.2)+(b-a).1*u.1⁻¹) - C.1 = D.1+T z*C.2+(b-a).1*u.1⁻¹
  constructor <;> ring

end PlasmaLean.Circular.Construction.Flow.RotationSeries
