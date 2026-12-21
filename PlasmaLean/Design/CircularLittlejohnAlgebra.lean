/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularLineFlux
public import PlasmaLean.Theory.Contract.TrappedBirthBand

/-! # Littlejohn velocity solves the normalized Cartesian skew equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

namespace PhaseData

open PlasmaLean.Fields PlasmaLean.Kinetic.GCLittlejohn
open scoped RealInnerProductSpace

private theorem triple_cross (A b g w : Euclid3) :
    triple A (cross b g) w = ⟪A,g⟫*⟪b,w⟫ - ⟪b,A⟫*⟪g,w⟫ := by
  simp [triple,cross,cross_apply,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem normal_cross (b g : Euclid3) : ⟪b,cross b g⟫ = 0 := by
  simp [cross,cross_apply,PiLp.inner_apply,Fin.sum_univ_three]
  ring

private theorem triple_spatial (A b g w : Euclid3) (s ε d : ℝ) :
    triple A (d • (s • A + ε • cross b g)) w =
      d * ε * (⟪A,g⟫*⟪b,w⟫ - ⟪b,A⟫*⟪g,w⟫) := by
  rw [← triple_cross]
  simp only [triple,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

private theorem magnetic_add (B C v w : Euclid3) (ε s : ℝ) :
    triple (B + (s*ε) • C) v w = triple B v w + ε*(triple C v w*s) := by
  simp only [triple,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

private theorem velocity_equation {A b : Euclid3} (g w : Euclid3) (s ε t : ℝ)
    (hn : ⟪b,A⟫ ≠ 0) :
    let v := ⟪b,A⟫⁻¹ • (s • A + ε • cross b g)
    triple A v w + ε * (-⟪b,A⟫⁻¹ * ⟪A,g⟫ * ⟪b,w⟫ - t*⟪b,v⟫) =
      -ε * (⟪g,w⟫ + s*t) := by
  dsimp only
  rw [triple_spatial,real_inner_smul_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,normal_cross]
  field_simp
  ring

theorem littlejohn_algebra {B : Euclid3 → Euclid3} {y : Euclid3 × ℝ} {ε : ℝ}
    (_he : ε ≠ 0) (hn : BstarPar 1 ε⁻¹ B y.2 y.1 ≠ 0) (w : Euclid3 × ℝ) :
    let v := Contract.littlejohnVelocity B 1 ε⁻¹ 1 y
    triple (B y.1) v.1 w.1 + ε * (triple (curlb B y.1) v.1 w.1 * y.2 +
      v.2*⟪bhat B y.1,w.1⟫ - w.2*⟪bhat B y.1,v.1⟫) =
        -ε*(⟪gradAbsB B y.1,w.1⟫ + y.2*w.2) := by
  let v := Contract.littlejohnVelocity B 1 ε⁻¹ 1 y
  have eq : triple (Bstar 1 ε⁻¹ B y.2 y.1) v.1 w.1 =
      triple (B y.1) v.1 w.1 + ε*(triple (curlb B y.1) v.1 w.1*y.2) := by
    rw [Bstar,one_mul,div_inv_eq_mul,magnetic_add]
  have h := velocity_equation (gradAbsB B y.1) w.1 y.2 ε w.2
    (A := Bstar 1 ε⁻¹ B y.2 y.1) (b := bhat B y.1) hn
  have he : triple (Bstar 1 ε⁻¹ B y.2 y.1) v.1 w.1 +
      ε * (v.2*⟪bhat B y.1,w.1⟫ - w.2*⟪bhat B y.1,v.1⟫) =
      -ε*(⟪gradAbsB B y.1,w.1⟫ + y.2*w.2) := by
    simpa only [v,Contract.littlejohnVelocity,BstarPar,div_one,one_div,inv_inv,neg_mul,one_mul] using h
  rw [eq] at he
  dsimp only
  rw [← he]
  ring

end PhaseData
end PlasmaLean.Circular.Construction.Flow
