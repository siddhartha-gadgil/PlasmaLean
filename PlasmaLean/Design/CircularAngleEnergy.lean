/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularScaledConstruction
public import PlasmaLean.Design.CircularAngleLipschitz
public import PlasmaLean.Design.CircularAngleAverage

/-! # Longitudinal component of the scaled pressure correction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Metric
open scoped RealInnerProductSpace

theorem angle_energy {V B : Space} {D u : ℝ} (pu : 0 < u)
    (close : ‖V - B‖ ≤ u^2*D) (jump : ‖V‖^2 = ‖B‖^2 + 2*u^3) :
    |⟪(u^2)⁻¹ • (V-B), B⟫| ≤ u + u^2*D^2/2 := by
  have eq : ⟪V-B,B⟫ = u^3 - ‖V-B‖^2/2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real]
    linarith
  rw [real_inner_smul_left,eq,abs_mul,abs_of_pos (by positivity : 0 < (u^2)⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < u^2)]
  have bd := pow_le_pow_left₀ (norm_nonneg _) close 2
  rw [abs_le]
  constructor <;> linarith [sq_nonneg ‖V-B‖,show 0 < u^3 by positivity,
    show 0 ≤ u^4 * D^2 by positivity]

theorem angle_scale {K : Map3} {B V : Space → Space} {u D : ℝ}
    (pu : 0 < u) (db : ∀ z, DifferentiableAt ℝ B (K z))
    (dv : ∀ z, DifferentiableAt ℝ V (K z))
    (bd : ∀ z, ‖V (K z)-B (K z)‖ ≤ u^2*D ∧
      ‖fderiv ℝ V (K z) - fderiv ℝ B (K z)‖ ≤ u^2*D) :
    let Y := (u^2)⁻¹ • (V-B)
    (∀ z, DifferentiableAt ℝ Y (K z)) ∧ (∀ z, ‖Y (K z)‖ ≤ D) ∧
      ∀ z, ‖fderiv ℝ Y (K z)‖ ≤ D := by
  intro Y
  refine ⟨fun z => ((dv z).sub (db z)).const_smul _,?_,?_⟩
  · intro z
    simp only [Y,Pi.smul_apply,Pi.sub_apply,norm_smul,Real.norm_eq_abs,abs_of_pos
      (by positivity : 0 < (u^2)⁻¹)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < u^2)).mpr (bd z).1
  · intro z
    unfold Y
    rw [fderiv_const_smul ((dv z).sub (db z)),fderiv_sub (dv z) (db z),norm_smul,
      Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (u^2)⁻¹)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < u^2)).mpr (bd z).2

end PlasmaLean.Circular.Construction.Flow
