/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallMomentCost

/-! # Quadratic scaling of the minimum at fixed moments -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

variable {D : Set Space} {B V : Space → Space} {e : ℝ}

theorem Moments.scale (m : Moments D B V) (s : ℝ) :
    Moments D (s • B) (s • V) := by
  intro F hf
  simp only [Pi.smul_apply,real_inner_smul_left,integral_const_mul,m F hf]

theorem square_scale (D : Set Space) (V : Space → Space) (s : ℝ) :
    (∫ x in D, ‖(s • V) x‖^2) = s^2 * ∫ x in D, ‖V x‖^2 := by
  simp only [Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,integral_const_mul]

theorem MomentCost.scale (m : MomentCost D B e) {s : ℝ} (ns : s ≠ 0) :
    MomentCost D (s • B) (s^2 * e) := by
  obtain ⟨W,mw,mo,rfl⟩ := m.1
  refine ⟨⟨s • W,mw.const_smul s,mo.scale s,(square_scale D W s).symm⟩,?_⟩
  intro V mv h
  have t := h.scale s⁻¹
  rw [inv_smul_smul₀ ns] at t
  have a := m.2 _ (mv.const_smul s⁻¹) t
  rw [square_scale,inv_pow,← div_eq_inv_mul] at a
  rw [mul_comm]
  exact (le_div_iff₀ (sq_pos_of_ne_zero ns)).mp a

end Persist

end PlasmaLean.Circular.Construction.Flow
