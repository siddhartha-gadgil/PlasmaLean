/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallThinEnergy

/-! # One-dimensional Parseval identity in the positive phase convention -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow

open Set Fields Real
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist

open Metric MeasureTheory Filter Topology

theorem parseval_one {f : ℝ → ℂ} (cf : Continuous f) :
    HasSum (fun k : ℤ => ‖((2*(Real.pi:ℂ))⁻¹) *
      (∫ x in (0:ℝ)..2*Real.pi, f x * Complex.exp (Complex.I*k*x))‖^2)
      ((2*Real.pi)⁻¹ * ∫ x in (0:ℝ)..2*Real.pi, ‖f x‖^2) := by
  have h := AddCircle.hasSum_sq_fourierCoeffOn two_pi_pos
    ((memLp_two_iff_integrable_sq_norm cf.aestronglyMeasurable).2 (cf.norm.pow 2).integrableOn_Ioc)
  simp only [sub_zero,smul_eq_mul] at h
  have e (k : ℤ) : AddCircle.fourierCoeffOn two_pi_pos f (-k) =
      ((2*(Real.pi:ℂ))⁻¹) * (∫ x in (0:ℝ)..2*Real.pi, f x * Complex.exp (Complex.I*k*x)) := by
    rw [AddCircle.fourierCoeffOn_eq_integral,sub_zero,neg_neg,Complex.real_smul]
    simp only [Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_ofNat,one_div]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    simp only [mode_apply,smul_eq_mul]
    exact mul_comm _ _
  simpa only [Function.comp_def,Equiv.neg_apply,e] using ((Equiv.neg ℤ).hasSum_iff.mpr h)

end Persist

end PlasmaLean.Circular.Construction.Flow
