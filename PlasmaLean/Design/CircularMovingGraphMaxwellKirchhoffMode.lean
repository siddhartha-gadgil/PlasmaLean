/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSinc
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The odd Maxwell propagator -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

theorem cube (ξ : Space) (v : Fiber) :
    symbol ξ (symbol ξ (symbol ξ v)) = (-(freq ξ ^2)) • symbol ξ v := by
  have r : ‖ξ‖^2 = (ξ 0)^2+(ξ 1)^2+(ξ 2)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ,add_assoc]
  let a := 2*(π:ℂ)*Complex.I
  change a • block ξ (a • block ξ (a • block ξ v)) = _ • (a • block ξ v)
  rw [← Complex.coe_smul]
  unfold freq
  rw [mul_pow,r]
  push_cast
  ext i
  fin_cases i <;> simp [a,block] <;> ring_nf <;> simp <;> ring


theorem explicit {ξ : Space} (h : ξ ≠ 0) (v : Fiber) (t : ℝ) :
    mode ξ t v = v + sine ξ t • symbol ξ v +
      ((1 - Real.cos (freq ξ * t)) / freq ξ ^ 2) • symbol ξ (symbol ξ v) := by
  let f (r : ℝ) := v + sine ξ r • symbol ξ v +
    ((1 - Real.cos (freq ξ * r)) / freq ξ ^ 2) • symbol ξ (symbol ξ v)
  have p := (nonzero h).ne'
  have d (r : ℝ) : HasDerivAt f (symbol ξ (f r)) r := by
    have a : HasDerivAt (fun s : ℝ => freq ξ * s) (freq ξ) r := by
      simpa using (hasDerivAt_id' r).const_mul (freq ξ)
    have b := ((hasDerivAt_const r v).add
      ((a.sin.div_const (freq ξ)).smul_const (symbol ξ v))).add
        (((a.cos.const_sub 1).div_const (freq ξ ^ 2)).smul_const (symbol ξ (symbol ξ v)))
    convert b using 1
    · rfl
    unfold f sine
    rw [map_add,map_add,(symbol ξ).map_smul_of_tower,(symbol ξ).map_smul_of_tower,cube,smul_smul]
    rw [show (1 - Real.cos (freq ξ * r)) / freq ξ ^ 2 * -(freq ξ ^2) = Real.cos (freq ξ * r)-1 by field_simp; ring,
      show -(-Real.sin (freq ξ * r) * freq ξ) / freq ξ ^ 2 = Real.sin (freq ξ * r)/freq ξ by field_simp,
      mul_div_cancel_right₀ _ p]
    module
  let g (r : ℝ) := mode ξ r v - f r
  have dg (r : ℝ) : HasDerivAt g (symbol ξ (g r)) r := by
    unfold g
    rw [map_sub]
    exact (mode_deriv ξ v r).sub (d r)
  have c (r : ℝ) : HasDerivAt (fun s => inner ℂ (g s) (g s)) 0 r := by
    have b := (dg r).inner ℂ (dg r)
    rw [add_comm,skew] at b
    exact b
  have z := is_const_of_deriv_eq_zero (fun r => (c r).differentiableAt) (fun r => (c r).deriv) t 0
  have e : g 0 = 0 := by simp [g,mode_zero,f,sine]
  rw [e,inner_zero_right,inner_self_eq_zero] at z
  exact sub_eq_zero.mp z


theorem odd_mode {ξ : Space} (h : ξ ≠ 0) (v : Fiber) (t : ℝ) :
    mode ξ t v - mode ξ (-t) v = ((2:ℂ) * sine ξ t) • symbol ξ v := by
  rw [explicit h,explicit h,show sine ξ (-t) = -sine ξ t by simp [sine,neg_div],mul_neg,Real.cos_neg,
    mul_smul,Complex.coe_smul,two_smul]
  simp only [neg_smul]
  abel

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
