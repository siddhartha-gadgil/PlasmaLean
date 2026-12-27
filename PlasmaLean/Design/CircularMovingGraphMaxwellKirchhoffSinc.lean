/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothMove
public import PlasmaLean.Design.CircularMovingGraphMaxwellKirchhoffSphere
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.InnerProductSpace.LinearIsometry
public import Mathlib.Analysis.Fourier.LpSpace

/-! # The height law for the Euclidean sphere in three dimensions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
open Fields MeasureTheory Set Filter Topology NormedSpace FourierTransform
open scoped ComplexConjugate

open Metric Real
open scoped RealInnerProductSpace
namespace Kirchhoff

def freq (ξ : Space) : ℝ := 2 * π * ‖ξ‖

def sine (ξ : Space) (t : ℝ) : ℝ := Real.sin (freq ξ * t) / freq ξ

theorem nonzero {ξ : Space} (h : ξ ≠ 0) : 0 < freq ξ :=
  mul_pos (mul_pos (by norm_num) Real.pi_pos) (norm_pos_iff.mpr h)

abbrev Ray := sphere (0:Space) 1

open Kernel

theorem sphere_phase {ξ : Space} (h : ξ ≠ 0) (t : ℝ) :
    ((t:ℂ)/(4*π)) * (∫ ω : Ray, Kernel.phase (t • (ω : Space)) ξ ∂sphereLaw) =
      (sine ξ t : ℂ) := by
  by_cases q : t = 0
  · simp [q,sine]
  let e : Space := ‖ξ‖⁻¹ • ξ
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h
  let a : ℂ := -((freq ξ : ℂ) * (t:ℂ)) * Complex.I
  have p := nonzero h
  have na : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr p.ne') (Complex.ofReal_ne_zero.mpr q))) Complex.I_ne_zero
  have id (ω : Ray) : Kernel.phase (t • (ω : Space)) ξ = Complex.exp (a * ↑⟪e,(ω : Space)⟫) := by
    rw [Kernel.phase,Real.fourierChar_apply,inner_neg_left,real_inner_smul_left,real_inner_comm]
    unfold a e freq
    rw [real_inner_smul_left]
    congr 1
    push_cast
    have u : (‖ξ‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    field_simp
  simp_rw [id]
  rw [height e he (f := fun x => Complex.exp (a * x)) (by fun_prop),
    integral_exp_mul_complex na]
  unfold sine
  push_cast
  rw [Complex.sin]
  simp only [a, mul_one, mul_neg, neg_mul, neg_neg]
  have u : (freq ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  have v : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr q
  have w : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  field_simp
  ring_nf
  simp [Complex.I_sq]

end Kirchhoff
end PlasmaLean.Circular.Construction.Flow.Persist.MaxwellGroup
