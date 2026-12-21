/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularDirichlet
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The Dirichlet kernel acts as a sharp Fourier cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.CircleEquation
open Real MeasureTheory

private def harmonic (k : ℤ) (t : ℝ) := Complex.exp ((k : ℂ) * Complex.I * t)

private theorem integral_harmonic (k : ℤ) :
    (∫ t in (0:ℝ)..2*π, harmonic k t) = if k = 0 then (2*π : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk,harmonic,intervalIntegral.integral_const,Complex.real_smul]
  have hn : (k:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  unfold harmonic
  rw [integral_exp_mul_complex hn,ite_eq_right hk,
    show (k:ℂ)*Complex.I*((2*π:ℝ):ℂ) = k*(2*π*Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]
  simp

private theorem integral_pair (q i : ℕ) :
    (∫ t in (0:ℝ)..2*π, (2*cos (((i:ℝ)+1)*t)) • wave q t) =
      if q = i+1 then (2*π : ℂ) else 0 := by
  have eq (t : ℝ) : (2*cos (((i:ℝ)+1)*t)) • wave q t =
      harmonic (q+(i:ℤ)+1) t + harmonic (q-(i:ℤ)-1) t := by
    unfold harmonic wave
    rw [Complex.real_smul]
    push_cast
    rw [Complex.cos,mul_div_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0),add_mul,
      ← Complex.exp_add,← Complex.exp_add]
    congr 2 <;> ring
  have c (k : ℤ) : Continuous (harmonic k) := by unfold harmonic; fun_prop
  simp only [eq]
  rw [intervalIntegral.integral_add ((c _).intervalIntegrable ..) ((c _).intervalIntegrable ..),
    integral_harmonic,integral_harmonic,ite_eq_right (by omega),zero_add]
  split_ifs <;> first | rfl | omega

private def partialKernel (N : ℕ) (t : ℝ) :=
  1 + ∑ i ∈ Finset.range N, 2*cos (((i:ℝ)+1)*t)

private theorem integral_partial (N q : ℕ) :
    (∫ t in (0:ℝ)..2*π, partialKernel N t • wave q t) =
      if q ≤ N then (2*π : ℂ) else 0 := by
  induction N with
  | zero =>
    have eq (t : ℝ) : wave q t = harmonic q t := by
      unfold wave harmonic
      push_cast
      congr 1
      ring
    simp only [partialKernel,Finset.range_zero,Finset.sum_empty,add_zero,one_smul,eq]
    rw [integral_harmonic]
    simp
  | succ n ih =>
    have c : Continuous (fun t => partialKernel n t • wave q t) := by
      unfold partialKernel wave
      fun_prop
    have d : Continuous (fun t => (2*cos (((n:ℝ)+1)*t)) • wave q t) := by
      unfold wave
      fun_prop
    have eq (t : ℝ) : partialKernel (n+1) t = partialKernel n t + 2*cos (((n:ℝ)+1)*t) := by
      rw [partialKernel,partialKernel,Finset.sum_range_succ,add_assoc]
    simp only [eq,add_smul]
    rw [intervalIntegral.integral_add (c.intervalIntegrable ..) (d.intervalIntegrable ..),ih,
      integral_pair]
    split_ifs <;> first | omega | simp

/-- Convolution reproduces every complex mode through N, including zero,
and annihilates all strictly higher modes. -/
theorem dirichlet_wave (N q : ℕ) (x : ℝ) :
    (∫ u in (0:ℝ)..2*π, (dirichlet N).k u • wave q (x+u)) =
      if q ≤ N then wave q x else 0 := by
  have he (u : ℝ) : (dirichlet N).k u • wave q (x+u) =
      wave q x * (partialKernel N u • wave q u) / (2*π : ℂ) := by
    change (partialKernel N u/(2*π)) • wave q (x+u) = _
    rw [wave_add,Complex.real_smul,Complex.real_smul]
    push_cast
    ring
  simp only [he]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_partial]
  split
  · exact mul_div_cancel_right₀ _ (by exact_mod_cast two_pi_pos.ne')
  · simp

end PlasmaLean.Circular.Construction.Flow.CircleEquation
