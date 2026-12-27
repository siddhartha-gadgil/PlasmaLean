/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularCauchyEstimate

/-! # A geometric majorant for the Cauchy series -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Cauchy

open Metric

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℂ U]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
variable {A : U → (U →L[ℂ] V) →L[ℂ] V} {f : U → V} {x : U}
variable {r M : ℝ}

def radius (r M : ℝ) := min r (r/(4*M*Real.exp 1))

omit [CompleteSpace V] in
theorem Data.positive (h : Data A f x r M) : 0 < radius r M := by
  have pm := zero_lt_one.trans_le h.one
  have pr := h.rad
  unfold radius
  positivity

omit [CompleteSpace V] in
theorem Data.inside (h : Data A f x r M) {p : U × ℂ}
    (hp : p ∈ ball (x,0) (radius r M)) :
    p.1 ∈ ball x r ∧ ‖p.2‖ * (2*M/r) * Real.exp 1 ≤ 1/2 := by
  rw [mem_ball,Prod.dist_eq,dist_zero_right] at hp
  have ht := (max_lt_iff.mp hp).2.le.trans (min_le_right _ _)
  have pm := zero_lt_one.trans_le h.one
  have pr := h.rad
  refine ⟨((max_lt_iff.mp hp).1.trans_le (min_le_left _ _)),?_⟩
  have b := (le_div_iff₀ (by positivity : 0 < 4*M*Real.exp 1)).mp ht
  field_simp
  linarith

theorem Data.major (h : Data A f x r M) (n : ℕ) (p : U × ℂ)
    (hp : p ∈ ball (x,0) (radius r M)) : ‖term A f n p‖ ≤ (1/2:ℝ)^n*M := by
  obtain ⟨y,le⟩ := h.inside hp
  have pm := zero_lt_one.trans_le h.one
  have pr := h.rad
  have exp := Real.pow_div_factorial_le_exp n (by positivity) n
  rw [show Real.exp n = Real.exp 1 ^ n by rw [← Real.exp_natCast_mul,mul_one] ] at exp
  rw [term,norm_smul,norm_div,norm_pow,Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (h.inner_bound n y) (by positivity :
    0 ≤ ‖p.2‖^n / (n.factorial : ℝ))).trans ?_
  calc
    _ = (‖p.2‖*(2*M/r))^n * ((n:ℝ)^n/n.factorial)*M := by rw [mul_pow]; ring
    _ ≤ (‖p.2‖*(2*M/r))^n * (Real.exp 1)^n*M := by gcongr
    _ ≤ _ := by rw [← mul_pow]; gcongr

end Cauchy

end PlasmaLean.Circular.Construction.Flow
