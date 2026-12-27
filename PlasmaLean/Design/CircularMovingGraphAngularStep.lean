/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.BiotSavart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Linarith

/-! # The six signed coordinate rotations in angular scattering -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath
open Fields MeasureTheory Filter Topology
open scoped RealInnerProductSpace

/-- A choice of axis and sense. -/
abbrev Turn := Fin 3 × Bool

/-- Rotation through the signed angle around one of the three coordinate axes. -/
def turn (b : ℝ) (k : Turn) (x : Space) : Space :=
  let c := Real.cos b
  let s := if k.2 then Real.sin b else -Real.sin b
  match k.1.val with
  | 0 => !₂[x 0,c*x 1-s*x 2,s*x 1+c*x 2]
  | 1 => !₂[c*x 0+s*x 2,x 1,c*x 2-s*x 0]
  | _ => !₂[c*x 0-s*x 1,s*x 0+c*x 1,x 2]

/-- First spherical harmonic multiplier. -/
def angularFactor (b : ℝ) := (1 + 2 * Real.cos b)/3

private theorem planar (b x y : ℝ) :
    (Real.cos b*x-Real.sin b*y)^2+(Real.sin b*x+Real.cos b*y)^2 = x^2+y^2 := by
  linear_combination (x^2+y^2) * Real.sin_sq_add_cos_sq b

/-- Each step preserves squared speed. -/
theorem turn_norm_sq (b : ℝ) (k : Turn) (x : Space) : ‖turn b k x‖^2 = ‖x‖^2 := by
  rcases k with ⟨i,e⟩
  simp only [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  fin_cases i <;> cases e <;> simp [turn] <;>
    first | linear_combination planar b (x 0) (x 1)
          | linear_combination planar b (x 1) (x 2)
          | linear_combination planar b (x 2) (x 0)

/-- Sum of the six rotated vectors. -/
theorem turn_sum (b : ℝ) (x : Space) :
    ∑ k : Turn, turn b k x = (6 * angularFactor b) • x := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three,Fintype.sum_bool]
  ext j
  fin_cases j <;> simp [turn,angularFactor] <;> ring


/-- A rotation as a real linear isometry. -/
def turnLinear (b : ℝ) (k : Turn) : Space →ₗᵢ[ℝ] Space where
  toFun := turn b k
  map_add' x y := by
    rcases k with ⟨i,e⟩
    ext j
    cases e <;> fin_cases i <;> fin_cases j <;> simp [turn] <;> ring
  map_smul' a x := by
    rcases k with ⟨i,e⟩
    ext j
    cases e <;> fin_cases i <;> fin_cases j <;> simp [turn] <;> ring
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (turn_norm_sq b k x)

/-- Squared deviations from the mean sum to the missing squared first moment. -/
theorem turn_variance (b : ℝ) (x : Space) :
    ∑ k : Turn, ‖turn b k x - angularFactor b • x‖^2 =
      6 * (1 - angularFactor b ^ 2) * ‖x‖^2 := by
  simp_rw [norm_sub_sq_real,turn_norm_sq]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← sum_inner,turn_sum,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  simp [Turn]
  ring

/-- Angle used in a time step of length h. -/
def angularStep (ν h : ℝ) := min 1 (Real.sqrt (6 * ν * h))

private theorem angular_identity (b : ℝ) :
    1 - angularFactor b ^ 2 =
    (Real.sinc (b/2))^2 * (b^2/3) * (1 + angularFactor b) := by
  have hh : Real.sinc (b/2) * (b/2) = Real.sin (b/2) := by
    by_cases p : b/2 = 0
    · simp [p]
    rw [Real.sinc_of_ne_zero p, div_mul_cancel₀ _ p]
  have cc := Real.cos_two_mul' (b/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at cc
  rw [show (Real.sinc (b/2))^2 * (b^2/3) = 4/3*(Real.sinc (b/2)*(b/2))^2 by ring,hh]
  have hz : 1 - angularFactor b = 4/3*Real.sin (b/2)^2 := by
    unfold angularFactor
    linear_combination -2/3 * cc - 2/3 * Real.sin_sq_add_cos_sq (b/2)
  rw [← hz]
  ring

/-- The infinitesimal current dissipation coefficient is twice the angular rate. -/
theorem angular_limit {ν : ℝ} (p : 0 ≤ ν) :
    Tendsto (fun h => (1 - angularFactor (angularStep ν h)^2)/(2*h))
      (𝓝[>] (0:ℝ)) (𝓝 (2*ν)) := by
  have hc : Continuous (fun h => Real.sinc (angularStep ν h/2)^2 * ν *
      (1+angularFactor (angularStep ν h))) := by
    unfold angularStep angularFactor
    fun_prop
  have ht := hc.continuousAt (x := 0) |>.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp [angularStep,angularFactor] at ht
  rw [show ν * (1 + (1 + 2) / 3) = 2*ν by ring] at ht
  apply Tendsto.congr' _ ht
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, Real.sqrt (6*ν*h) < 1 from
      ((show Continuous (fun h : ℝ => Real.sqrt (6*ν*h)) by fun_prop).continuousAt
        (x := 0) |>.continuousWithinAt).eventually (gt_mem_nhds (by simp)))] with h ph lt
  have ph' : 0 < h := ph
  rw [angular_identity]
  unfold angularStep
  rw [min_eq_right lt.le,Real.sq_sqrt (by positivity)]
  unfold angularFactor
  field_simp
  ring

end PlasmaLean.Circular.Construction.Flow.Persist.Bath
