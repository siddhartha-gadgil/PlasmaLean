/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelPerturbNear
public import TauCeti.Analysis.InnerProductSpace.Reflection

/-! # Relative perturbations odd in each momentum coordinate -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
open Fields Set Filter Topology Metric MeasureTheory
open Bath.Burn.Rel Flight Flight.Species Mild

open scoped InnerProductSpace

def flip (i : Fin 3) : Space ≃ₗᵢ[ℝ] Space :=
  (ℝ ∙ (EuclideanSpace.single i (1:ℝ) : Space))ᗮ.reflection

theorem flip_apply (i : Fin 3) (p : Space) (j : Fin 3) :
    flip i p j = if j = i then -p j else p j :=
  EuclideanSpace.reflection_orthogonal_singleton_single_apply i p j

/-- An odd relative multiplier allows arbitrary spatial oscillations.
The bound is pointwise for the chosen measurable representative. -/
structure Profile (D : Set Space) (δ : ℝ) where
  weight : Phase → ℝ
  meas : Measurable weight
  bound : ∀ z, |weight z| ≤ δ
  outside : ∀ z, z.1 ∉ D → weight z = 0
  odd : ∀ x i p j, weight (x,i,flip j p) = -weight (x,i,p)

/-- A degree-three spherical harmonic, extended by zero at the origin. -/
def cubic (p : Space) : ℝ := p 0 * p 1 * p 2 / ‖p‖^3

theorem cubic_meas : Measurable cubic := by unfold cubic; fun_prop

theorem cubic_odd (p : Space) (i : Fin 3) : cubic (flip i p) = -cubic p := by
  simp only [cubic,LinearIsometryEquiv.norm_map,flip_apply]
  fin_cases i <;> norm_num <;> ring

theorem cubic_le (p : Space) : |cubic p| ≤ 1 := by
  by_cases h : p = 0
  · simp [cubic,h]
  have le (i) : |p i| ≤ ‖p‖ := PiLp.norm_apply_le p i
  rw [cubic,abs_div,abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖p‖^3),
    div_le_iff₀ (pow_pos (norm_pos_iff.mpr h) 3),one_mul,pow_succ,sq]
  exact mul_le_mul (mul_le_mul (le 0) (le 1) (abs_nonneg _) (norm_nonneg _))
    (le 2) (abs_nonneg _) (by positivity)

namespace Profile

variable {D : Set Space} {δ : ℝ}

/-- The amplitude may be prescribed separately in position, species and
momentum radius, with either sign. -/
def harmonic (a : Space × Fin 6 × ℝ → ℝ) (m : Measurable a)
    (h : ∀ z, |a z| ≤ δ) (s : ∀ z, z.1 ∉ D → a z = 0) : Profile D δ where
  weight z := a (z.1,z.2.1,‖z.2.2‖) * cubic z.2.2
  meas := (m.comp (by fun_prop)).mul (cubic_meas.comp (by fun_prop))
  bound z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (cubic_le _)).trans (h _)
  outside z hz := by rw [s _ hz,zero_mul]
  odd x i p j := by rw [cubic_odd,LinearIsometryEquiv.norm_map,mul_neg]

variable (a : Profile D δ)

def apply (f : Phase → ℝ) (z : Phase) := (1 + a.weight z) * f z

theorem relative (f : Phase → ℝ) (z : Phase) :
    |a.apply f z - f z| ≤ δ * |f z| := by
  rw [apply,add_mul,one_mul,add_sub_cancel_left,abs_mul]
  exact mul_le_mul_of_nonneg_right (a.bound z) (abs_nonneg _)

theorem fix (f : Phase → ℝ) (z : Phase) (h : z.1 ∉ D) : a.apply f z = f z := by
  rw [apply,a.outside z h,add_zero,one_mul]

theorem range (d : δ ≤ 1) (z : Phase) : 1 + a.weight z ∈ Icc (0:ℝ) 2 := by
  have h := abs_le.mp ((a.bound z).trans d)
  constructor <;> linarith

end Profile

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Perturb
