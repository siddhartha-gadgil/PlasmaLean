/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnRotationParts
public import PlasmaLean.Design.CircularMovingGraphRelColumnAdjointLine

/-! # First spherical harmonics in angular energy estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open scoped RealInnerProductSpace ContDiff NNReal Convolution
open Rel.Kernel

namespace Harmonic
open AngleTest

def linear (E p : Space) := ⟪p,E⟫

theorem linear_smooth (E : Space) : ContDiff ℝ ∞ (linear E) :=
  contDiff_id.inner ℝ contDiff_const

theorem linear_rot (E p : Space) (i : Fin 3) :
    rot i (linear E) p = ⟪axisVelocity i p,E⟫ := by
  have j := ((orbit_tangent i p).inner ℝ (hasDerivAt_const 0 E)).deriv
  simp at j
  exact j

/-- The factor two corresponds to three unit-speed rotational vector fields. -/
theorem linear_lap (E p : Space) : lap (linear E) p = -2 * ⟪p,E⟫ := by
  have j : operator (linear E) p 1 =
      fun h => (angularFactor (angularStep 1 h)-1)/h * ⟪p,E⟫ := by
    funext h
    unfold operator linear
    rw [← sum_inner,turn_sum,real_inner_smul_left]
    ring
  have t := pointwise ((linear_smooth E).of_le (by simp)) p (r:=1) zero_le_one
  rw [j,one_mul] at t
  simpa only [mul_one] using tendsto_nhds_unique t
    ((Compensated.factor_limit (ν:=1) zero_le_one).mul_const ⟪p,E⟫)

variable {f a : Space → ℝ}

theorem radial_zero (h : ∀ p q, ‖p‖ = ‖q‖ → a p = a q) (i : Fin 3) (p : Space) :
    rot i a p = 0 := by
  have e : curve a i p = fun _ => a p :=
    funext fun s => h _ _ ((axisRotation i s).norm_map _)
  rw [rot,e,deriv_const]

theorem derivative (cf : ContDiff ℝ ∞ f) (ca : ContDiff ℝ ∞ a)
    (h : ∀ p q, ‖p‖ = ‖q‖ → a p = a q) (i : Fin 3) (p : Space) :
    rot i (fun x => a x * f x ^ 2) p = 2 * a p * f p * rot i f p := by
  have u := ca.differentiable (by simp)
  have v := cf.differentiable (by simp)
  have e := radial_zero h i p
  rw [rot_fderiv u] at e
  rw [rot_fderiv ((ca.mul (cf.pow 2)).differentiable (by simp)),rot_fderiv v]
  erw [fderiv_mul (u p) ((v p).pow 2),fderiv_pow 2 (v p)]
  simp [e]
  ring

theorem parts (cf : ContDiff ℝ ∞ f) (ca : ContDiff ℝ ∞ a)
    (s : HasCompactSupport f) (E : Space) (i : Fin 3) :
    Integrable (fun p => a p * f p ^ 2 * rot i (rot i (linear E)) p) ∧
    Integrable (fun p => rot i (linear E) p * rot i (fun q => a q * f q ^ 2) p) ∧
    (∫ p, a p * f p ^ 2 * rot i (rot i (linear E)) p) =
      -(∫ p, rot i (linear E) p * rot i (fun q => a q * f q ^ 2) p) := by
  have c : ContDiff ℝ 1 (fun p => a p * f p ^ 2) :=
    (ca.mul (cf.pow 2)).of_le (by simp)
  have d : ContDiff ℝ 1 (rot i (linear E)) :=
    rot_smooth ((linear_smooth E).of_le (by norm_num)) i
  have k : HasCompactSupport (fun p => a p * f p ^ 2) := by
    simp_rw [sq]
    exact s.mul_right.mul_left
  simp_rw [rot_fderiv (d.differentiable one_ne_zero) i,
    rot_fderiv (c.differentiable one_ne_zero) i]
  exact (axis_conservative i).smooth_parts (axisVelocity_smooth (n:=∞) i).continuous
    c d (Or.inl k)

theorem identity (cf : ContDiff ℝ ∞ f) (ca : ContDiff ℝ ∞ a)
    (s : HasCompactSupport f) (h : ∀ p q, ‖p‖ = ‖q‖ → a p = a q) (E : Space) :
    (∫ p, a p * ⟪p,E⟫ * f p ^ 2) =
      ∫ p, ∑ i, a p * ⟪axisVelocity i p,E⟫ * f p * rot i f p := by
  have m : (∫ p, ∑ i, a p * f p ^ 2 * rot i (rot i (linear E)) p) =
      -(∫ p, ∑ i, rot i (linear E) p * rot i (fun q => a q * f q ^ 2) p) := by
    rw [integral_finsetSum _ (fun i _ => (parts cf ca s E i).1),
      integral_finsetSum _ (fun i _ => (parts cf ca s E i).2.1)]
    simp_rw [(fun i => (parts cf ca s E i).2.2),Finset.sum_neg_distrib]
  have j (p : Space) : (∑ i, a p * f p ^ 2 * rot i (rot i (linear E)) p) =
      -2 * (a p * ⟪p,E⟫ * f p ^ 2) := by
    rw [← Finset.mul_sum,← lap_eq,linear_lap]
    ring
  have k (p : Space) : (∑ i, rot i (linear E) p * rot i (fun q => a q * f q ^ 2) p) =
      2 * ∑ i, a p * ⟪axisVelocity i p,E⟫ * f p * rot i f p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [linear_rot,derivative cf ca h]
    ring
  simp_rw [j,k,integral_const_mul] at m
  linarith

end Harmonic
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Column.Change
