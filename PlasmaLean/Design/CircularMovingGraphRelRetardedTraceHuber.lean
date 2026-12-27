/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelRetardedTraceBalance

/-! # Renormalizing mild L¹ solutions along characteristics -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace Entropy

def primitive (g : ℝ → ℝ) (c : Continuous g) (m : Monotone g)
    (L : ℝ≥0) (b : ∀ x, ‖g x‖ ≤ L) : Entropy := by
  let F := fun x => ∫ y in (0:ℝ)..x, g y
  have d (x) : HasDerivAt F (g x) x :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
      c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  refine ⟨F,g,by simp [F],L,lipschitzWith_of_nnNorm_deriv_le
    (fun x => (d x).differentiableAt) ?_,d,c,b,?_⟩
  · intro x
    rw [(d x).deriv]
    exact b x
  intro x y
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => d z) (c.intervalIntegrable _ _)]
  rcases le_total x y with h|h
  · have a := intervalIntegral.integral_mono_on h (intervalIntegrable_const (c:=g x))
      (c.intervalIntegrable (μ:=volume) _ _) fun _ l => m l.1
    rwa [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at a
  have a := intervalIntegral.integral_mono_on h (c.intervalIntegrable (μ:=volume) _ _)
    (intervalIntegrable_const (c:=g x)) fun _ l => m l.2
  rw [intervalIntegral.integral_const,smul_eq_mul] at a
  rw [intervalIntegral.integral_symm]
  linarith

def quadratic (R : ℝ≥0) : Entropy :=
  primitive (fun x => 2 * max (-R:ℝ) (min R x)) (by fun_prop)
    (fun _ _ h => mul_le_mul_of_nonneg_left (max_le_max le_rfl (min_le_min le_rfl h)) (by norm_num))
    (2*R) (fun x => by
      rw [norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
      push_cast
      exact mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self R.coe_nonneg) (min_le_left _ _)⟩)
        (by norm_num))

theorem quadratic_val (R : ℝ≥0) (x : ℝ) (h : |x| ≤ R) : (quadratic R).val x = x^2 := by
  change (∫ y in (0:ℝ)..x, 2 * max (-(R:ℝ)) (min (R:ℝ) y)) = _
  have e : Set.uIcc 0 x ⊆ Icc (-(R:ℝ)) R :=
    uIcc_subset_Icc ⟨neg_nonpos.mpr R.coe_nonneg,R.coe_nonneg⟩ (abs_le.mp h)
  rw [intervalIntegral.integral_congr (g:=fun y => 2*y) (fun y hy => by
    rw [min_eq_right (e hy).2,max_eq_right (e hy).1])]
  have d (y : ℝ) (_ : y ∈ uIcc 0 x) : HasDerivAt (fun r => r^2) (2*y) y := by
    simpa [Pi.pow_def] using (hasDerivAt_id' y).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((show Continuous (fun y : ℝ => 2*y) by fun_prop).intervalIntegrable ..)]
  simp

def modulus (R : ℝ) (p : 0 < R) : Entropy :=
  primitive (fun x => max (-1:ℝ) (min 1 (x/R))) (by fun_prop)
    (fun _ _ h => max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right h p.le)))
    1 (fun x => by
      push_cast
      exact abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩)

theorem modulus_val (R : ℝ) (p : 0 < R) (x : ℝ) :
    |x| - R ≤ (modulus R p).val x ∧ (modulus R p).val x ≤ |x| := by
  let b := modulus R p
  have n : ∀ y, 0 ≤ b.val y := by
    intro y
    have g := b.tangent 0 y
    rw [b.zero,show b.grad 0 = 0 by change max (-1:ℝ) (min 1 (0/R)) = 0; simp,zero_mul] at g
    simpa using g
  have h := b.lip.norm_sub_le x 0
  rw [b.zero,sub_zero,sub_zero,show (b.C:ℝ) = 1 by rfl,one_mul] at h
  refine ⟨?_,(le_abs_self _).trans h⟩
  rcases le_total 0 x with l|l
  · rw [abs_of_nonneg l]
    have h := b.tangent R x
    rw [show b.grad R = 1 by change max (-1:ℝ) (min 1 (R/R)) = 1; rw [div_self p.ne']; norm_num] at h
    change _ ≤ b.val x
    linarith [n R]
  rw [abs_of_nonpos l]
  have j := b.tangent (-R) x
  rw [show b.grad (-R) = -1 by
    change max (-1:ℝ) (min 1 (-R/R)) = -1; rw [neg_div,div_self p.ne']; norm_num] at j
  change _ ≤ b.val x
  linarith [n (-R)]

end Entropy

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
