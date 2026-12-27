/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphSkewFlow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniqueness by the energy of a primitive -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew
open scoped RealInnerProductSpace
open Set

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (K : X →L[ℝ] X) (sk : ∀ x, ⟪K x,x⟫ = 0) (B : X →L[ℝ] X)

/-- Only the image under the skew operator needs to be differentiable. -/
def Solution (x : X) (u : ℝ → X) : Prop :=
  u 0 = x ∧ ContinuousOn u (Ici 0) ∧ ∀ t ∈ Ici 0,
    HasDerivWithinAt (fun s => K (u s)) (u t + K (B (u t))) (Ici 0) t

include sk

omit [CompleteSpace X] in
private theorem primitive_zero {W D : ℝ → X} (h0 : W 0 = 0)
    (dw : ∀ t, HasDerivAt W (D t) t)
    (rel : ∀ t ∈ Ici 0, K (D t - B (W t)) = W t) : EqOn W 0 (Ici 0) := by
  let F := fun s => Real.exp (-(2*‖B‖*s)) * ‖W s‖^2
  have d (s : ℝ) : HasDerivAt F (Real.exp (-(2*‖B‖*s)) *
      (2*⟪W s,D s⟫ - 2*‖B‖*‖W s‖^2)) s := by
    have e := (((hasDerivAt_id' s).const_mul (2*‖B‖)).neg).exp
    convert e.mul (dw s).norm_sq using 1
    simp only [Pi.neg_apply]
    ring
  have anti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · exact fun t _ => (d t).continuousAt.continuousWithinAt
    · exact fun t _ => (d t).differentiableAt.differentiableWithinAt
    intro t ht
    have z := sk (D t - B (W t))
    rw [rel t (interior_subset ht), inner_sub_right, sub_eq_zero] at z
    rw [(d t).deriv,z]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    have b := ((le_abs_self _).trans (abs_real_inner_le_norm (W t) (B (W t)))).trans
      (mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _))
    linarith only [b]
  intro t ht
  have b := anti self_mem_Ici ht ht
  have e : Real.exp (-(2*‖B‖*t)) * ‖W t‖^2 ≤ 0 := by simpa [F,h0] using b
  have c := nonpos_of_mul_nonpos_right e (Real.exp_pos _)
  simpa using le_antisymm c (sq_nonneg _)

/-- The primitive of the difference satisfies a closed energy inequality. -/
theorem unique {x : X} {u v : ℝ → X} (hu : Solution K B x u) (hv : Solution K B x v) :
    EqOn u v (Ici 0) := by
  let D := fun t : ℝ => u (max t 0) - v (max t 0)
  have c : Continuous D := (hu.2.1.sub hv.2.1).comp_continuous
    (continuous_id.max continuous_const) (fun _ => le_max_right _ _)
  have de (t : ℝ) (ht : 0 ≤ t) : D t = u t - v t := by simp [D,max_eq_left ht]
  let W := fun t => ∫ s in (0 : ℝ)..t, D s
  have dw (t : ℝ) : HasDerivAt W (D t) t :=
    intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
      (c.stronglyMeasurableAtFilter _ _) c.continuousAt
  have w0 : W 0 = 0 := by simp [W]
  let G := fun t => K (u t) - K (v t) - (W t + K (B (W t)))
  have dg (t : ℝ) (ht : t ∈ Ici 0) : HasDerivWithinAt G 0 (Ici 0) t := by
    have b := K.hasFDerivAt.comp_hasDerivAt t (B.hasFDerivAt.comp_hasDerivAt t (dw t))
    have r := ((hu.2.2 t ht).sub (hv.2.2 t ht)).sub ((dw t).add b).hasDerivWithinAt
    rw [de t ht,map_sub,map_sub,← sub_add_sub_comm,sub_self] at r
    exact r
  have rel (t : ℝ) (ht : t ∈ Ici 0) : K (D t - B (W t)) = W t := by
    have ft := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := G)
      (f' := fun _ => (0 : X)) (show 0 ≤ t from ht)
      (fun s hs => (dg s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun s hs => (dg s hs.1.le).mono (fun _ h => hs.1.le.trans (le_of_lt h)))
      (intervalIntegrable_const)
    have g0 : G 0 = 0 := by simp [G,hu.1,hv.1,w0]
    rw [g0,sub_zero,intervalIntegral.integral_zero] at ft
    have e : K (u t) - K (v t) = W t + K (B (W t)) := sub_eq_zero.mp ft.symm
    rw [map_sub,de t ht,map_sub,e,add_sub_cancel_right]
  have eq := primitive_zero K sk B w0 dw rel
  intro t ht
  have r := (dw t).hasDerivWithinAt.congr eq.symm (eq ht).symm
  have z := (uniqueDiffOn_Ici 0 t ht).eq_deriv _ r (hasDerivWithinAt_const _ _ (0 : X))
  exact sub_eq_zero.mp ((de t ht).symm.trans z)

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric.Skew
