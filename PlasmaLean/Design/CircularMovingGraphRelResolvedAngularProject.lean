/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularAdvection

/-! # Bounding the transport discrepancy by local field energy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {F G : Phase → ℝ} {e R A B : ℝ} {D H I : Space → Space}


def momentumMass (R : ℝ) := Species.μ.real (univ ×ˢ closedBall (0:Space) R)

theorem momentum_nonneg (R : ℝ) : 0 ≤ momentumMass R := ENNReal.toReal_nonneg

theorem project_square {g : Space → ℝ} {C : ℝ}
    (off : ∀ z ∉ cylinder A R, F z = 0)
    (h : ∀ z, F z^2 ≤ C * g z.1)
    (i : IntegrableOn g (ball (0:Space) (A+1))) :
    (∫ z, F z^2 ∂ν) ≤ (C * ∫ y in ball (0:Space) (A+1), g y) * momentumMass R := by
  let W := (univ : Set (Fin 6)) ×ˢ closedBall (0:Space) R
  let X := ball (0:Space) (A+1)
  have c : IsCompact W := isCompact_univ.prod (isCompact_closedBall ..)
  have j : IsFiniteMeasure (Species.μ.restrict W) :=
    isFiniteMeasure_restrict.mpr c.measure_lt_top.ne
  have k (z : Phase) (a : z ∉ X ×ˢ W) : F z^2 = 0 := by
    rw [off z (fun b => a ⟨closedBall_subset_ball (lt_add_one A) b.1,b.2⟩)]
    norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero k]
  change (∫ z in X ×ˢ W, F z^2 ∂(volume.prod Species.μ)) ≤ _
  rw [← Measure.prod_restrict]
  apply (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => sq_nonneg _) ((i.const_mul C).mul_prod
      (integrable_const (μ:=Species.μ.restrict W) (1:ℝ))) ?_).trans_eq
  · rw [integral_prod_mul (fun z => C*g z) (fun _ : Species.Momentum => (1:ℝ)),integral_const_mul,integral_const,smul_eq_mul,mul_one,
      Measure.real,Measure.restrict_apply_univ]
    rfl
  · exact Eventually.of_forall fun z => (h z).trans_eq (mul_one _).symm

theorem field_int (d : Continuous D) (A : ℝ) :
    IntegrableOn (fun x => ‖D x‖^2) (ball (0:Space) A) :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall (0:Space) A)
    (d.norm.pow 2).continuousOn).mono_set ball_subset_closedBall

def ratio (e B R : ℝ) := (B*‖charges e‖)^2 * 2 * momentumMass R

theorem ratio_nonneg (e B R : ℝ) : 0 ≤ ratio e B R :=
  mul_nonneg (by positivity) (momentum_nonneg _)

def fieldError (D H I : Space → Space) (R : ℝ) :=
  (∫ z in ball (0:Space) R, ‖D z‖^2) + ∫ z in ball (0:Space) R, ‖H z-I z‖^2

theorem advect_square (e : ℝ) (d : Continuous D) (h : Continuous H)
    (i : Continuous I)
    (off : ∀ z ∉ cylinder A R, derivative F z = 0)
    (b : ∀ z, ‖derivative F z‖ ≤ B) :
    (∫ z, (advect e D H F - advect e 0 I F) z^2 ∂ν) ≤ ratio e B R * fieldError D H I (A+1) := by
  let c := (B*‖charges e‖)^2 * 2
  have k := (field_int d (A+1)).add (field_int (h.sub i) (A+1))
  refine (project_square (R:=R) (C:=c) ?_ ?_ k).trans_eq ?_
  · intro z hz
    simp [advect,off z hz]
  · intro z
    refine (sq_le_sq.mpr ((advect_change e D H I z (b z)).trans (le_abs_self _))).trans ?_
    rw [mul_pow]
    unfold c
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simp only [Pi.add_apply,Pi.sub_apply]
    nlinarith only [sq_nonneg (‖D z.1‖ - ‖H z.1-I z.1‖)]
  · simp only [Pi.add_apply]
    rw [integral_add (field_int d (A+1)) (field_int (h.sub i) (A+1))]
    simp only [ratio,fieldError,c,Pi.sub_apply]
    ring

theorem advect_near (e A R B : ℝ) (i : Continuous I) {ε : ℝ} (v : 0 < ε) :
    ∃ η > (0:ℝ), ∀ D H : Space → Space, Continuous D → Continuous H →
      fieldError D H I (A+1) ≤ η →
      ∀ F : Phase → ℝ, TestProfile F → (∀ z ∉ cylinder A R, derivative F z = 0) →
      (∀ z, ‖derivative F z‖ ≤ B) → Bound (advect e D H F - advect e 0 I F) ε := by
  have r := ratio_nonneg e B R
  have p : 0 < ratio e B R + 1 := by positivity
  refine ⟨ε^2/(ratio e B R+1),by positivity,?_⟩
  intro D H d h m F f o b
  apply Bound.of_square ((f.advect_mem e d h).sub
    (f.advect_mem e continuous_zero i)) v.le
  refine (advect_square e d h i o b).trans ((mul_le_mul_of_nonneg_left m r).trans ?_)
  rw [← mul_div_assoc,div_le_iff₀ p]
  nlinarith [sq_nonneg ε]

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
