/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditLoading

/-! # A common localized majorant for the three derivative formulas -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Mollify

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space} {t : ℝ}
  {X R : ShellL2 D} {w : L2box D ℝ}

open Metric
variable {G : Space → ℝ} {L : ℝ}
variable {M C : ℝ} {x y : Space}

theorem far_load (p : 0 < t) (m : t < ‖x - point V t y‖)
    (B : Space → Space) (X R : ShellL2 D) (w : L2box D ℝ) :
    mask V t x y = 0 ∧ divLoad V t X w x y = 0 ∧ speedLoad V B t X R x y = 0 := by
  have e := far p m
  simp [divLoad,speedLoad,mask,e.eq_of_nhds,e.fderiv_eq]

def limitLoad (G : Space → ℝ) (L C t : ℝ) (x y : Space) :=
  C * (scale t * (closedBall x (L*t)).indicator G y)

theorem majorant (b : Growth D V B M) (X R : ShellL2 D) (w : L2box D ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → ∀ x ∈ D, ∀ y ∈ D,
      let J := limitLoad (source X R w) (1+M) A t x y
      ‖mask V t x y • X y‖ ≤ J ∧ ‖divLoad V t X w x y‖ ≤ J ∧ ‖speedLoad V B t X R x y‖ ≤ J := by
  obtain ⟨C,q,a⟩ := estimate
  let H := max (C * M) (C * (M * (1 + M) + M*M))
  have m := b.pos
  have d : 0 ≤ H := (mul_nonneg q m).trans (le_max_left _ _)
  refine ⟨C+H,add_nonneg q d,?_⟩
  intro t p x hx y hy
  have z := (scale_pos p).le
  have s := source_bounds X R w y
  have g := (norm_nonneg _).trans s.1
  dsimp only [limitLoad]
  by_cases k : ‖x - point V t y‖ ≤ t
  · have mem : y ∈ closedBall x ((1+M)*t) := by
      rw [mem_closedBall,dist_comm,dist_eq_norm]
      exact b.radius p hy k
    rw [indicator_of_mem mem,add_mul]
    obtain ⟨f,j⟩ := a t p (x - point V t y)
    have h (Z : ℝ) (u : 0 ≤ Z) (r : Z ≤ source X R w y) :
        ‖mask V t x y‖ * Z ≤ C * (scale t * source X R w y) :=
      (mul_le_mul f r u (mul_nonneg z q)).trans_eq (by ring)
    refine ⟨?_,?_,?_⟩
    · rw [norm_smul]
      exact (h _ (norm_nonneg _) s.1).trans (le_add_of_nonneg_right (by positivity))
    · rw [divLoad]
      apply (norm_sub_le _ _).trans
      rw [norm_mul]
      refine add_le_add (h _ (norm_nonneg _) s.2.2) ?_
      apply (div_cost b p hy j _).trans
      rw [mul_assoc]
      exact mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_left s.1 z)
        (by positivity) d
    rw [speedLoad]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul]
    refine add_le_add (h _ (norm_nonneg _) s.2.1) ?_
    apply (mul_le_mul_of_nonneg_right (speed_cost b p hx hy k j) (norm_nonneg _)).trans
    rw [mul_assoc]
    exact mul_le_mul (le_max_right _ _) (mul_le_mul_of_nonneg_left s.1 z)
      (by positivity) d
  obtain ⟨α,β,γ⟩ := far_load p (lt_of_not_ge k) B X R w
  have e : 0 ≤ (closedBall x ((1+M)*t)).indicator (source X R w) y :=
    indicator_nonneg (fun z _ => (norm_nonneg _).trans (source_bounds X R w z).1) _
  simp only [α,β,γ,zero_smul,norm_zero]
  exact ⟨by positivity,by positivity,by positivity⟩

theorem by_majorant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space → E} (md : MeasurableSet D)
    (g : Integrable G (volume.restrict D))
    (h : ∀ y ∈ D, ‖F y‖ ≤ limitLoad G L C t x y) :
    ‖∫ y in D, F y‖ ≤ C * (scale t * near D G (L*t) x) := by
  have i : Integrable (limitLoad G L C t x) (volume.restrict D) :=
    ((g.indicator measurableSet_closedBall).const_mul _).const_mul _
  apply (norm_integral_le_of_norm_le i ((ae_restrict_mem md).mono h)).trans_eq
  unfold limitLoad near
  rw [integral_const_mul,integral_const_mul,integral_indicator measurableSet_closedBall]

end Mollify

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
