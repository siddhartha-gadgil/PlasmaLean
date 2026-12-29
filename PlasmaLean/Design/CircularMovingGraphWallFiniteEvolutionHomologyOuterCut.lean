/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterCost

/-! # One compact cutoff for a translating and dilating plasma -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Affine

variable {R : ℝ → Space ≃ₜ Space} {D E W : Set Space}
    {s t r δ L M μ p q γ : ℝ} {V X B : Space → Space} {x : Space}

variable {φ : Space → ℝ} {f : ℝ → ℝ × Space}
variable {d e : ℝ × Space} {c : Space}


def lift (φ : Space → ℝ) (d : ℝ × Space) : Space → Space := φ • change d

theorem lift_bound (h : Drift.Cut φ E W) :
    ∃ M > (0:ℝ), ∀ d : ℝ × Space, Size (lift φ d) (M * ‖d‖) := by
  have c : ContDiff ℝ 2 φ := h.smooth.of_le (by norm_num)
  let V : Space → Space := φ • id
  have g : ContDiff ℝ 2 V := c.smul contDiff_id
  obtain ⟨M,p,b⟩ := size_bound g h.compact.smul_right
  obtain ⟨A,a⟩ := h.compact.exists_bound_of_continuous c.continuous
  obtain ⟨B,j⟩ := (h.compact.fderiv ℝ).exists_bound_of_continuous
    (c.continuous_fderiv (by norm_num))
  refine ⟨M+(|A|+|B|),by positivity,?_⟩
  intro d x
  let X := fun y => φ y • d.2
  have e : lift φ d = d.1 • V + X := by
    ext1 y
    change φ y • (d.1 • y + d.2) = d.1 • (φ y • y) + φ y • d.2
    rw [smul_add,smul_comm _ d.1]
  have r := norm_fst_le d
  rw [Real.norm_eq_abs] at r
  have f : |d.1| * M ≤ M*‖d‖ := by rw [mul_comm]; gcongr
  have v : ‖X x‖ ≤ (|A|+|B|)*‖d‖ := by
    rw [show X x = φ x • d.2 from rfl,norm_smul]
    exact mul_le_mul ((a x).trans ((le_abs_self A).trans (le_add_of_nonneg_right (abs_nonneg B))))
      (norm_snd_le d) (norm_nonneg _) (by positivity)
  have y : ‖fderiv ℝ X x‖ ≤ (|A|+|B|)*‖d‖ := by
    unfold X
    rw [fderiv_smul_const (c.differentiable (by norm_num) x)]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    rw [ContinuousLinearMap.smulRight_apply,norm_smul,mul_right_comm _ ‖d‖]
    apply mul_le_mul _ (norm_snd_le d) (norm_nonneg _) (by positivity)
    exact ((fderiv ℝ φ x).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right ((j x).trans
        ((le_abs_self B).trans (le_add_of_nonneg_left (abs_nonneg A)))) (norm_nonneg _))
  have i := b d.1 x
  have dg : DifferentiableAt ℝ (d.1 • V) x := (g.const_smul d.1).differentiable (by norm_num) x
  have dc : DifferentiableAt ℝ X x := (c.differentiable (by norm_num) x).smul_const d.2
  rw [e,add_mul,Pi.add_apply,fderiv_add dg dc]
  exact ⟨(norm_add_le _ _).trans (add_le_add (i.1.trans f) v),
    (norm_add_le _ _).trans (add_le_add (i.2.trans f) y)⟩

theorem trim (p : 0 < δ) :
    ∃ b : ℝ × Space → ℝ × Space, ContDiff ℝ 2 b ∧ (∀ x, ‖b x‖ ≤ δ) ∧
      ∀ x, ‖x‖ < δ/2 → b x = x := by
  obtain ⟨φ,g,i,m,l⟩ := exists_contDiff_support_eq_eq_one_iff (n:=2)
    (isOpen_ball (x:=(0 : ℝ × Space)) (ε:=δ))
    isClosed_closedBall (closedBall_subset_ball (half_lt_self p))
  refine ⟨fun d => φ d • d,(show ContDiff ℝ 2 φ by simpa using g).smul contDiff_id,?_,?_⟩
  · intro x
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (i (mem_range_self x)).1]
    by_cases a : φ x = 0
    · rw [a,zero_mul]
      exact p.le
    have k : x ∈ Function.support φ := a
    rw [m,mem_ball,dist_zero_right] at k
    exact (mul_le_of_le_one_left (norm_nonneg _) (i (mem_range_self x)).2).trans k.le
  intro x hx
  change φ x • x = x
  rw [(l x).mp (by simpa [mem_closedBall] using hx.le),one_smul]

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
