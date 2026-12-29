/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchWallSmooth

/-! # Passage to limits in physical vacuum virtual work -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

variable {D W : Set Space} {V Y Z : Space → Space} {R : ℝ}


theorem uniform_event {P : ℕ → Space → Prop} (k : IsCompact D)
    (l : ∀ x ∈ D, ∀ᶠ p : ℕ × Space in atTop ×ˢ 𝓝 x, P p.1 p.2) :
    ∀ᶠ n in atTop, ∀ x ∈ D, P n x := by
  apply k.induction_on (p:=fun K => ∀ᶠ n in atTop, ∀ x ∈ K, P n x)
  · simp
  · exact fun _ _ h p => p.mono (fun _ e x hx => e x (h hx))
  · intro A B a b
    filter_upwards [a,b] with n u v x hx
    exact hx.elim (u x) (v x)
  intro x hx
  obtain ⟨A,a,B,b,c⟩ := mem_prod_iff.mp (l x hx)
  refine ⟨B,mem_nhdsWithin_of_mem_nhds b,?_⟩
  filter_upwards [a] with n hn y hy
  exact c (show (n,y) ∈ A ×ˢ B from ⟨hn,hy⟩)

theorem first_bound {x : Space} (h : ‖fderiv ℝ V x‖ ≤ R) (Y : Space → Space) :
    ‖first V Y 0 x‖ ≤ (R + ‖TauCeti.traceCLM ℝ Space‖*R/2)*‖Y x‖^2 := by
  rw [first,total,fieldDiv,← trace_eq_div,real_inner_self_eq_norm_sq,add_zero]
  apply (norm_sub_le _ _).trans
  rw [add_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖Y x‖^2/2)]
  apply add_le_add
  · apply (norm_inner_le_norm _ _).trans
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((fderiv ℝ V x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)
  convert mul_le_mul_of_nonneg_left (((TauCeti.traceCLM ℝ Space).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
    (show 0 ≤ ‖Y x‖^2/2 by positivity) using 1
  ring

theorem first_limit (k : IsCompact (closure D)) (m : MeasurableSet D)
    (y : MemLp Y 2 (volume.restrict D))
    {X : ℕ → Space → Space} (c : ∀ n, ContDiff ℝ 1 (X n))
    (b : ∀ᶠ n in atTop, ∀ x ∈ D, ‖fderiv ℝ (X n) x‖ ≤ R)
    (l : ∀ x ∈ D, Tendsto (fun n => fderiv ℝ (X n) x) atTop (𝓝 (fderiv ℝ V x))) :
    Tendsto (fun n => ∫ x in D, first (X n) Y 0 x) atTop
      (𝓝 (∫ x in D, first V Y 0 x)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => (R + ‖TauCeti.traceCLM ℝ Space‖*R/2) * ‖Y x‖^2)
    (Eventually.of_forall fun n => ?_) ?_ ((square_int y).const_mul _) ?_
  · exact (first_integrable k m y (continuousOn_const (c:=(0:ℝ)))
      (fun _ _ => (c n).contDiffAt)).aestronglyMeasurable
  · filter_upwards [b] with n j
    filter_upwards [ae_restrict_mem m] with x hx
    exact first_bound (j x hx) Y
  filter_upwards [ae_restrict_mem m] with x hx
  have h := l x hx
  simp only [first,fieldDiv,← trace_eq_div]
  have e : Continuous (fun A : Matrix =>
      ⟪A (Y x),Y x⟫ - total Y 0 x * TauCeti.traceCLM ℝ Space A) :=
    ((continuous_id.clm_apply continuous_const).inner continuous_const).sub
      (continuous_const.mul (TauCeti.traceCLM ℝ Space).continuous)
  exact (e.tendsto _).comp h

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
