/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditMoved
public import PlasmaLean.Design.CircularMovingGraphWallSide

/-! # Local first-order control of the two plasma operators -/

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

variable {D : Set Space} {B Z : Space → Space}

theorem energy_nonneg (Z : Space → Space) : 0 ≤ motionEnergy Z :=
  integral_nonneg (density_nonneg Z)

theorem density_bounds (Z : Space → Space) (x : Space) :
    ‖Z x‖ ≤ √(density Z x) ∧ ‖fderiv ℝ Z x‖ ≤ √(density Z x) ∧
      ‖fieldDiv Z x‖ ≤ ‖divergenceCLM‖ * √(density Z x) := by
  have h : ‖fderiv ℝ Z x‖ ≤ √(density Z x) := Real.le_sqrt_of_sq_le
    (le_add_of_nonneg_right (sq_nonneg _))
  refine ⟨Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _)),h,?_⟩
  rw [WallPath.trace_eq,Function.comp_apply]
  exact (divergenceCLM.le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

theorem background_bound (s : WallPath.Side D B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ D, DifferentiableAt ℝ B x ∧ ‖B x‖ ≤ M ∧ ‖fderiv ℝ B x‖ ≤ M := by
  obtain ⟨Ω,o,b,c⟩ := s.ext
  have f := (c.continuousOn_fderiv_of_isOpen o le_rfl).mono b
  obtain ⟨M,u⟩ := s.cp.exists_bound_of_continuousOn (s.cont.norm.add f.norm)
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro x h
  have g : ‖B x‖ + ‖fderiv ℝ B x‖ ≤ |M| :=
    (le_abs_self _).trans ((u x (subset_closure h)).trans (le_abs_self _))
  exact ⟨(c.contDiffAt (o.mem_nhds (b (subset_closure h)))).differentiableAt one_ne_zero,
    (le_add_of_nonneg_right (norm_nonneg _)).trans g,
    (le_add_of_nonneg_left (norm_nonneg _)).trans g⟩

theorem frozen_pointwise (s : WallPath.Side D B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Z : Space → Space, ContDiff ℝ 1 Z → ∀ x ∈ D,
      ‖frozen Z B x‖ ≤ M * √(density Z x) := by
  obtain ⟨L,p,h⟩ := background_bound s
  refine ⟨(2+‖divergenceCLM‖)*L,by positivity,?_⟩
  intro Z c x hx
  obtain ⟨a,b,d⟩ := density_bounds Z x
  obtain ⟨e,f,g⟩ := h x hx
  have t := WallPath.transport_eq (c.differentiable one_ne_zero x) e (s.div x hx)
  rw [eq_sub_of_add_eq t.symm,WallPath.transport]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (norm_sub_le _ _) ((fderiv ℝ B x).le_opNorm _)).trans
  rw [norm_smul]
  refine (add_le_add (add_le_add (((fderiv ℝ Z x).le_opNorm _).trans
      (mul_le_mul b f (norm_nonneg _) (by positivity))) (mul_le_mul d f (norm_nonneg _)
        (by positivity))) (mul_le_mul g a (norm_nonneg _) p)).trans_eq ?_
  ring

theorem field_budget {E : Type} [NormedAddCommGroup E] {F : Space → E}
    (c : ContDiff ℝ 1 Z) (k : HasCompactSupport Z) (md : MeasurableSet D)
    (m : MemLp F 2 (volume.restrict D)) {L : ℝ}
    (h : ∀ x ∈ D, ‖F x‖ ≤ L * √(density Z x)) :
    (∫ x in D, ‖F x‖^2) ≤ L^2 * motionEnergy Z := by
  have ig := density_integrable c k
  have e : (∫ x in D, density Z x) ≤ motionEnergy Z :=
    setIntegral_le_integral ig (Eventually.of_forall (density_nonneg Z))
  apply le_trans _ (mul_le_mul_of_nonneg_left e (sq_nonneg _))
  rw [← integral_const_mul]
  apply setIntegral_mono_on (memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable |>.mp m)
    ((ig.integrableOn).const_mul _) md
  intro x hx
  exact (pow_le_pow_left₀ (norm_nonneg _) (h x hx) 2).trans_eq (by
    rw [mul_pow,Real.sq_sqrt (density_nonneg Z x)])

theorem costs (s : WallPath.Side D B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ Z : Space → Space, ContDiff ℝ 1 Z → HasCompactSupport Z →
      Load.energy D (frozen Z B) ≤ M * motionEnergy Z ∧
      (∫ x in D, fieldDiv Z x ^ 2) ≤ ‖divergenceCLM‖^2 * motionEnergy Z ∧
      Load.energy D Z ≤ motionEnergy Z := by
  obtain ⟨L,_,h⟩ := frozen_pointwise s
  obtain ⟨Ω,o,b,c⟩ := s.ext
  refine ⟨L^2,sq_nonneg _,?_⟩
  intro Z r k
  refine ⟨field_budget r k s.md (frozen_local_mem s.cp o b r c) (h Z r),?_,?_⟩
  · simpa only [Real.norm_eq_abs,sq_abs] using field_budget r k s.md
      (mem s.cp (continuous_fieldDiv r)) (fun x _ => (density_bounds Z x).2.2)
  simpa only [Load.energy,one_pow,one_mul] using field_budget r k s.md (mem s.cp r.continuous)
    (L:=1) (fun x _ => by rw [one_mul]; exact (density_bounds Z x).1)

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
