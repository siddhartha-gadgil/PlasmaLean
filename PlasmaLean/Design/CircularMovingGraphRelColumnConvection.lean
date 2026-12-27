/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelColumnAverageRotate
public import PlasmaLean.Design.CircularMovingGraphRelColumnDivergence

/-! # Transport of a compact average by a bounded velocity field -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
open Fields MeasureTheory Set Filter Topology

open Metric Real
open scoped NNReal
open scoped Interval
open MaxwellGroup Flight Flight.Species
open scoped ENNReal

namespace Column

open Metric
open scoped RealInnerProductSpace ContDiff
open Rel.Kernel Rel.Kernel.Local

open Kernel.Local.Reaction Planar

namespace Change

variable {V : Y → Y} {F k : Y → ℝ}

def flowPair (F k : Y → ℝ) (V : Y → Y) (x y : Y) :=
  F y * fderiv ℝ k (x-y) (V y)

def convection (F k : Y → ℝ) (V : Y → Y) (x : Y) :=
  ∫ y, flowPair F k V x y

structure Limited (V : Y → Y) : Prop where
  meas : Measurable V
  bound : ∃ C : ℝ, ∀ y, ‖V y‖ ≤ C

theorem limited_velocity (e : ℝ) (i : Fin 6) {A : ℝ} {E B : ℝ → Space}
    (m : Measurable E) (n : Measurable B) (a : ∀ x, ‖E x‖ ≤ A) (b : ∀ x, ‖B x‖ ≤ A) :
    Limited (velocityField e E B i) :=
  ⟨velocity_meas e i m n,_,velocity_bound e i a b⟩

theorem flowPair_int (j : LocallyIntegrable F volume) (c : ContDiff ℝ 1 k)
    (s : HasCompactSupport k) (v : Limited V) (x : Y) :
    Integrable (flowPair F k V x) := by
  obtain ⟨C,h⟩ := v.bound
  have d := c.continuous_fderiv one_ne_zero
  have z := (s.fderiv ℝ).norm
  have r : LocallyIntegrable (fun y => ‖F y‖) volume := by
    intro y
    obtain ⟨K,m,i⟩ := j y
    exact ⟨K,m,i.norm⟩
  have l := sweep_int r d.norm z x
  have m : Measurable (fun y => fderiv ℝ k (x-y) (V y)) :=
    (show Continuous (fun y : (Y →L[ℝ] ℝ) × Y => y.1 y.2) by fun_prop).measurable.comp
      ((d.measurable.comp (measurable_const.sub measurable_id)).prodMk v.meas)
  refine (l.mul_const C).mono' (j.aestronglyMeasurable.mul m.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [flowPair,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (((fderiv ℝ k (x-y)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h y) (norm_nonneg _))) (norm_nonneg _)

theorem rectangle_deriv (a b : ℝ) (x u : Y) :
    fderiv ℝ (rectangle a b) x u =
      deriv (bump a) x.1 * u.1 * bump b x.2 +
      bump a x.1 * fderiv ℝ (bump b) x.2 u.2 := by
  have t := (((bump_smooth a).differentiable (by simp) _).hasFDerivAt.comp x
    (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt).mul
    (((bump_smooth b).differentiable (by simp) _).hasFDerivAt.comp x
      (ContinuousLinearMap.snd ℝ ℝ Space).hasFDerivAt)
  unfold rectangle
  erw [t.fderiv]
  have v : fderiv ℝ (bump a) x.1 u.1 = u.1 * deriv (bump a) x.1 := by
    have r := (fderiv ℝ (bump a) x.1).map_smul u.1 (1:ℝ)
    rw [smul_eq_mul,mul_one] at r
    exact r
  simp [v]
  ring

end Change

end Column

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild
