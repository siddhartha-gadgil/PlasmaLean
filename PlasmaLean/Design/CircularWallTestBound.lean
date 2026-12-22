/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallFluxShellEndpoints

/-! # Energy bounds for closed test pairings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


variable {D : Set Space} {Y F : Space → Space}

private theorem norm_sq_lift (mf : MemLp F 2 (volume.restrict D)) :
    ‖mf.toLp F‖^2 = ∫ x in D, ‖F x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,shell_inner]
  apply integral_congr_ae
  filter_upwards [mf.coeFn_toLp] with x hx
  rw [hx,real_inner_self_eq_norm_sq]

theorem shell_test_bound (v : ShellL2 D) (mf : MemLp F 2 (volume.restrict D)) :
    (∫ x in D, inner ℝ (v x) (F x))^2 ≤ ‖v‖^2 * (∫ x in D, ‖F x‖^2) := by
  rw [← shell_inner v mf,← norm_sq_lift mf,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v _) 2

theorem test_bound (my : MemLp Y 2 (volume.restrict D)) (mf : MemLp F 2 (volume.restrict D)) :
    (∫ x in D, inner ℝ (Y x) (F x))^2 ≤ (∫ x in D, ‖Y x‖^2) * (∫ x in D, ‖F x‖^2) := by
  have eq : (∫ x in D, inner ℝ (Y x) (F x)) = ∫ x in D, inner ℝ (my.toLp Y x) (F x) := by
    apply integral_congr_ae
    filter_upwards [my.coeFn_toLp] with x hx
    rw [hx]
  rw [eq,← norm_sq_lift my]
  exact shell_test_bound _ mf

theorem RegionField.rate_mem {Φ : ℝ → Space ≃ₜ Space} (a : RegionField D Y) (h : SmoothPath Φ) :
    MemLp (fun x => deriv (fun t => fieldPath Φ Y t x) 0) 2 (volume.restrict D) := by
  obtain ⟨cp,_,U,vac,sub⟩ := a
  let f := Function.uncurry (fieldPath Φ Y)
  have reg (x) (hx : x ∈ closure D) : ContDiffAt ℝ 1 f (0,x) := (h.rates vac x (sub hx)).2
  have c : ContinuousOn (fun x => fderiv ℝ f (0,x)) (closure D) :=
    fun x hx => (((reg x hx).continuousAt_fderiv one_ne_zero).comp
      (f := fun y => ((0:ℝ),y)) (x := x) (by fun_prop)).continuousWithinAt
  apply MemLp.mono_measure (Measure.restrict_mono subset_closure le_rfl)
  apply shell_mem cp
  refine (c.clm_apply (continuousOn_const (c := ((1:ℝ),(0:Space))))).congr ?_
  intro x hx
  exact ((reg x hx).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
    (l := f) (f := fun t : ℝ => (t,x)) 0
    ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x)) |>.deriv

end PlasmaLean.Circular.Construction.Flow.Persist
