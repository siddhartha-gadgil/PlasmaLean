/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingFrequencyReal

/-! # Operator norm control of translated matrix entries -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Frequency
open Set Filter Topology
open scoped RealInnerProductSpace


variable {X Y U V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}

/-- Evaluation at a fixed test vector commutes with differentiation. -/
theorem iterated_eval {F : ℝ → X →L[ℝ] Y} {s : ℝ}
    (c : ContDiffAt ℝ n F s) (x : X) :
    iteratedDeriv n (fun t => F t x) s = iteratedDeriv n F s x := by
  induction n generalizing F with
  | zero => simp
  | succ n ih =>
    have cd : ContDiffAt ℝ n (deriv F) s := c.derivWithin (by simp)
    have eq : deriv (fun t => F t x) =ᶠ[𝓝 s] fun t => deriv F t x := by
      filter_upwards [c.eventually (by simp)] with t ht
      have d := (ht.differentiableAt (by simp)).hasDerivAt
      simpa using (d.clm_apply (hasDerivAt_const t x)).deriv
    rw [iteratedDeriv_succ',iteratedDeriv_succ',eq.iteratedDeriv_eq n,ih cd]

theorem operator_bound_at {F : ℝ → X →L[ℝ] Y →L[ℝ] ℂ} {s : ℝ}
    (c : ContDiffAt ℝ n F s) (x : X) (y : Y) :
    ‖iteratedDeriv n (fun t => F t x y) s‖ ≤ ‖iteratedDeriv n F s‖ * ‖x‖ * ‖y‖ := by
  have cx : ContDiffAt ℝ n (fun t => F t x) s := c.clm_apply contDiffAt_const
  rw [iterated_eval cx,iterated_eval c]
  exact (((iteratedDeriv n F s) x).le_opNorm y).trans
    (mul_le_mul_of_nonneg_right ((iteratedDeriv n F s).le_opNorm x) (norm_nonneg y))

theorem operator_bound {F : ℝ → X →L[ℝ] Y →L[ℝ] ℂ}
    (c : ContDiff ℝ n F) (x : X) (y : Y) :
    ‖iteratedDeriv n (fun t => F t x y) 0‖ ≤ ‖iteratedDeriv n F 0‖ * ‖x‖ * ‖y‖ :=
  operator_bound_at c.contDiffAt x y

theorem operator_comp_bound {A : ℝ → X →L[ℝ] U} {B : ℝ → Y →L[ℝ] V}
    (T : U →L[ℝ] V →L[ℝ] ℂ) {s : ℝ}
    (ca : ContDiffAt ℝ n A s) (cb : ContDiffAt ℝ n B s) (x : X) (y : Y) :
    ‖iteratedDeriv n (fun t => T (A t x) (B t y)) s‖ ≤
      ‖iteratedDeriv n (fun t => T.bilinearComp (A t) (B t)) s‖ * ‖x‖ * ‖y‖ := by
  let L : (Y →L[ℝ] V) →L[ℝ] (V →L[ℝ] ℂ) →L[ℝ] Y →L[ℝ] ℂ := (ContinuousLinearMap.compL ℝ Y V ℂ).flip
  have hL : ContDiffAt ℝ n (fun t => L (B t)) s := by
    have cL : ContDiff ℝ n L := ContinuousLinearMap.contDiff _
    exact cL.contDiffAt.comp s cb
  have ct := hL.clm_comp ((contDiffAt_const (c := T)).clm_comp ca)
  have eq : (fun t => T.bilinearComp (A t) (B t)) =
      (fun t => (L (B t)).comp (T.comp (A t))) := by
    funext t
    ext x y
    rfl
  rw [eq]
  exact operator_bound_at ct x y

end PlasmaLean.Circular.Construction.Flow.Persist.Frequency
