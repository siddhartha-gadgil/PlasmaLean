/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackDirection
public import PlasmaLean.Design.CircularStackRank
public import PlasmaLean.Design.CircularStackUnique

/-! # Cauchy uniqueness for an analytic vacuum variation across an immersed face -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open scoped ContDiff Interval

open Vacuum Forms

variable {Ω : Set Space} {B : Space → Space} {S : ℝ × ℝ → Space}

theorem surface_flat (ds : Differentiable ℝ S)
    (imm : ∀ p, Function.Injective (fderiv ℝ S p)) (mem : ∀ p, S p ∈ Ω)
    (an : AnalyticOnNhd ℝ B Ω) (vac : VacuumField Ω B)
    (zero : ∀ p, B (S p) = 0) (n : ℕ) (p : ℝ × ℝ) :
    iteratedFDeriv ℝ n B (S p) = 0 := by
  induction n generalizing B with
  | zero =>
    apply ContinuousMultilinearMap.ext
    intro v
    simp [iteratedFDeriv_zero_apply,zero]
  | succ n ih =>
    have flat (q) : fderiv ℝ B (S q) = 0 := by
      have d := ((an _ (mem q)).differentiableAt.hasFDerivAt.comp q (ds q).hasFDerivAt)
      have e := d.unique ((hasFDerivAt_const (0 : Space) q).congr_of_eventuallyEq
        (Eventually.of_forall zero))
      exact rank_zero _ _ (imm q) (fun v => DFunLike.congr_fun e v)
        (vac.div_eq_zero _ (mem q)) (vac.curl_eq_zero _ (mem q))
    apply ContinuousMultilinearMap.ext
    intro v
    let u := v (Fin.last n)
    let ev := ContinuousLinearMap.apply ℝ Space u
    have z : iteratedFDeriv ℝ n (ev ∘ fderiv ℝ B) (S p) = 0 :=
      ih (analytic_direction an u) (vacuum_direction an vac u)
        (fun q => by simp [flat])
    rw [ev.iteratedFDeriv_comp_left (n := (n : WithTop ℕ∞))
      (an _ (mem p)).fderiv.contDiffAt le_rfl] at z
    rw [iteratedFDeriv_succ_apply_right]
    exact DFunLike.congr_fun z (Fin.init v)

theorem vacuum_unique (conn : IsPreconnected Ω) (ds : Differentiable ℝ S)
    (imm : ∀ p, Function.Injective (fderiv ℝ S p)) (mem : ∀ p, S p ∈ Ω)
    (an : AnalyticOnNhd ℝ B Ω) (vac : VacuumField Ω B)
    (zero : ∀ p, B (S p) = 0) : EqOn B (fun _ => 0) Ω :=
  analytic_flat_unique conn an (mem 0) (fun n => surface_flat ds imm mem an vac zero n 0)

end PlasmaLean.Circular.CoilControl
