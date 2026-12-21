/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellUniform

/-! # Comparison of two time charts with nearby labels and curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

theorem time_close {G : ℝ × Plane → Space} {k : ℤ} {Y : ℝ → Plane} {Ω δ : ℝ} {A : Set Plane}
    (cy : ContDiff ℝ 1 Y) (cp : IsCompact A)
    (cg : ∀ q ∈ A, ContDiffAt ℝ 1 G (q.2,Y (labelLin k Ω q))) (pd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {ω : ℝ} {Z : ℝ → Plane}, |ω-Ω| < ε →
      ContDiff ℝ 1 Z → (∀ t, dist (Z t) (Y t) < ε ∧ dist (deriv Z t) (deriv Y t) < ε) →
      (∀ q ∈ A, ContDiffAt ℝ 1 G (q.2,Z (labelLin k ω q))) →
      ∀ q ∈ A, ‖timeChart G k ω Z q - timeChart G k Ω Y q‖ ≤ δ ∧
        ‖fderiv ℝ (timeChart G k ω Z) q - fderiv ℝ (timeChart G k Ω Y) q‖ ≤ δ := by
  obtain ⟨ε,pe,sm⟩ := jet_uniform cy cp cg pd
  refine ⟨ε,pe,?_⟩
  intro ω Z near cz close dg q hq
  let t := labelLin k ω q
  let e : Errors := (ω,Z t - Y t,deriv Z t - deriv Y t)
  have m : dist e (Ω,0,0) < ε := by
    simpa only [e,Prod.dist_eq,max_lt_iff,dist_zero_right,← dist_eq_norm,Real.dist_eq]
      using And.intro near (close t)
  have b := (sm e m q hq).le
  rw [Prod.dist_eq,max_le_iff] at b
  rw [time_deriv ((dg q hq).differentiableAt one_ne_zero) (cz.differentiable one_ne_zero _),
    time_deriv ((cg q hq).differentiableAt one_ne_zero) (cy.differentiable one_ne_zero _)]
  simpa only [chartJet,e,t,add_sub_cancel,add_zero,
    dist_eq_norm,timeChart] using b

end Persist

end PlasmaLean.Circular.Construction.Flow
