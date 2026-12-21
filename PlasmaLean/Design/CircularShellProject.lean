/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellTangent
public import PlasmaLean.Design.CircularGradientPeriods
public import PlasmaLean.Design.CircularGermPeriodic

/-! # Surface projection of a field with a prescribed pullback -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Filter Topology Fields Real Axis

open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract CircleEquation

open scoped RealInnerProductSpace
open PlasmaLean.Circular.CoilControl.Newton

variable {Y : Plane → Space} {F : Plane → ℝ} {W : Space → Space}

theorem project_error (imm : ∀ q, Function.Injective (fderiv ℝ Y q))
    (pot : ∀ q v, ⟪W (Y q),fderiv ℝ Y q v⟫ = fderiv ℝ F q v) (q : Plane) :
    let X := surfaceGrad Y F
    (∀ v, ‖X q - W (Y q)‖ ≤ ‖W (Y q) - fderiv ℝ Y q v‖) ∧
    ‖X q‖^2 = ‖W (Y q)‖^2 - ‖X q-W (Y q)‖^2 := by
  intro X
  obtain ⟨⟨u,hu⟩,dual⟩ := surfaceGrad_spec (F := F) (imm q)
  change fderiv ℝ Y q u = X q at hu
  have orth (v : Plane) : ⟪W (Y q) - X q, fderiv ℝ Y q v⟫ = 0 := by
    rw [inner_sub_left,pot, show ⟪X q, fderiv ℝ Y q v⟫ = _ from dual v,sub_self]
  have eq (v : Plane) : ‖W (Y q) - fderiv ℝ Y q v‖^2 =
      ‖X q-W (Y q)‖^2 + ‖X q-fderiv ℝ Y q v‖^2 := by
    have h := orth (u-v)
    rw [map_sub,hu] at h
    rw [show W (Y q) - fderiv ℝ Y q v = (W (Y q)-X q)+(X q-fderiv ℝ Y q v) by abel,
      norm_add_sq_real,h,norm_sub_rev (W (Y q)) (X q)]
    ring
  constructor
  · intro v
    nlinarith [eq v,sq_nonneg ‖X q - fderiv ℝ Y q v‖, norm_nonneg (W (Y q) - fderiv ℝ Y q v)]
  · have e := eq 0
    rw [map_zero, sub_zero,sub_zero] at e
    linarith

theorem project_regular {m : ℝ} (ay : AnalyticOnNhd ℝ Y univ)
    (af : AnalyticOnNhd ℝ F univ) (imm : ∀ q, Function.Injective (fderiv ℝ Y q))
    (yx : ∀ x t, Y (x+2*π,t) = Y (x,t)) (yu : ∀ x t, Y (x,t+2*π) = Y (x,t))
    (fx : ∀ x t, F (x+2*π,t) = F (x,t)) (fu : ∀ x t, F (x,t+2*π) = F (x,t)+m) :
    let X := surfaceGrad Y F
    AnalyticOnNhd ℝ X univ ∧ (∀ x t, X (x+2*π,t) = X (x,t)) ∧
    (∀ x t, X (x,t+2*π) = X (x,t)) ∧ (∀ q, X q ∈ Set.range (fderiv ℝ Y q)) ∧
    ∀ q v, ⟪X q,fderiv ℝ Y q v⟫ = fderiv ℝ F q v := by
  obtain ⟨px,pu⟩ := surfaceGrad_periodic yx yu fx fu
  exact ⟨gradient_analytic ay af imm,px,pu,fun q => (surfaceGrad_spec (F := F) (imm q)).1,
    fun q => (surfaceGrad_spec (F := F) (imm q)).2⟩

end PlasmaLean.Circular.Construction.Flow.Persist
