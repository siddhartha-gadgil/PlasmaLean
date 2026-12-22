/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallCellChange
public import PlasmaLean.Design.CircularWallCutStack

/-! # Vacuum energy pairing in reference coordinates -/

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

theorem reference_pair {e : BoxPoint ≃L[ℝ] Space} (pres : MeasurePreserving e volume volume)
    {h : ℝ} {P Q : BoxPoint → Space} {Y B X : Space → Space} {J : Space → ℝ}
    {W Z : BoxPoint → BoxPoint}
    (reg : ∀ x ∈ openCell h, DifferentiableAt ℝ P x)
    (inj : InjOn P (openCell h))
    (ref : ∀ x ∈ openCell h, fderiv ℝ P x (W x) = boxJac e P x • Y (P x))
    (mov : ∀ x ∈ openCell h, fderiv ℝ Q x (Z x) = boxJac e P x • J (P x) • B (P x))
    (matchQ : ∀ x ∈ openCell h, X (P x) = Y (Q x))
    (pair : chartPair h Y Q Z = chartPair h Y P W) :
    (∫ y in P '' openCell h, J y * inner ℝ (B y) (X y)) =
      ∫ y in P '' openCell h, ‖Y y‖^2 := by
  have ms : MeasurableSet (openCell h) :=
    measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [cell_change pres ms reg inj,cell_change pres ms reg inj]
  rw [chartPair_open,chartPair_open] at pair
  refine Eq.trans (setIntegral_congr_fun ms ?_) (pair.trans (setIntegral_congr_fun ms ?_))
  · intro x hx
    dsimp only
    rw [mov x hx,real_inner_smul_right,real_inner_smul_right,matchQ x hx,real_inner_comm (B _)]
  · intro x hx
    dsimp only
    rw [ref x hx,real_inner_smul_right,real_inner_self_eq_norm_sq]

end Persist

end PlasmaLean.Circular.Construction.Flow
