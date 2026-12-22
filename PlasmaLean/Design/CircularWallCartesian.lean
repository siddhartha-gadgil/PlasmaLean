/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallVacuumPair

/-! # Volume normalization for Cartesian coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open Filter Topology Module
open scoped RealInnerProductSpace

theorem cart_equiv : ∃ e : BoxPoint ≃L[ℝ] Space, MeasurePreserving e volume volume ∧
    ∀ p : BoxPoint, e p = WithLp.toLp 2 ![p.1,p.2.1,p.2.2] := by
  let a : BoxPoint ≃ₗ[ℝ] (Fin 3 → ℝ) := {
    toFun := fun p => ![p.1,p.2.1,p.2.2]
    invFun := fun v => (v 0,v 1,v 2)
    left_inv := fun _ => rfl
    right_inv := by intro v; funext i; fin_cases i <;> rfl
    map_add' := by intro u v; funext i; fin_cases i <;> rfl
    map_smul' := by intro r v; funext i; fin_cases i <;> rfl }
  let e := (a.trans (WithLp.linearEquiv 2 ℝ _).symm).toContinuousLinearEquiv
  refine ⟨e,?_,fun _ => rfl⟩
  have m : MeasurePreserving a volume volume := by
    have m₁ := (volume_preserving_piFinSuccAbove (n := 2) (fun _ => ℝ) 0).symm
    have m₂ := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (volume_preserving_piFinTwo (fun _ => ℝ)).symm
    refine (m₁.comp m₂).congr a.toContinuousLinearEquiv.continuous.measurable ?_
    filter_upwards with p
    funext i
    fin_cases i <;> rfl
  exact (PiLp.volume_preserving_toLp (Fin 3)).comp m

end PlasmaLean.Circular.Construction.Flow.Persist
