/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallTrialShellEndpoints
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! # Minimum energy for a Hilbert space with fixed test pairings -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist
open Set Fields Real Axis
open PolynomialField Vacuum Design.RationalStellarator Rotation
open Harmonic Control Forms Contract
open PlasmaLean.Circular.CoilControl.Newton

open scoped ComplexConjugate

open MeasureTheory


open scoped InnerProductSpace

theorem hilbert_min {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (S : Set E) (b : E) :
    ∃ v : E, (∀ w ∈ S, inner ℝ v w = inner ℝ b w) ∧
      (∀ z : E, (∀ w ∈ S, inner ℝ z w = 0) → inner ℝ v z = 0) ∧
      ∀ u : E, (∀ w ∈ S, inner ℝ u w = inner ℝ b w) → ‖u‖^2 = ‖v‖^2 + ‖u-v‖^2 := by
  let K := (Submodule.span ℝ S)ᗮ
  let v := b - K.starProjection b
  have pair (w : E) (hw : w ∈ S) : inner ℝ v w = inner ℝ b w := by
    unfold v
    rw [inner_sub_left,Submodule.inner_left_of_mem_orthogonal
      (Submodule.subset_span hw) (K.starProjection_apply_mem b),sub_zero]
  have ort (z : E) (hz : ∀ w ∈ S, inner ℝ z w = 0) : inner ℝ v z = 0 := by
    have incl : Submodule.span ℝ S ≤ (ℝ ∙ z)ᗮ :=
      Submodule.span_le.mpr fun w hw => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hz w hw)
    have zk : z ∈ K := fun w hw =>
      Submodule.mem_orthogonal_singleton_iff_inner_left.mp (incl hw)
    exact Submodule.inner_left_of_mem_orthogonal zk
      (Submodule.sub_starProjection_mem_orthogonal (K := K) b)
  refine ⟨v,pair,ort,fun u hu => ?_⟩
  have h : inner ℝ v (u-v) = 0 :=
    ort _ fun w hw => by rw [inner_sub_left,hu w hw,pair w hw,sub_self]
  simpa only [add_sub_cancel,sq] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero v (u-v) h

end PlasmaLean.Circular.Construction.Flow.Persist
