/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallL2Traces

/-! # Tangential projection of general one-sided C¹ data -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

namespace Persist.GraphMetric.WallL2

open CoilControl SmoothBoundary Frequency CurvedFace Fields.QSRank
open scoped Classical ComplexConjugate RealInnerProductSpace ContDiff ENNReal

variable {i o : CurvedFace} {X Y Z : Space → Space}
    {A B K N : Map3} {δ ε l m n : ℝ} {Ψ : Space ≃ₜ Space} {W : Set Space}

/-- A representative of the inward normal on the moved face. Only
its restriction to this face will ever be evaluated. -/
def atNormal (i : CurvedFace) (Ψ : Space ≃ₜ Space) (y : Space) :=
  if p : ∃ q, movedPoint Ψ i q = y then movedNormal Ψ i p.choose else 0

theorem atNormal_apply (i : CurvedFace) (Ψ : Space ≃ₜ Space) (q : Plane) :
    atNormal i Ψ (movedPoint Ψ i q) = movedNormal Ψ i q := by
  have p : ∃ x, movedPoint Ψ i x = movedPoint Ψ i q := ⟨q,rfl⟩
  rw [atNormal,dite_eq_left p]
  exact movedNormal_descends Ψ i _ _ (Ψ.injective p.choose_spec)

/-- Extend the second fundamental form to all vectors by orthogonal
projection. The formula uses no ambient derivatives of the traces. -/
def projected (i : CurvedFace) (Ψ : Space ≃ₜ Space) (X : Space → Space) (y : Space) :=
  X y - ⟪X y,atNormal i Ψ y⟫ • atNormal i Ψ y

theorem projected_apply (q : Plane) :
    projected i Ψ X (movedPoint Ψ i q) =
      X (movedPoint Ψ i q) - ⟪X (movedPoint Ψ i q),movedNormal Ψ i q⟫ • movedNormal Ψ i q := by
  rw [projected,atNormal_apply]

theorem projected_smooth (c : ContDiff ℝ 2 Ψ) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    (a : ContDiff ℝ 1 (X ∘ movedPoint Ψ i)) :
    ContDiff ℝ 1 (projected i Ψ X ∘ movedPoint Ψ i) := by
  have w := (normal i c iv).1
  simp only [Function.comp_def,projected_apply]
  exact a.sub ((a.inner ℝ w).smul w)

theorem projected_tangent (c : ContDiff ℝ 2 Ψ) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    (q : Plane) :
    ∃ v, fderiv ℝ (movedPoint Ψ i) q v = projected i Ψ X (movedPoint Ψ i q) := by
  apply tangent_of_normal_zero (moved_imm i c iv q) ((normal i c iv).2 q) (perp i c iv q)
  rw [projected_apply,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    (normal i c iv).2,one_pow,mul_one,sub_self]

theorem projected_of_tangent (c : ContDiff ℝ 2 Ψ) (iv : ∀ x, (fderiv ℝ Ψ x).IsInvertible)
    (t : ∀ q, ∃ v, fderiv ℝ (movedPoint Ψ i) q v = X (movedPoint Ψ i q)) :
    projected i Ψ X ∘ movedPoint Ψ i = X ∘ movedPoint Ψ i := by
  funext q
  obtain ⟨v,h⟩ := t q
  rw [Function.comp_apply,Function.comp_apply,projected_apply,← h,perp i c iv,zero_smul,sub_zero]

end Persist.GraphMetric.WallL2
end PlasmaLean.Circular.Construction.Flow
