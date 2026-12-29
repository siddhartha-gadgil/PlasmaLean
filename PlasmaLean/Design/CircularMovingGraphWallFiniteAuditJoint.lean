/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteAuditPair

/-! # Simultaneous first derivative bound in the fixed collars -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open Metric PhaseData CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace ContDiff
open CurvedFace Frequency
namespace WallPath.Nonlinear

namespace Audit
open FiniteLift WallVacuum

variable {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {U J D K W : Set Space} {l μ p q b C : ℝ} {j : Jet K 0}
    {A M G F : Map3} {H : Space → Space}
    {v : TraceVacuum l j A M G F} (u : WallData v H μ p q b i o U J D W Ψ C)
variable {V X Y Z : Space → Space} {f g : Label}

variable {γ h L : ℝ}

variable {T S Φ : Space ≃ₜ Space}

namespace Collars

/-- This bound holds with both cutoff scales and both constants
fixed before any smallness assumption on the two labels. -/
theorem joint (t : Collars Ψ i o W) (h : RegularMove Ψ) :
    ∃ M ≥ (0:ℝ), ∃ N ≥ (0:ℝ), ∀ f g : Label, FiniteLift.Regular f → FiniteLift.Regular g →
      let Z := t.lift (f,g)
      ContDiff ℝ 2 Z ∧ HasCompactSupport Z ∧
        WallMotion i o Ψ W f g Z Z Z ∧
        (∀ q, Z (movedPoint Ψ i q) = f q • movedNormal Ψ i q) ∧
        (∀ q, Z (movedPoint Ψ o q) = g q • movedNormal Ψ o q) ∧
        ∀ y, ‖Z y‖ + ‖fderiv ℝ Z y‖ ≤ M * size 1 f + N * size 1 g := by
  obtain ⟨M,pM,first⟩ := t.first.cost h
  obtain ⟨N,pN,second⟩ := t.second.cost h
  refine ⟨M,pM,N,pN,fun f g hf hg => ?_⟩
  let X := t.first.lift f
  let Y := t.second.lift g
  have cx := t.first.smooth h hf
  have cy := t.second.smooth h hg
  have sx := t.first.support h hf.periodic
  have sy := t.second.support h hg.periodic
  have kx : HasCompactSupport X := (t.first.compact h).of_isClosed_subset (isClosed_tsupport _) sx
  have ky : HasCompactSupport Y := (t.second.compact h).of_isClosed_subset (isClosed_tsupport _) sy
  have wi (q) : (X+Y) (movedPoint Ψ i q) = f q • movedNormal Ψ i q := by
    rw [← tube_zero]
    have z := t.inner hf.periodic hg.periodic (r := 0) (by simpa using t.first.window.rOut_pos.le) q
    have one : t.first.window 0 = 1 := t.first.window.one_of_mem_closedBall
      (by simpa [mem_closedBall] using t.first.window.rIn_pos.le)
    rw [one,one_smul] at z
    exact z
  have wo (q) : (X+Y) (movedPoint Ψ o q) = g q • movedNormal Ψ o q := by
    rw [← tube_zero]
    have z := t.outer hf.periodic hg.periodic (r := 0) (by simpa using t.second.window.rOut_pos.le) q
    have one : t.second.window 0 = 1 := t.second.window.one_of_mem_closedBall
      (by simpa [mem_closedBall] using t.second.window.rIn_pos.le)
    rw [one,one_smul] at z
    exact z
  refine ⟨cx.add cy,kx.add ky,?_,wi,wo,fun y => ?_⟩
  · have c : ContDiff ℝ 1 (X+Y) := (cx.add cy).of_le (by norm_num)
    have a : tsupport (X+Y) ⊆ W :=
      (tsupport_add X Y).trans ((union_subset_union sx sy).trans t.inside)
    change WallMotion i o Ψ W f g (X+Y) (X+Y) (X+Y)
    refine ⟨c,c,c,a,?_,?_,?_,?_⟩ <;> intro x <;>
      simp only [wi,wo,real_inner_smul_left,real_inner_self_eq_norm_sq,h.normal_unit,
        one_pow,mul_one]
  change ‖(X+Y) y‖ + ‖fderiv ℝ (X+Y) y‖ ≤ _
  rw [Pi.add_apply,fderiv_add ((cx.differentiable (by norm_num)) y)
    ((cy.differentiable (by norm_num)) y)]
  exact (add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans
    ((add_add_add_comm _ _ _ _).le.trans (add_le_add (first f hf y) (second g hg y)))

end Collars

end Audit
end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
