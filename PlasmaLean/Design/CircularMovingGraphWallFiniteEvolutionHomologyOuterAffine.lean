/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterHistory

/-! # The normal trace detects all translations and dilations -/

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

namespace Evolution

open Material WallVacuum

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace Affine

variable {S z : ℝ → ℝ → ℝ}
variable {d e : ℝ × Space} {c : Space}


/-- A translation and a dilation, in displacement coordinates. -/
def change (d : ℝ × Space) (x : Space) := d.1 • x + d.2

def move (d : ℝ × Space) (x : Space) := (1+d.1) • x + d.2

theorem move_eq (d : ℝ × Space) (x : Space) : move d x = x + change d x := by
  rw [move,change,add_smul,one_smul,add_assoc]

theorem smooth (d : ℝ × Space) : ContDiff ℝ 2 (change d) :=
  (contDiff_id.const_smul _).add contDiff_const

theorem zero_of_tangent (h : EmbeddedTorus S z)
    (a : ∀ x, ∃ v, fderiv ℝ (Forms.torusMap S z) x v =
      change d (Forms.torusMap S z x)) : d = 0 := by
  let E := Forms.torusMap S z
  have k := h.periodicTorus.isCompact_range_torusMap
  have g := h.contDiff_torusMap.differentiable (by norm_num)
  by_cases b : d.1 = 0
  · let f := innerSL ℝ d.2
    obtain ⟨_,⟨x,rfl⟩,m⟩ := k.exists_isMaxOn (range_nonempty E) f.continuous.continuousOn
    have r : IsMaxOn (f ∘ E) univ x := fun y _ => m (mem_range_self y)
    have j := (r.isLocalMax univ_mem).hasFDerivAt_eq_zero
      (f.hasFDerivAt.comp x (g x).hasFDerivAt)
    obtain ⟨v,y⟩ := a x
    have n : ⟪d.2,fderiv ℝ E x v⟫ = 0 := congrArg (fun L : Plane →L[ℝ] ℝ => L v) j
    rw [show fderiv ℝ E x v = _ from y,change,b,zero_smul,zero_add] at n
    exact Prod.ext b (inner_self_eq_zero.mp n)
  obtain ⟨_,⟨x,rfl⟩,m⟩ := k.exists_isMaxOn (range_nonempty E)
    (smooth d).continuous.norm.continuousOn
  let f := innerSL ℝ (change d (E x))
  have r : IsMaxOn (f ∘ change d ∘ E) univ x := by
    intro y _
    change ⟪change d (E x),change d (E y)⟫ ≤ ⟪change d (E x),change d (E x)⟫
    rw [real_inner_self_eq_norm_sq]
    have j : ‖change d (E y)‖ ^ 2 ≤ ‖change d (E x)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (m (mem_range_self y)) 2
    nlinarith only [j,norm_sub_sq_real (change d (E x)) (change d (E y)),
      sq_nonneg ‖change d (E x) - change d (E y)‖]
  have i : HasFDerivAt (change d ∘ E) (d.1 • fderiv ℝ E x) x :=
    ((g x).hasFDerivAt.const_smul d.1).add_const _
  have j := (r.isLocalMax univ_mem).hasFDerivAt_eq_zero (f.hasFDerivAt.comp x i)
  obtain ⟨v,y⟩ := a x
  have n : ⟪change d (E x),d.1 • fderiv ℝ E x v⟫ = 0 :=
    congrArg (fun L : Plane →L[ℝ] ℝ => L v) j
  rw [show fderiv ℝ E x v = change d (E x) from y,real_inner_smul_right] at n
  have p := inner_self_eq_zero.mp ((mul_eq_zero.mp n).resolve_left b)
  obtain ⟨w,hw,q⟩ := (torus_nontrivial h).exists_ne (E x)
  have m₀ : ‖change d w‖ ≤ ‖change d (E x)‖ := m hw
  rw [p,norm_zero] at m₀
  have e : d.1 • w + d.2 = d.1 • E x + d.2 :=
    (norm_eq_zero.mp (le_antisymm m₀ (norm_nonneg _))).trans p.symm
  exact (q (smul_right_injective _ b (add_right_cancel e))).elim

end Affine

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
