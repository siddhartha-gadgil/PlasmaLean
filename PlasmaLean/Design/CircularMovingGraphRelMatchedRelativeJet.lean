/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedInverse

/-! # Moderate derivatives of a logarithm from relative derivative bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Edge

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {Ω : Set E} {f : E → F} {g : E → G}

variable {a : E → ℝ}

/-- Successive fixed directional derivatives. -/
def chain (a : E → ℝ) : List E → E → ℝ
  | [] => a
  | v :: w => fun x => fderiv ℝ (chain a w) x v

theorem smooth_chain (h : ContDiff ℝ ∞ a) (w : List E) :
    ContDiff ℝ ∞ (chain a w) := by
  induction w with
  | nil => exact h
  | cons v w ih =>
    exact (contDiff_infty_iff_fderiv.mp ih).2.clm_apply contDiff_const

/-- It suffices to estimate each derivative of the original mass,
divided once by the mass. No bounds on derivatives of this ratio
are required. -/
def Relative (Ω : Set E) (a : E → ℝ) :=
  ∀ w : List E, Growth Ω (fun x => chain a w x / a x)

theorem Relative.ratio (o : IsOpen Ω) (s : ContDiff ℝ ∞ a) (p : ∀ x ∈ Ω, a x ≠ 0)
    (h : Relative Ω a) (w : List E) : Moderate Ω (fun x => chain a w x / a x) := by
  intro n
  induction n generalizing w with
  | zero => exact h w
  | succ n ih =>
    have d (w : List E) (x : E) := (smooth_chain s w).differentiable (by simp) x
    refine ⟨h w,?_,?_⟩
    · intro x hx
      simp only [div_eq_mul_inv]
      exact (d w x).mul ((s.differentiable (by simp) x).inv (p x hx))
    intro v
    apply ((ih (v :: w)).sub o ((ih w).mul o (ih [v]))).congr o
    intro x hx
    dsimp only [chain]
    have t := (hasDerivAt_inv (p x hx)).comp_hasFDerivAt x
      (s.differentiable (by simp) x).hasFDerivAt
    simp only [div_eq_mul_inv]
    erw [((d w x).hasFDerivAt.mul t).fderiv]
    simp [smul_eq_mul]
    ring

theorem Relative.log (o : IsOpen Ω) (s : ContDiff ℝ ∞ a) (p : ∀ x ∈ Ω, a x ≠ 0)
    (h : Relative Ω a) (g : Growth Ω (fun x => Real.log (a x))) :
    Moderate Ω (fun x => Real.log (a x)) := by
  intro n
  cases n with
  | zero => exact g
  | succ n =>
    have d := s.differentiable (by simp)
    refine ⟨g,fun x hx => (d x).log (p x hx),?_⟩
    intro v
    apply (h.ratio o s p [v] n).congr o
    intro x hx
    dsimp only [chain]
    rw [((d x).hasFDerivAt.log (p x hx)).fderiv]
    simp [div_eq_mul_inv,mul_comm]

end Edge

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
