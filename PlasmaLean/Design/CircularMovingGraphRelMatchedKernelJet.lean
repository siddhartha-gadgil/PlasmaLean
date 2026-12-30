/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedDevice

/-! # An algebra of weighted derivatives of the exponential cutoff -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Edge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q f : E → ℝ}

namespace Mollifier

/-- Every directional derivative of the mollifier belongs to this
class. The polynomial recurrence at the cutoff includes the boundary. -/
inductive Weighted (Q : E → ℝ) : (E → ℝ) → Prop where
  | atom (p : Polynomial ℝ) :
    Weighted Q (fun x => p.eval (Q x)⁻¹ * expNegInvGlue (Q x))
  | mul {a g : E → ℝ} (d : ContDiff ℝ ∞ a) (b : Weighted Q g) :
    Weighted Q (fun x => a x * g x)
  | add {g h : E → ℝ} (a : Weighted Q g) (b : Weighted Q h) :
    Weighted Q (fun x => g x + h x)

theorem Weighted.smooth (c : ContDiff ℝ ∞ Q) (h : Weighted Q f) : ContDiff ℝ ∞ f := by
  induction h with
  | atom p => exact (expNegInvGlue.contDiff_polynomial_eval_inv_mul p).comp c
  | mul a _ i => exact a.mul i
  | add _ _ i j => exact i.add j

theorem Weighted.derivative (c : ContDiff ℝ ∞ Q) (h : Weighted Q f) (v : E) :
    Weighted Q (fun x => fderiv ℝ f x v) := by
  have d {a : E → ℝ} (g : ContDiff ℝ ∞ a) :
      ContDiff ℝ ∞ (fun x => fderiv ℝ a x v) :=
    (contDiff_infty_iff_fderiv.mp g).2.clm_apply contDiff_const
  induction h with
  | atom p =>
    let q := Polynomial.X ^ 2 * (p - Polynomial.derivative p)
    convert (Weighted.atom (Q:=Q) q).mul (d c) using 1
    funext x
    erw [((expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p (Q x)).comp_hasFDerivAt x
      (c.differentiable (by simp) x).hasFDerivAt).fderiv]
    simp [q,mul_comm]
  | @mul a g s b i =>
    convert (i.mul s).add (b.mul (d s)) using 1
    funext x
    erw [((s.differentiable (by simp) x).hasFDerivAt.mul
      ((b.smooth c).differentiable (by simp) x).hasFDerivAt).fderiv]
    simp [mul_comm]
  | @add g k a b i j =>
    convert i.add j using 1
    funext x
    erw [(((a.smooth c).differentiable (by simp) x).hasFDerivAt.add
      ((b.smooth c).differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl

theorem Weighted.words (c : ContDiff ℝ ∞ Q) (h : Weighted Q f) (w : List E) :
    Weighted Q (chain f w) := by
  induction w with
  | nil => exact h
  | cons v w ih => exact ih.derivative c v

theorem Weighted.zero (h : Weighted Q f) {x : E} (p : Q x ≤ 0) : f x = 0 := by
  induction h with
  | atom => simp [expNegInvGlue.zero_of_nonpos p]
  | mul _ _ i => simp [i]
  | add _ _ i j => simp [i,j]

theorem weighted (Q : E → ℝ) : Weighted Q (fun x => expNegInvGlue (Q x)) := by
  simpa using (Weighted.atom (Q:=Q) 1)

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
