/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularWindow

/-! # Exact characteristic derivative of the shifted test -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

variable {F G : Phase → ℝ} {s ε e : ℝ} {X : ℝ → Phase → ℝ}


theorem split_derivative {φ : ℝ × Point → ℝ} {y : Point} {v : ℝ}
    (a : DifferentiableAt ℝ φ (s,y))
    (h : HasDerivAt (fun t => φ (t,y)) v s) (w : Point) :
    fderiv ℝ φ (s,y) (1,w) = v + fderiv ℝ (fun x => φ (s,x)) y w := by
  have d := a.hasFDerivAt
  have j := d.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))
  have u := d.comp y ((hasFDerivAt_const (𝕜:=ℝ) s y).prodMk (hasFDerivAt_id _))
  have i : fderiv ℝ (fun x => φ (s,x)) y = _ := u.fderiv
  rw [show (1,w) = ((1,0):ℝ × Point) + (0,w) by simp,
    map_add,h.unique j |>.symm,i]
  rfl

theorem stream_split {χ : Weight}
    (c : ∀ i, ContDiff ℝ 1 (χ i))
    (h : ∀ z, HasDerivAt (fun t => eval χ t z) (G z) s)
    (e : ℝ) (D H : Flight.Field) :
    eval (stream masses (charges e) D H χ) s =
      G + advect e (D.val s) (H.val s) (eval χ s) := by
  funext z
  exact split_derivative (φ:=χ z.2.1) (y:=(z.1,z.2.2))
    ((c z.2.1).differentiable (by simp) _) (h z)
      (drift e (D.val s) (H.val s) z)

theorem advect_linear (a : TestProfile F) (b : TestProfile G) (s e : ℝ)
    (D H : Space → Space) :
    advect e D H (F+s • G) = advect e D H F + s • advect e D H G := by
  funext z
  have i := (a.smooth z.2.1).differentiable (by simp) (z.1,z.2.2)
  have j := (b.smooth z.2.1).differentiable (by simp) (z.1,z.2.2)
  have h : slot (F+s • G) z.2.1 = slot F z.2.1 + s • slot G z.2.1 := rfl
  rw [advect,derivative,h,fderiv_add i (j.const_smul s),fderiv_const_smul j]
  rfl

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
