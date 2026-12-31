/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastControl

/-! # Full-interval comparison after an arbitrary initial layer -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

/-- The initial time is arbitrary, so the early angular relaxation
can be handled independently of the long-time comparison. -/
theorem shifted_growth {Y : ℝ → ℝ} {K T η s t : ℝ}
    (k : 0 ≤ K) (c : ContinuousOn Y (Icc 0 T))
    (d : ∀ t ∈ Ioo 0 T, ∃ v, HasDerivAt (fun b => Y b ^ 2) v t ∧
      v ≤ (2*K+1) * Y t^2 + 2 * η^2)
    (a : 0 ≤ s) (b : s ≤ t) (l : t ≤ T) :
    Y t ^ 2 ≤ (Y s^2 + 2*η^2)*Real.exp ((2*K+1)*T) := by
  let G := 2*K+1
  let g := fun r : ℝ => (Y r^2 + 2*η^2) * Real.exp (-(G*r))
  have r (x : ℝ) (hx : x ∈ interior (Icc s t)) :
      DifferentiableAt ℝ g x ∧ deriv g x ≤ 0 := by
    rw [interior_Icc] at hx
    obtain ⟨u,y,h⟩ := d x ⟨a.trans_lt hx.1,hx.2.trans_le l⟩
    have z := (y.add_const (2*η^2)).mul (((hasDerivAt_id' x).const_mul G).neg.exp)
    refine ⟨z.differentiableAt,z.deriv.trans_le ?_⟩
    simp only [Pi.neg_apply,mul_one]
    have n : u - G*(Y x^2 + 2*η^2) ≤ 0 := by
      unfold G
      nlinarith only [h,mul_nonneg k (sq_nonneg η)]
    linarith only [mul_nonpos_of_nonpos_of_nonneg n (Real.exp_pos (-(G*x))).le]
  have j := antitoneOn_of_deriv_nonpos (convex_Icc s t)
    (show ContinuousOn g (Icc s t) from
      (((c.mono (Icc_subset_Icc a l)).pow 2).add continuousOn_const).mul
        (show Continuous (fun z => Real.exp (-(G*z))) by fun_prop).continuousOn)
    (fun x hx => (r x hx).1.differentiableWithinAt) (fun x hx => (r x hx).2)
    (left_mem_Icc.mpr b) (right_mem_Icc.mpr b) b
  have w : 0 ≤ G := by unfold G; positivity
  have u : g s ≤ Y s^2 + 2*η^2 :=
    mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg w a)))
  have e := j.trans u
  unfold g at e
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at e
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2*η^2)).trans
    (e.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left l w)) (by positivity)))

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
