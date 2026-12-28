/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedMarginalDerivative

/-! # Transverse derivative cancellation in a rotated sheet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace
open Column Sheet
variable (c : Coordinates) {ψ : ℝ × Space → ℝ}

def axisDir := c.O.symm Coordinates.vertical

theorem axis_direction : direction c (0,axisDir c) = (0,1) := by
  rw [direction,axisDir,c.O.apply_symm_apply]
  simp [Coordinates.vertical]

theorem time_direction : direction c (1,0) = (1,0) := by
  simp [direction]

theorem marginal_partials (s : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ) :
    Line.Partials (Function.curry (marginal c ψ))
      (Function.curry (marginal c (component ψ (1,0))))
      (Function.curry (marginal c (component ψ (0,axisDir c)))) := by
  refine ⟨?_,marginal_cont c (component_cont s _) (component_compact k _),
    marginal_cont c (component_cont s _) (component_compact k _)⟩
  intro t x
  have u := marginal_deriv c s k (t,x) (1,0)
  have v := marginal_deriv c s k (t,x) (0,axisDir c)
  rw [time_direction] at u
  rw [axis_direction] at v
  rw [← sub_self t] at u
  rw [← sub_self x] at v
  have i := HasDerivAt.comp t (h:=fun r => r-t) u ((hasDerivAt_id' t).sub_const t)
  have j := HasDerivAt.comp x (h:=fun r => r-x) v ((hasDerivAt_id' x).sub_const x)
  constructor
  · simpa [Function.comp_def,Function.curry,Prod.mk_add_mk,Prod.smul_mk] using i
  · change HasDerivAt (fun y => marginal c ψ (t,y)) _ _
    simpa [Function.comp_def,Function.curry,Prod.mk_add_mk,Prod.smul_mk] using j

theorem marginal_component (s : ContDiff ℝ 1 ψ) (k : HasCompactSupport ψ)
    (z : ℝ × ℝ) (d : Space) :
    marginal c (component ψ (1,d)) z =
      marginal c (component ψ (1,0)) z +
      (c.O d 2) * marginal c (component ψ (0,axisDir c)) z := by
  have h := (marginal_partials c s k).derivative z
  have b := (hasDerivAt_id' (0:ℝ)).smul_const (direction c (1,d))
  rw [one_smul] at b
  have l := b.const_add z
  have q := (show HasFDerivAt (Function.uncurry (Function.curry (marginal c ψ)))
      _ (z + (0:ℝ) • direction c (1,d)) from by simpa only [zero_smul,add_zero] using h).comp_hasDerivAt 0 l
  refine (marginal_deriv c s k z (1,d)).unique q |>.trans ?_
  simp [direction,ContinuousLinearMap.coprod_apply,Function.curry]
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
