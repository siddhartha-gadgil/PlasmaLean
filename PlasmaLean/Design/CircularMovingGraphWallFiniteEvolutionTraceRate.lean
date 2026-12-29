/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionTraceInverse

/-! # Velocity difference as the transported rate of relative labels -/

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

variable {R P : ℝ → Space ≃ₜ Space} {t : ℝ} {x : Space}

namespace Relative

/-- Chain rule for a varying base point in a moving chart. -/
theorem chart_rate (c : Regular R) {y : ℝ → Space} {w : Space} (h : HasDerivAt y w t) :
    HasDerivAt (fun s => R s (y s)) (velocity R t (y t) + F R t (y t) w) t := by
  let A := fderiv ℝ (fun p : ℝ × Space => R p.1 p.2) (t,y t)
  have d : HasFDerivAt (fun p : ℝ × Space => R p.1 p.2) A (t,y t) :=
    (c.differentiable (by norm_num) _).hasFDerivAt
  have k : A (1,0) = velocity R t (y t) :=
    (d.comp_hasDerivAt t (l := fun p : ℝ × Space => R p.1 p.2)
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (y t)))).unique
      (rate_R c t (y t))
  have e : A (1,w) = velocity R t (y t) + F R t (y t) w := by
    rw [show ((1:ℝ),w) = (1,0)+(0,w) by simp,map_add,k]
    exact congrArg (velocity R t (y t) + ·) (vertical c t (y t) w)
  rw [← e]
  exact d.comp_hasDerivAt t (l := fun p : ℝ × Space => R p.1 p.2)
      ((hasDerivAt_id' t).prodMk h)

theorem rate (c : Regular R) (p : Regular P) (j : 0 < J R t (label R P x t)) :
    F R t (label R P x t) (deriv (label R P x) t) =
      spatialVelocity P t (P t x) - spatialVelocity R t (P t x) := by
  have d := chart_rate c (regular c p j).hasDerivAt
  have e : (fun s => R s (label R P x s)) = fun s => P s x :=
    funext fun s => (R s).apply_symm_apply _
  rw [e] at d
  have a := d.unique (rate_R p t x)
  rw [spatialVelocity,Function.comp_apply,(P t).symm_apply_apply,← a]
  exact (add_sub_cancel_left _ _).symm

end Relative

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
