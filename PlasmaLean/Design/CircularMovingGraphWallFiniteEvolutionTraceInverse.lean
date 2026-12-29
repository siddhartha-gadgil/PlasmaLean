/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionTraceFaces

/-! # Differentiating the inverse of a moving chart in spacetime -/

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

/-- The joint derivative in a purely spatial direction. -/
theorem vertical (c : Regular R) (t : ℝ) (x w : Space) :
    fderiv ℝ (fun p : ℝ × Space => R p.1 p.2) (t,x) (0,w) = F R t x w := by
  have d := (c.differentiable (by norm_num) (t,x)).hasFDerivAt
  have e := (d.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  exact (congrArg (fun a : Space →L[ℝ] Space => a w) e).symm

private theorem joint_local (c : Regular R) (j : 0 < J R t x) :
    ∃ L : (ℝ × Space) ≃L[ℝ] (ℝ × Space),
      HasStrictFDerivAt (fun p : ℝ × Space => (p.1,R p.1 p.2)) (L : _ →L[ℝ] _) (t,x) := by
  let a := fderiv ℝ (fun p : ℝ × Space => R p.1 p.2) (t,x)
  let b := (ContinuousLinearMap.fst ℝ ℝ Space).prod a
  have h : Function.Injective b.toLinearMap := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨s,y⟩ e
    change (s,a (s,y)) = (0,0) at e
    obtain ⟨rfl,k⟩ := Prod.mk.inj e
    have m : y = 0 := (invertible j).injective
      ((vertical c t x y).symm.trans (k.trans (map_zero _).symm))
    rw [m]
    rfl
  let L := (LinearEquiv.ofBijective b.toLinearMap
    ⟨h,LinearMap.injective_iff_surjective.mp h⟩).toContinuousLinearEquiv
  have r : ContDiff ℝ 2 (fun p : ℝ × Space => (p.1,R p.1 p.2)) :=
    contDiff_fst.prodMk c
  exact ⟨L,r.contDiffAt.hasStrictFDerivAt
    (hasFDerivAt_fst.prodMk (c.differentiable (by norm_num) (t,x)).hasFDerivAt)
    (by norm_num)⟩

/-- Joint differentiability of the actual inverse follows locally from
the chart Jacobian, without a regularity assumption on the inverse path. -/
theorem inverse (c : Regular R) (j : 0 < J R t x) :
    DifferentiableAt ℝ (fun p : ℝ × Space => (R p.1).symm p.2) (t,R t x) := by
  obtain ⟨L,h⟩ := joint_local c j
  refine h.to_localInverse.hasFDerivAt.differentiableAt.snd.congr_of_eventuallyEq ?_
  filter_upwards [h.eventually_right_inverse] with p hp
  exact (congrArg (fun z : ℝ × Space => (R z.1).symm z.2) hp.symm).trans
    ((R _).symm_apply_apply _)

def label (R P : ℝ → Space ≃ₜ Space) (x : Space) (s : ℝ) :=
  (R s).symm (P s x)

theorem regular (c : Regular R) (p : Regular P) (j : 0 < J R t (label R P x t)) :
    DifferentiableAt ℝ (label R P x) t := by
  have h := inverse c j
  rw [label,(R t).apply_symm_apply] at h
  exact h.comp t ((hasDerivAt_id' t).prodMk (rate_R p t x)).differentiableAt

end Relative

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
