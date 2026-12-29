/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorClock

/-! # A globally regular material path from a compact Eulerian velocity -/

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

namespace Interior.Clock

variable {U : ℝ × Space → Space} {L : NNReal}

variable (a : LipschitzWith L (driver U)) (c : ContDiff ℝ 2 U)

theorem backward (t : ℝ) (c : ContDiff ℝ 2 U) :
    ContDiff ℝ 2 (fun y => (run a (t,y) (-t)).2) :=
  ((smooth a c).comp ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)).snd

theorem trajectories (c : ContDiff ℝ 2 U) :
    ContDiff ℝ 2 (fun z : ℝ × Space => (run a (0,z.2) z.1).2) :=
  ((smooth a c).comp ((contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst)).snd

def path (t : ℝ) : Space ≃ₜ Space where
  toFun x := (run a (0,x) t).2
  invFun y := (run a (t,y) (-t)).2
  left_inv := reverse a t
  right_inv := forward a t
  continuous_toFun := ((trajectories a c).comp (contDiff_const.prodMk contDiff_id)).continuous
  continuous_invFun := (backward a t c).continuous

theorem initial : path a c 0 = Homeomorph.refl _ := by
  refine Homeomorph.ext fun x => ?_
  change (ODE.globalSolution _ a (0,x) 0).2 = x
  rw [ODE.globalSolution_zero]

theorem fixed {x : Space} (h : ∀ r, U (r,x) = 0) (t : ℝ) : path a c t x = x := by
  have d (r : ℝ) : HasDerivAt (fun s => (s,x)) (driver U (r,x)) r := by
    rw [driver,h]
    exact (hasDerivAt_id' r).prodMk (hasDerivAt_const r x)
  exact congrArg Prod.snd (congrFun (ODE.eq_globalSolution _ a d) t).symm

theorem regular : Regular (path a c) := trajectories a c

theorem positive (t : ℝ) (x : Space) : 0 < J (path a c) t x := by
  let P := path a c
  have s : Continuous (fun r => J P r x) :=
    (smooth_J (regular a c)).continuous.comp (continuous_id.prodMk continuous_const)
  have z : J P 0 x = 1 := by simp [J,F,P,initial,Homeomorph.refl,ContinuousLinearMap.det]
  by_contra! n
  obtain ⟨u,b⟩ := intermediate_value_univ t 0 s
    (show (0:ℝ) ∈ Icc (J P t x) (J P 0 x) from ⟨n,z.ge.trans' zero_le_one⟩)
  have v : ContDiff ℝ 2 (P u) := (regular a c).comp (contDiff_const.prodMk contDiff_id)
  have w : ContDiff ℝ 2 (P u).symm := backward a u c
  have h := fderiv_comp x (w.differentiable (by norm_num) (P u x))
    (v.differentiable (by norm_num) x)
  rw [(P u).symm_comp_self,fderiv_id] at h
  have e : ((fderiv ℝ (P u).symm (P u x)).comp (fderiv ℝ (P u) x)).det =
      (fderiv ℝ (P u).symm (P u x)).det * J P u x := LinearMap.det_comp _ _
  rw [← h,show (ContinuousLinearMap.id ℝ Space).det = 1 from LinearMap.det_id,
    show J P u x = 0 from b,mul_zero] at e
  exact one_ne_zero e

theorem follows (t : ℝ) (x : Space) : Material.velocity (path a c) t x = U (t,path a c t x) :=
  (spatial_rate a x t).deriv

end Interior.Clock

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
