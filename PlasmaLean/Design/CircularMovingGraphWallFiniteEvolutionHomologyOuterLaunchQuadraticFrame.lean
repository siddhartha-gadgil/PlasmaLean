/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAccelerationCells
public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchBulkRealize

/-! # Second launch derivative of the material frame -/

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

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Quadratic

variable {R : ℝ → Space ≃ₜ Space} {V : Space → Space} {x : Space} {Ω : Set Space}


/-- Extra regularity on the material path. No extra condition on the
vacuum field or motion is imposed. -/
def Cubic (R : ℝ → Space ≃ₜ Space) : Prop :=
  ContDiff ℝ 3 (fun z : ℝ × Space => R z.1 z.2)

theorem Cubic.regular (c : Cubic R) : Regular R :=
  ContDiff.of_le c (by norm_num)

theorem Cubic.speed (c : Cubic R) :
    ContDiff ℝ 2 (Function.uncurry (Material.velocity R)) := by
  have e : Function.uncurry (Material.velocity R) = fun z : ℝ × Space =>
      fderiv ℝ (fun p : ℝ × Space => R p.1 p.2) z (1,0) :=
    funext fun p => (time_direction (Y := fun s => ⇑(R s)) c (by norm_num) p.1 p.2).deriv
  rw [e]
  exact (ContDiff.fderiv_right c (by norm_num)).clm_apply contDiff_const

theorem Cubic.force (c : Cubic R) :
    ContDiff ℝ 1 (Function.uncurry (Material.acceleration R)) := by
  have e : Function.uncurry (Material.acceleration R) = fun z : ℝ × Space =>
      fderiv ℝ (Function.uncurry (Material.velocity R)) z (1,0) :=
    funext fun p => (time_direction c.speed (by norm_num) p.1 p.2).deriv
  rw [e]
  exact (c.speed.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem Cubic.mixed (c : Cubic R) (x : Space) :
    HasDerivAt (fun t => Fdot R t x) (fderiv ℝ (acceleration R 0) x) 0 := by
  let f := Function.uncurry (Material.velocity R)
  let L := fderiv ℝ f
  have l : ContDiff ℝ 1 L := c.speed.fderiv_right (by norm_num)
  have d := (l.differentiable one_ne_zero (0,x)).hasFDerivAt
  have g : acceleration R 0 = fun y => L (0,y) (1,0) :=
    funext fun y => (time_direction c.speed (by norm_num) 0 y).deriv
  have b : fderiv ℝ (acceleration R 0) x =
      (fderiv ℝ L (0,x) (1,0)).comp (ContinuousLinearMap.inr ℝ ℝ Space) := by
    rw [g]
    refine ((d.comp x (hasFDerivAt_prodMk_right (0:ℝ) x)).clm_apply
      (hasFDerivAt_const (1,(0:Space)) x)).fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro y
    simp only [add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,ContinuousLinearMap.inr_apply,
      zero_apply,map_zero,zero_add]
    exact (c.speed.contDiffAt (x := (0,x))).isSymmSndFDerivAt (by simp) (0,y) (1,0)
  have h (t) : Fdot R t x = (L (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Space) := by
    rw [Fdot_eq c.regular]
    exact ((c.speed.differentiable (by norm_num) (t,x)).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right t x)).fderiv
  have a : HasDerivAt (fun t => L (t,x)) (fderiv ℝ L (0,x) (1,0)) 0 :=
    d.comp_hasDerivAt (f:=fun t => (t,x)) 0
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ x))
  simp_rw [h,b]
  simpa only [ContinuousLinearMap.comp_zero,add_zero] using
    a.clm_comp (hasDerivAt_const 0 (ContinuousLinearMap.inr ℝ ℝ Space))

theorem Cubic.flat (c : Cubic R) (o : IsOpen Ω)
    (a : EqOn (acceleration R 0) 0 (closure Ω)) (h : x ∈ closure Ω) :
    HasDerivAt (fun t => Fdot R t x) 0 0 := by
  have k : ContDiff ℝ 1 (acceleration R 0) :=
    c.force.comp (contDiff_const.prodMk contDiff_id)
  have u : EqOn (fderiv ℝ (acceleration R 0)) 0 Ω := by
    intro y hy
    have e : acceleration R 0 =ᶠ[𝓝 y] 0 :=
      (o.eventually_mem hy).mono fun _ g => a (subset_closure g)
    simpa using e.fderiv_eq (𝕜:=ℝ)
  have q := c.mixed x
  rwa [show fderiv ℝ (acceleration R 0) x = 0 from
    u.closure (k.continuous_fderiv one_ne_zero) continuous_const h] at q

end Quadratic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
