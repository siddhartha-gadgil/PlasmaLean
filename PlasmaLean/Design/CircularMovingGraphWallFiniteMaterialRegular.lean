/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteMaterialData

/-! # Joint regularity of the material coefficients and their rates -/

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

namespace Material

variable {R : ℝ → Space ≃ₜ Space} {D : Set Space} {B : Space → Space}
    {t γ : ℝ}

section Time

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : ℝ → Space → E} {n : ℕ∞ω}

theorem time_direction (c : ContDiff ℝ n (Function.uncurry Y)) (h : n ≠ 0)
    (t : ℝ) (x : Space) :
    HasDerivAt (fun s => Y s x) (fderiv ℝ (Function.uncurry Y) (t,x) (1,0)) t :=
  (c.differentiable h (t,x)).hasFDerivAt.comp_hasDerivAt t
    (l := Function.uncurry Y) (f := fun s => (s,x))
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem time_cont (c : ContDiff ℝ n (Function.uncurry Y)) (h : n ≠ 0) :
    Continuous (fun p : ℝ × Space => deriv (fun t => Y t p.2) p.1) := by
  simp_rw [(time_direction c h _ _).deriv]
  exact (c.continuous_fderiv h).clm_apply continuous_const

theorem time_diff (c : ContDiff ℝ n (Function.uncurry Y)) (h : n ≠ 0)
    (t : ℝ) (x : Space) :
    HasDerivAt (fun s => Y s x) (deriv (fun s => Y s x) t) t :=
  (time_direction c h t x).differentiableAt.hasDerivAt

end Time

variable (c : ContDiff ℝ 2 (fun z : ℝ × Space => R z.1 z.2))
include c

theorem smooth_F : ContDiff ℝ 1 (Function.uncurry (F R)) := by
  have k : ContDiff ℝ 2 (Function.uncurry (fun p : ℝ × Space => ⇑(R p.1))) :=
    c.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact k.fderiv contDiff_snd (by norm_num)

theorem smooth_J : ContDiff ℝ 1 (Function.uncurry (J R)) :=
  material_det.comp (smooth_F c)

theorem smooth_velocity : ContDiff ℝ 1 (Function.uncurry (velocity R)) := by
  have e : Function.uncurry (velocity R) = fun z : ℝ × Space =>
      fderiv ℝ (fun p : ℝ × Space => R p.1 p.2) z (1,0) :=
    funext fun p => (time_direction (Y := fun s => ⇑(R s)) c (by norm_num) p.1 p.2).deriv
  rw [e]
  exact (c.fderiv_right (by norm_num)).clm_apply contDiff_const

theorem continuous_Fdot : Continuous (Function.uncurry (Fdot R)) :=
  time_cont (smooth_F c) one_ne_zero

theorem continuous_Jdot : Continuous (Function.uncurry (Jdot R)) :=
  time_cont (smooth_J c) one_ne_zero

theorem continuous_acceleration : Continuous (Function.uncurry (acceleration R)) :=
  time_cont (smooth_velocity c) one_ne_zero

theorem rate_R (t : ℝ) (x : Space) :
    HasDerivAt (fun s => R s x) (velocity R t x) t :=
  time_diff (Y := fun s => ⇑(R s)) c (by norm_num) t x

theorem rate_F (t : ℝ) (x : Space) :
    HasDerivAt (fun s => F R s x) (Fdot R t x) t :=
  time_diff (smooth_F c) one_ne_zero t x

theorem rate_J (t : ℝ) (x : Space) :
    HasDerivAt (fun s => J R s x) (Jdot R t x) t :=
  time_diff (smooth_J c) one_ne_zero t x

theorem rate_velocity (t : ℝ) (x : Space) :
    HasDerivAt (fun s => velocity R s x) (acceleration R t x) t :=
  time_diff (smooth_velocity c) one_ne_zero t x

/-- The mixed time-space derivative is the spatial derivative of the
material velocity at every time. -/
theorem Fdot_eq (t : ℝ) (x : Space) : Fdot R t x = fderiv ℝ (velocity R t) x := by
  have shift : ContDiff ℝ 2 (fun p : ℝ × Space => R (t+p.1) p.2) :=
    c.comp ((contDiff_const.add contDiff_fst).prodMk contDiff_snd)
  have m := material_jac_rate (Φ := fun s => R (t+s)) (Z := velocity R t)
    (x := x) shift (Eventually.of_forall fun y =>
      HasDerivAt.comp_const_add t 0 (by simpa using rate_R c t y))
  exact (HasDerivAt.comp_const_add t 0 (f := fun s => F R s x)
    (show HasDerivAt (fun s => F R s x) (Fdot R t x) (t+0) by
      simpa using rate_F c t x)).unique m

end Material

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
