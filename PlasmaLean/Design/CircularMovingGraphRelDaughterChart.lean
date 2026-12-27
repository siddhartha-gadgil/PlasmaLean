/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import PlasmaLean.Design.CircularMovingGraphRelDaughterMass

/-! # A global diffeomorphism from the incident pair to a product and centre momentum -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel

open MeasureTheory Set PlasmaLean.Contract
open scoped NNReal

open Fields Real
open scoped RealInnerProductSpace

namespace Kernel

open Filter Topology Metric
open scoped ContDiff

namespace Local

open Collision

namespace ProductChart

variable {out : Space × Space → Direction → Space} (a : ProductChart out)

/-- Product and centre momenta from the laboratory incident pair. -/
def forward (d : Space) (x : Space × Space) : Space × Space :=
  let z := toCenter x
  ((centerFrame z).momentum (Collision.H a.mass (a.w z.2 d)) (a.w z.2 d),z.2)

/-- Explicit inverse, simultaneous in the two momenta. -/
def backward (d : Space) (z : Space × Space) : Space × Space :=
  toLab (Inverse.total (centreMass z.2) a.mass (a.w z.2 d) z.1,z.2)

/-- The chart recovers its input pair for all ambient direction parameters. -/
theorem backward_forward (d : Space) (x : Space × Space) :
    a.backward d (a.forward d x) = x := by
  have e := Inverse.recover (centerFrame (toCenter x)) a.pos (a.w (toCenter x).2 d)
  unfold backward forward
  dsimp only
  exact (congrArg (fun p => toLab (p,(toCenter x).2)) e).trans (toLab_toCenter x)

/-- No part of the laboratory product space is lost. -/
theorem forward_backward (d : Space) (z : Space × Space) :
    a.forward d (a.backward d z) = z := by
  unfold forward backward
  simp only [toCenter_toLab]
  exact Prod.ext (Inverse.realize (centreMass_pos z.2) a.pos (a.w z.2 d) z.1) rfl

/-- Restriction to the actual law has the right first coordinate. -/
theorem outcome (d : Direction) (x : Space × Space) : (a.forward d x).1 = out x d :=
  (a.realize (toCenter x) d).symm.trans (by rw [toLab_toCenter])

/-- In the inverse coordinates the emitted particle is exactly the first variable. -/
theorem outcome_backward (d : Direction) (z : Space × Space) :
    out (a.backward d z) d = z.1 := by
  rw [← a.outcome,a.forward_backward]

/-- The chart as an equivalence for the change of variables formula. -/
def equiv (d : Space) : (Space × Space) ≃ (Space × Space) :=
  ⟨a.forward d,a.backward d,a.backward_forward d,a.forward_backward d⟩

/-- Joint smoothness of the forward coordinates and the emission parameter. -/
theorem smooth_forward : ContDiff ℝ ∞ (Function.uncurry a.forward) := by
  let z := fun x : Space × Space × Space => toCenter x.2
  let w := fun x : Space × Space × Space => a.w (z x).2 x.1
  have s : ContDiff ℝ ∞ z := smooth_toCenter.comp contDiff_snd
  have t : ContDiff ℝ ∞ w := a.smooth.comp (s.snd.prodMk contDiff_fst)
  have p := smooth_centreMass.comp s.snd
  exact (smooth_boost (f := fun x => centerFrame (z x)) s.fst
    (smooth_H p s.fst (fun _ => centreMass_pos _)) p
    (smooth_H contDiff_const t (fun _ => a.pos)) t).prodMk s.snd

/-- Joint smoothness of the inverse coordinates and the emission parameter. -/
theorem smooth_backward : ContDiff ℝ ∞ (Function.uncurry a.backward) := by
  let l := fun x : Space × Space × Space => x.2.2
  have s : ContDiff ℝ ∞ l := contDiff_snd.snd
  have w := a.smooth.comp (s.prodMk contDiff_fst)
  exact smooth_toLab.comp ((Inverse.smooth_total a.pos
    (smooth_centreMass.comp s) w contDiff_snd.fst).prodMk s)

/-- Restriction of a smooth family to one fixed slice. -/
theorem smooth_slice {f : Space → Space × Space → Space × Space}
    (h : ContDiff ℝ ∞ (Function.uncurry f)) (d : Space) :
    ContDiff ℝ ∞ (f d) :=
  h.comp ((contDiff_const (c := d)).prodMk contDiff_id)

/-- Smoothness after fixing an arbitrary emission parameter. -/
theorem smooth_fixed (d : Space) : ContDiff ℝ ∞ (a.backward d) ∧
    ContDiff ℝ ∞ (a.forward d) :=
  ⟨smooth_slice a.smooth_backward d,smooth_slice a.smooth_forward d⟩

/-- The inverse chart includes both Jacobian factors from the two successive
changes of variables. -/
def jac (d : Space) (z : Space × Space) := |(fderiv ℝ (a.backward d) z).det|

/-- Positive everywhere, including the edge of the support. -/
theorem jac_pos (d : Space) (z : Space × Space) : 0 < a.jac d z := by
  obtain ⟨t,s⟩ := a.smooth_fixed d
  have h := fderiv_comp z (s.differentiable (by simp) (a.backward d z))
    (t.differentiable (by simp) z)
  have e : a.forward d ∘ a.backward d = id := funext (a.forward_backward d)
  rw [e,fderiv_id] at h
  have r : (fderiv ℝ (a.forward d) (a.backward d z)).det *
      (fderiv ℝ (a.backward d) z).det = 1 := by
    rw [ContinuousLinearMap.det,ContinuousLinearMap.det,← LinearMap.det_comp]
    exact (congrArg ContinuousLinearMap.det h.symm).trans LinearMap.det_id
  exact abs_pos.mpr (right_ne_zero_of_mul_eq_one r)

/-- Smoothness of the Jacobian of a parametrized family with invertible derivative. -/
theorem smooth_factor {f : Space → Space × Space → Space × Space}
    (h : ContDiff ℝ ∞ (Function.uncurry f))
    (p : ∀ d z, 0 < |(fderiv ℝ (f d) z).det|) :
    ContDiff ℝ ∞ (Function.uncurry (fun d z => |(fderiv ℝ (f d) z).det|)) := by
  have r : ContDiff ℝ ∞ (Function.uncurry
      (fun x : Space × Space × Space => f x.1)) :=
    h.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have t : ContDiff ℝ ∞ (fun x : Space × Space × Space =>
      (fderiv ℝ (f x.1) x.2).det) :=
    r.det_fderiv contDiff_snd (by simp)
  exact t.abs (fun x => abs_pos.mp (p x.1 x.2))

/-- Smooth joint density factor on all of ambient momentum space. -/
theorem smooth_jac : ContDiff ℝ ∞ (Function.uncurry a.jac) :=
  smooth_factor a.smooth_backward a.jac_pos

end ProductChart

end Local

end Kernel

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel
