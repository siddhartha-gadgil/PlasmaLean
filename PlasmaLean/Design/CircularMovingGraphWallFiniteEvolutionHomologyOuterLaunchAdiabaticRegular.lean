/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchAdiabatic

/-! # Smooth inversion of the adiabatic equation for every positive exponent -/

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

namespace Adiabatic

variable {β γ p x y : ℝ} {U : Space}



theorem regular (b : 0 < β) (g : 0 < γ) {z : Space × ℝ} (p : 0 < z.2) :
    ContDiffAt ℝ ∞ (root β γ) z := by
  let x := root β γ z
  have h : 0 < x := (solve b g p).1
  let F := fun w : (Space × ℝ) × ℝ => pressure β γ w.1.1 w.2 - w.1.2
  have r : F (z,x) = 0 := sub_eq_zero.mpr (solve b g p).2
  have c : ContDiffAt ℝ ∞ F (z,x) :=
    (((contDiffAt_fst.fst.norm_sq ℝ).div_const 2).mul (contDiffAt_snd.pow 2) |>.add
      (contDiffAt_const.mul (contDiffAt_snd.rpow_const_of_ne h.ne'))).sub contDiffAt_fst.snd
  have j : ((fderiv ℝ F (z,x)).comp
      (ContinuousLinearMap.inr ℝ (Space × ℝ) ℝ)).IsInvertible := by
    let d := ‖z.1‖^2 / 2 * (2*x) + β * (γ * x ^ (γ-1))
    have t : 0 < d := by unfold d; positivity
    have L : HasFDerivAt (fun s : ℝ => (z,s)) (ContinuousLinearMap.inr ℝ (Space × ℝ) ℝ) x :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have k := (c.differentiableAt (by simp)).hasFDerivAt.comp x L
    have u := hasDerivAt_id' x
    have i : HasDerivAt (fun s : ℝ => F (z,s)) d x := by
      simpa [F,pressure,d] using ((((u.pow 2).const_mul (‖z.1‖^2/2)).add
        ((u.rpow_const (p:=γ) (Or.inl h.ne')).const_mul β)).sub_const z.2)
    rw [k.unique i.hasFDerivAt]
    refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ d t.ne').toContinuousLinearEquiv,?_⟩
    apply ContinuousLinearMap.ext
    intro a
    exact mul_comm d a
  have n : (∞ : ℕ∞ω) ≠ 0 := by simp
  have m := c.contDiffAt_implicitFunction n j
  have e := c.implicitFunction_apply_self n j
  have q := c.eventually_apply_implicitFunction n j
  apply m.congr_of_eventuallyEq
  filter_upwards [q,m.continuousAt.eventually (lt_mem_nhds (show (0:ℝ) < c.implicitFunction n j (z,x).1 by rw [e]; exact h))] with w a i
  rw [r] at a
  exact unique b g i (sub_eq_zero.mp a)

end Adiabatic

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
