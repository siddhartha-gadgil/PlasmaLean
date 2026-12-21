/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStressJacobi
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularAutonomousJoint

/-! # Volume change along a complete flow -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Stress

open PhaseData

def factor (a : ℝ → Space → ℝ) (t : ℝ) (x : Space) :=
  Real.exp (∫ u in (0:ℝ)..t, a u x)

variable {a : ℝ → Space → ℝ}

theorem factor_continuous (ca : Continuous (Function.uncurry a)) :
    Continuous (Function.uncurry (factor a)) := by
  apply Continuous.rexp
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : ℝ × Space => fun u => a u p.2) _ continuous_fst
  exact ca.comp (continuous_snd.prodMk continuous_fst.snd)

theorem factor_deriv (ca : Continuous (Function.uncurry a)) (x : Space) (t : ℝ) :
    HasDerivAt (fun u => factor a u x) (a t x * factor a t x) t := by
  have c : Continuous (fun u => a u x) := ca.comp (continuous_id.prodMk continuous_const)
  rw [mul_comm]
  exact (intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 t)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt).exp

theorem factor_unique (ca : Continuous (Function.uncurry a)) (x : Space) {g : ℝ → ℝ}
    (init : g 0 = 1) (d : ∀ t, HasDerivAt g (a t x * g t) t) (t : ℝ) :
    g t = factor a t x := by
  have pos (s) : 0 < factor a s x := Real.exp_pos _
  have h (s) : HasDerivAt (fun u => g u / factor a u x) 0 s := by
    convert (d s).div (factor_deriv ca x s) (pos s).ne' using 1
    ring
  have e := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt)
    (fun s => (h s).deriv) t 0
  change g t / factor a t x = g 0 / factor a 0 x at e
  rw [init,show factor a 0 x = 1 by simp [factor],div_one] at e
  exact (div_eq_one_iff_eq (pos t).ne').mp e

end Stress

end PlasmaLean.Circular.Construction.Flow
