/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularIterationRun
public import PlasmaLean.Design.CircularIterationPassage
public import PlasmaLean.Design.CircularIterationDefect

/-! # Convergence on a common positive strip and solution of the analytic circle equation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace RotationSeries

variable {P : Angles → Angles} {q : Angles → ℂ} {E : Plane → Plane}
  {τ s r M K J R N b σ e a d : ℝ}

theorem Scheme.converge (g : InvariantGraph τ s r E) (input : CircleInput τ s r E)
    (agree : ∀ x : Plane, x.2 ∈ Icc 1 5 → P (embedPoint x) = embedPoint (twistStep τ s E x))
    (h : Scheme P q g.H (fun t => r+g.V t) (shift τ s r) (divisorScale τ s) M K J R N b σ e a d)
    {X : ℂ → Angles}
    (start : Trial P X q g.H (fun t => r+g.V t) (shift τ s r) (divisorScale τ s) M (b+6*σ) (d-a) e) :
    AnalyticCircle τ s r E := by
  obtain ⟨Y,T,steps⟩ := h.run input.2.2.1 input.1 input.2.1 start
  have low (n : ℕ) : b ≤ width b σ n := by unfold width; linarith [cut_pos h.ps n]
  have W (n : ℕ) := (T n).weaken
    (show d-cut a n ≤ 1/4 by linarith [h.margin,cut_pos h.pa n])
  have su : Summable (fun n => cut a n/2) :=
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_left a).div_const 2
  refine circle_of_sequence g input h.pb su (X := Y)
    (fun n z hz => (T n).hol z (hz.trans_le (low n))) steps
    (fun n => (W n).near (h.pb.trans_le (low n))) (fun n => (T n).real)
    (fun n t => (T n).periods.curve t) ?_
  intro t
  apply squeeze_zero_norm (fun n => (W n).real_defect g input agree (h.pb.trans_le (low n)) t)
  simpa only [mul_zero,zero_div] using
    ((target_zero e).const_mul (divisorScale τ s)).div_const (2*M^4)

end RotationSeries

end PlasmaLean.Circular.Construction.Flow
