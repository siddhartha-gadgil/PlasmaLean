/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchTangentLaw

/-! # Separation of bulk induction, compression and face work -/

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

variable {D E W : Set Space} {B V X Y : Space → Space} {x : Space}
    {s t μ p q γ : ℝ} {L K : Matrix}
variable {d : ℝ × Space}


theorem volume_form (s : Side D B) (c : ContDiff ℝ 2 V) (p : ℝ) :
    volumeRate D B V p = residual D V B p + Load.energy D (frozen V B) +
      (4/3)*p*(∫ x in D, fieldDiv V x ^ 2) := by
  have a : ContinuousOn (WallPath.second V B p) (closure D) := by
    have d := (c.continuous_fderiv (by norm_num)).continuousOn (s:=closure D)
    have t : ContinuousOn (WallPath.transport V B) (closure D) :=
      (d.clm_apply s.cont).sub ((div_smooth c).continuous.continuousOn.smul s.cont)
    have e : ContinuousOn (WallPath.total B p) (closure D) :=
      ((s.cont.inner s.cont).div_const _).add continuousOn_const
    exact (t.norm.pow 2).sub (e.mul (jacSecond_cont c).continuousOn)
  have j : IntegrableOn (fun x => fieldDiv V x ^ 2) D := side_int s ((div_smooth c).continuous.pow 2).continuousOn
  rw [volumeRate,residual,sub_add_cancel,← integral_const_mul,
    ← integral_add (side_int s a) (j.const_mul _)]
  exact setIntegral_congr_fun s.md (fun x _ => second_law B V p x)

theorem volume_eq (s : Side D B)
    (e : ∀ x ∈ D, fderiv ℝ V x = fderiv ℝ X x) (p : ℝ) :
    volumeRate D B V p = volumeRate D B X p := by
  apply setIntegral_congr_fun s.md
  intro x hx
  dsimp only
  rw [e x hx]

theorem volume_bound (s : Side D B) (c : ContDiff ℝ 2 V) (k : 0 ≤ p) :
    residual D V B p + Load.energy D (frozen V B) ≤ volumeRate D B V p := by
  rw [volume_form s c]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
