/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorMHDForce

/-! # Recovery of the physical MHD laws on the unmodified state range -/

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

namespace Interior.MHD

open Hyperbolic

variable {μ p ρ γ T t R : ℝ} {a x : Space}
    {χ : Space → ℝ} {B V : Space → Space} {u : ℝ → Profile Index}
    {I : Set ℝ} {Ω : Set Space}

variable (gas : Gas μ p ρ γ) (m : χ x = 1)
    (c : ContDiffAt ℝ 2 (Function.uncurry u) (t,x))
    (h : Cone.At (matrix μ p ρ γ χ) (Function.uncurry u) (t,x))

include gas m c h

theorem induction :
    advect (U u) (G u) t x =
      fderiv ℝ (U u t) x (G u t x) - fieldDiv (U u t) x • G u t x := by
  ext i
  have d := advective gas m h (mag i)
  change 1 * jet u t x (1,U u t x) (mag i) =
    contract μ p γ (u t x) (jet u t x) (mag i) at d
  rw [one_mul,induction_row,trace_eq c] at d
  have l : advect (U u) (G u) t x i = jet u t x (1,U u t x) (mag i) :=
    dt_read c mag _ _
  have r : fderiv ℝ (U u t) x (G u t x) i =
      jet u t x (0,G u t x) (vel i) := space_read c vel _ _
  rw [l,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,r]
  exact d

variable (e : |u t x den| ≤ 1/4)
include e

theorem mass :
    advect (U u) (N u) t x = -N u t x * fieldDiv (U u t) x := by
  have d := advective gas m h den
  change acoustic μ p γ (u t x) * jet u t x (1,U u t x) den =
    contract μ p γ (u t x) (jet u t x) den at d
  rw [density_row,trace_eq c,clip_eq e] at d
  have p : 0 < acoustic μ p γ (u t x) := metric_pos gas den (u t x)
  rw [advect,dt_N c]
  apply mul_left_cancel₀ p.ne'
  rw [d,N]
  ring

theorem momentum :
    force (G u t) (fun y => μ*p*(N u t y)^γ) x =
      (μ*ρ*N u t x) • advect (U u) (U u) t x := by
  ext i
  have d := advective gas m h (vel i)
  change μ * ρ * clip (u t x) * jet u t x (1,U u t x) (vel i) =
    contract μ p γ (u t x) (jet u t x) (vel i) at d
  have r : advect (U u) (U u) t x i = jet u t x (1,U u t x) (vel i) :=
    dt_read c vel _ _
  change force (G u t) (pressure μ p γ u t) x i = _
  rw [force_contract c e,← d,clip_eq e,PiLp.smul_apply,smul_eq_mul,r]
  rfl

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
