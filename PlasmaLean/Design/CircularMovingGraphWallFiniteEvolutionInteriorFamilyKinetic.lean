/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionInteriorFamilyContinuous

/-! # From kinetic energy to pointwise velocity in a bounded launch class -/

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

variable {C τ L : ℝ} {r : 0 < R}

variable {Z : Velocities a R L → ℝ → Profile Index}
    {P : Velocities a R L → ℝ → Space ≃ₜ Space}

variable {ε : ℝ}

theorem Branch.lipschitz (h : Branch Ω B μ p ρ γ a r L T C τ Z P)
    (v : Velocities a R L) (i : Fin 3) (x y : Space) :
    |v.val x i - v.val y i| ≤ 3*C*‖x-y‖ := by
  have z : |(0:ℝ)| < T := by simpa using h.interval.1.trans h.interval.2
  have b := (h.jets v).lip 0 z 0 z (vel i) [] (by simp) x y
  change |Z v 0 x (vel i) - Z v 0 y (vel i)| ≤ _ at b
  rw [(h.solve v).initial,initial_velocity r v.property.2.1,initial_velocity r v.property.2.1,
    sub_self,abs_zero,mul_zero,zero_add] at b
  exact b

theorem Branch.threshold (h : Branch Ω B μ p ρ γ a r L T C τ Z P)
    (gas : Gas μ p ρ γ) (j : ball a R ⊆ Ω) (e : 0 < ε)
    (v : Velocities a R L) {i : Fin 3} (p : ε ≤ |v.val x i|) :
    volume.real (ball x (ε/(6*C))) * (μ*ρ*(ε/2)^2) ≤ cost Ω μ ρ v.val := by
  have n := mul_pos gas.vacuum gas.mass
  have k : Integrable (fun y => μ*ρ*‖v.val y‖^2) := by
    apply Integrable.const_mul
    have c := v.property.1.continuous.norm
    simp only [sq]
    exact (c.mul c).integrable_of_hasCompactSupport v.compact.norm.mul_right
  rw [cost_global (v.property.2.1.trans j)]
  change volume.real (ball x (ε/(6*C))) • (μ*ρ*(ε/2)^2) ≤ _
  rw [← setIntegral_const]
  refine (setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
    k.integrableOn measurableSet_ball ?_).trans
      (setIntegral_le_integral k (Eventually.of_forall fun y => mul_nonneg n.le (sq_nonneg _)))
  intro y hy
  apply mul_le_mul_of_nonneg_left _ n.le
  apply pow_le_pow_left₀ (half_pos e).le _ 2
  have q := h.bound
  rw [mem_ball,dist_comm,dist_eq_norm,lt_div_iff₀ (by positivity)] at hy
  have b := (abs_sub_abs_le_abs_sub _ _).trans (h.lipschitz v i x y)
  have w := PiLp.norm_apply_le (v.val y) i
  rw [Real.norm_eq_abs] at w
  linarith

/-- Pulling back the zero-energy filter describes convergence for
arbitrary nets of initial velocities. -/
def small (Ω : Set Space) (μ ρ : ℝ) (a : Space) (R L : ℝ) : Filter (Velocities a R L) :=
  comap (fun v => cost Ω μ ρ v.val) (𝓝 0)

end Interior.MHD

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
