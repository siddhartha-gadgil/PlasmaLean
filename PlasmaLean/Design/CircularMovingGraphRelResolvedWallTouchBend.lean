/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallShiftTrace

/-! # A one-sided test that bends toward an internal surface -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

namespace Touch
variable {δ σ η C R : ℝ} {φ ζ : Space → ℝ} {z : Kinetic.State} {V : Set Space}

open Polynomial

def cutoff : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

/-- A detector for paths approaching from negative height. Its curvature is
positive right up to the surface and a little beyond it. -/
def bend (s : ℝ) := cutoff s * expNegInvGlue (s + 1 / 4)

theorem bend_smooth : ContDiff ℝ ∞ bend :=
  cutoff.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_id.add contDiff_const))

theorem bend_compact : HasCompactSupport bend :=
  cutoff.hasCompactSupport.mul_right

theorem glue_first (s : ℝ) :
    HasDerivAt expNegInvGlue (s⁻¹ ^ 2 * expNegInvGlue s) s := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 s

theorem glue_second (s : ℝ) :
    HasDerivAt (deriv expNegInvGlue)
      (s⁻¹ ^ 2 * (s⁻¹ ^ 2 - 2 * s⁻¹) * expNegInvGlue s) s := by
  rw [show deriv expNegInvGlue = fun x => x⁻¹ ^ 2 * expNegInvGlue x from
    funext fun x => (glue_first x).deriv]
  let p : Polynomial ℝ := Polynomial.X ^ (2 : ℕ)
  have a (x : ℝ) : p.eval x = x ^ 2 := by
    unfold p
    rw [Polynomial.eval_pow, Polynomial.eval_X]
  have b (x : ℝ) : (Polynomial.derivative p).eval x = 2 * x := by
    unfold p
    rw [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    norm_num
  simpa only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, a, b] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p s

theorem bend_second {s : ℝ} (h : |s| < 1) :
    deriv (deriv bend) s = (s+1 / 4)⁻¹ ^ 2 * ((s+1 / 4)⁻¹ ^ 2 - 2 * (s+1 / 4)⁻¹) *
      expNegInvGlue (s+1 / 4) := by
  have c : bend =ᶠ[𝓝 s] fun t => expNegInvGlue (t+1 / 4) := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with t e
    have b : t ∈ closedBall (0:ℝ) cutoff.rIn := by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact (show |t| < 1 from e).le
    rw [bend,cutoff.one_of_mem_closedBall b,one_mul]
  have e : deriv (fun t : ℝ => expNegInvGlue (t+1 / 4)) =
      fun t => deriv expNegInvGlue (t+1 / 4) := by
    funext t
    exact deriv_comp_add_const ..
  rw [c.deriv.deriv_eq, e, deriv_comp_add_const, (glue_second _).deriv]

theorem bend_off {s : ℝ} (h : s < -(1 / 4)) :
    bend s = 0 ∧ deriv bend s = 0 ∧ deriv (deriv bend) s = 0 := by
  have c : bend =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [gt_mem_nhds h] with t e
    rw [bend, expNegInvGlue.zero_of_nonpos (by linarith only [show t < -(1 / 4) from e]),
      mul_zero]
  rw [c.self_of_nhds,c.deriv_eq,c.deriv.deriv_eq]
  simp

theorem positive_curvature {s : ℝ} (a : -(1 / 4) < s) (b : s ≤ 1 / 8) :
    0 < deriv (deriv bend) s := by
  have p : 0 < s+1 / 4 := by linarith
  have h : 2 < (s+1 / 4)⁻¹ := by
    rw [← one_div, lt_div_iff₀ p]
    linarith
  rw [bend_second (abs_lt.mpr ⟨by linarith,by linarith⟩)]
  refine mul_pos (mul_pos (by positivity) ?_) (expNegInvGlue.pos_of_pos p)
  rw [sq, ← sub_mul]
  exact mul_pos (sub_pos.mpr h) (inv_pos.mpr p)

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
