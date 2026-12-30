/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelMatchedSurfaceMeasure

/-! # A smooth test for area on a ball -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank
namespace Mollifier
variable {O : Set Space} {x y n : Space} {d : Space → ℝ} {R K : ℝ}
  {b : Surface O}
variable {r : ℝ}

def probe (x : Space) (r : ℝ) (y : Space) := bump ((2*r)⁻¹ • (y-x))

theorem probe_smooth (x : Space) (r : ℝ) : ContDiff ℝ 1 (probe x r) := by
  have c : ContDiff ℝ 1 bump := smooth_bump.of_le (by simp)
  exact c.comp
    (show ContDiff ℝ 1 (fun y : Space => (2*r)⁻¹ • (y-x)) by fun_prop)

theorem probe_nonneg (x : Space) (r : ℝ) (y : Space) : 0 ≤ probe x r y :=
  expNegInvGlue.nonneg _

theorem probe_low (p : 0 < r) (m : y ∈ closedBall x r) :
    expNegInvGlue (3/4) ≤ probe x r y := by
  apply expNegInvGlue.monotone
  simp only [height,div_one,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr
    (show 0 < 2*r by positivity)),← dist_eq_norm,← div_eq_inv_mul]
  have t : dist y x / (2*r) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2*r)]
    linarith [mem_closedBall.mp m]
  nlinarith [show 0 ≤ dist y x / (2*r) by positivity]

theorem probe_zero (p : 0 < r) (m : y ∉ closedBall x (2*r)) : probe x r y = 0 := by
  apply expNegInvGlue.zero_of_nonpos
  apply (height_nonpos zero_lt_one).mpr
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (show 0 < 2*r by positivity)),
    ← dist_eq_norm,← div_eq_inv_mul,one_le_div (by positivity)]
  exact le_of_not_ge fun a => m (mem_closedBall.mpr a)

theorem probe_zero_deriv (p : 0 < r) (m : y ∉ closedBall x (2*r)) :
    fderiv ℝ (probe x r) y = 0 := by
  have e : (probe x r) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds m] with z b
    exact probe_zero p b
  rw [e.fderiv_eq,fderiv_const_apply]

theorem probe_deriv :
    ∃ C : ℝ, 0 < C ∧ ∀ x y n : Space, ‖n‖ = 1 → ∀ r > 0,
      ‖fderiv ℝ (probe x r) y n‖ ≤ C / (2*r) := by
  obtain ⟨C,v⟩ := (smooth_bump.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (compact_bump.fderiv ℝ)
  refine ⟨max 1 C,lt_max_of_lt_left zero_lt_one,?_⟩
  intro x y n k r p
  let F (y : Space) := (2*r)⁻¹ • (y-x)
  have a := ((hasFDerivAt_id (𝕜:=ℝ) y).sub_const x).const_smul ((2*r)⁻¹)
  have g := (smooth_bump.differentiable (by simp) (F y)).hasFDerivAt.comp y a
  erw [g.fderiv]
  apply ((fderiv ℝ bump (F y)).le_opNorm
    (((2*r)⁻¹ • ContinuousLinearMap.id ℝ Space) n)).trans
  have e : ‖((2*r)⁻¹ • ContinuousLinearMap.id ℝ Space) n‖ = (2*r)⁻¹ := by
    change ‖(2*r)⁻¹ • n‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),k,mul_one]
  rw [e,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((v _).trans (le_max_right _ _)) (by positivity)

end Mollifier

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
