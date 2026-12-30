/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFBase

/-! # Dilates of arbitrary smooth compactly supported mollifiers -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.GraphMetric
open PhaseData Frequency CoilControl CoilControl.SmoothBoundary CurvedFace
open scoped RealInnerProductSpace ContDiff
open Fields.QSRank
namespace WallLinear
open WallClose

namespace Audit

namespace Friedrichs
open Metric Convolution
open scoped ENNReal NNReal

/-- The usual three-dimensional dilation. We do not choose a particular
profile, a radius for its support, or a rate of decrease. -/
def dilate (t : ℝ) (K : Space → ℝ) (x : Space) := t⁻¹ ^ 3 * K (t⁻¹ • x)

variable {K : Space → ℝ} {t : ℝ}

theorem dilate_mass (p : 0 < t) (K : Space → ℝ) :
    (∫ x, dilate t K x) = ∫ x, K x := by
  simp only [dilate,integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume K t⁻¹ (hR := (inv_pos.mpr p).le),
    smul_eq_mul]
  rw [show Module.finrank ℝ Space = 3 by simp [Space],← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero p.ne')),one_mul]

theorem dilate_nonneg (p : 0 < t) (n : ∀ x, 0 ≤ K x) (x : Space) :
    0 ≤ dilate t K x := mul_nonneg (by positivity) (n _)

theorem dilate_cont (t : ℝ) (c : Continuous K) : Continuous (dilate t K) :=
  by unfold dilate; fun_prop

theorem dilate_smooth {m : ℕ∞ω} (t : ℝ) (c : ContDiff ℝ m K) :
    ContDiff ℝ m (dilate t K) :=
  by unfold dilate; fun_prop

theorem dilate_compact (p : 0 < t) (k : HasCompactSupport K) :
    HasCompactSupport (dilate t K) :=
  (k.comp_smul (inv_ne_zero p.ne')).mul_left

theorem dilate_small (k : HasCompactSupport K) (r : ℝ) (pr : 0 < r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), tsupport (dilate t K) ⊆ closedBall 0 r := by
  obtain ⟨R,b⟩ := k.isCompact.isBounded.subset_closedBall 0
  have a : Tendsto (fun t : ℝ => t*R) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul
      (tendsto_const_nhds (x := R))
  filter_upwards [a.eventually (gt_mem_nhds pr),eventually_mem_nhdsWithin] with t ht pt
  have pos : 0 < t := pt
  refine closure_minimal ?_ isClosed_closedBall
  intro y hy
  have j : K (t⁻¹ • y) ≠ 0 := fun n => hy (by simp [dilate,n])
  have m := b (subset_closure (show t⁻¹ • y ∈ Function.support K from j))
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr pos)] at m
  rw [mem_closedBall,dist_zero_right]
  exact ((inv_mul_le_iff₀ pos).mp m).trans ht.le

theorem dilate_deriv (p : 0 < t) (c : ContDiff ℝ 1 K) (x : Space) :
    ‖fderiv ℝ (dilate t K) x‖ = t⁻¹ ^ 3 * (t⁻¹ * ‖fderiv ℝ K (t⁻¹ • x)‖) := by
  have a := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul t⁻¹
  have b := ((c.differentiable one_ne_zero (t⁻¹ • x)).hasFDerivAt.comp x a).const_smul (t⁻¹ ^ 3)
  have e : fderiv ℝ (dilate t K) x =
      t⁻¹ ^ 3 • (t⁻¹ • fderiv ℝ K (t⁻¹ • x)) := by
    apply b.fderiv.trans
    ext y
    simp
  rw [e,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity),abs_of_pos (by positivity)]

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
