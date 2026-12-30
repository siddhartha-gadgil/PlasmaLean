/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewGaussianEnergy

/-! # Uniform bounds for arbitrary smooth normal cutoffs -/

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
namespace HalfAudit.Gaussian
open Metric
open scoped ENNReal NNReal

variable {χ : ℝ → ℝ} {d : ℝ}

private theorem price_aux {u v a b r C : ℝ} (p : 1 ≤ r)
    (hu : |u| ≤ C) (hv : |v| ≤ C) :
    (v*a+u*b)^2 + r^2 * (u*a)^2 ≤ 3*C^2 * (b^2 + r^2*a^2) := by
  have hu' : u^2 ≤ C^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hv' : v^2 ≤ C^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2
  have r' : 1 ≤ r^2 := by nlinarith
  linarith only [sq_nonneg (v*a-u*b),mul_le_mul_of_nonneg_right hv' (sq_nonneg a),
    mul_le_mul_of_nonneg_right hu' (sq_nonneg b),
    mul_le_mul_of_nonneg_right hu' (show 0 ≤ r^2*a^2 by positivity),
    mul_le_mul_of_nonneg_right r' (show 0 ≤ C^2*a^2 by positivity),sq_nonneg (C*b)]

theorem Cut.price (h : Cut χ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r ≥ (1:ℝ),
      Integrable (volumeCost (window χ r) r) ∧ profileEnergy (window χ r) r ≤ K * r := by
  obtain ⟨C,_,c⟩ := h.bound
  have z : 0 ≤ profileEnergy gauss 1 := integral_nonneg fun _ => by positivity
  refine ⟨3*C^2 * profileEnergy gauss 1,by positivity,?_⟩
  intro r p
  have k : HasCompactSupport (window χ r) :=
    h.compact.mul_right (f' := Frequency.profile gauss r)
  refine ⟨profile_integrable (h.window_smooth _) k _,?_⟩
  have e := (gauss_int (zero_lt_one.trans_le p)).const_mul (3*C^2)
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity) e
    (Eventually.of_forall fun t => ?_)) ?_
  · dsimp only
    rw [h.window_deriv,window]
    exact price_aux p (c t).1 (c t).2
  rw [integral_const_mul]
  change 3*C^2 * profileEnergy (Frequency.profile gauss r) r ≤ _
  rw [profile_energy (gauss_smooth.differentiable (by simp)) (zero_lt_one.trans_le p)]
  exact le_of_eq (by ring)

end HalfAudit.Gaussian
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
