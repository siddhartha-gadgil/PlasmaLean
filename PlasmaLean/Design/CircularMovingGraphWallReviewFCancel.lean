/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFDiv

/-! # Cancellation against constants removes zeroth-order commutator terms -/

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u : Space → E} {w A : Space → ℝ}

theorem cancel (m : MemLp u 2 volume) (c : Continuous w) (k : HasCompactSupport w)
    (x : Space) (l : ∀ y, ‖A y‖ ≤ w (x-y)) (i : Integrable A)
    (j : Integrable (fun y => A y • u y)) :
    ‖(∫ y, A y • u y) - (∫ y, A y) • u x‖ ≤
      ∫ y, w y * ‖u (x-y)-u x‖ := by
  let g := fun y => w (x-y) * ‖u y-u x‖
  have ml : LocallyIntegrable (fun y => ‖u y - u x‖) volume :=
    fun y => by
      obtain ⟨s,h,g⟩ := (m.locallyIntegrable (by norm_num)).sub
        (continuous_const (y := u x)).locallyIntegrable y
      exact ⟨s,h,g.norm⟩
  have ig : Integrable g :=
    ml.integrable_smul_left_of_hasCompactSupport
      (c.comp (continuous_const.sub continuous_id)) (test_compact k x)
  have r : (∫ y, w y * ‖u (x-y)-u x‖) = ∫ y, g y := by
    rw [← integral_sub_left_eq_self g volume x]
    simp only [g,sub_sub_cancel]
  rw [r,← integral_smul_const,← integral_sub j (i.smul_const _)]
  apply norm_integral_le_of_norm_le ig
  filter_upwards with y
  rw [← smul_sub,norm_smul]
  exact mul_le_mul_of_nonneg_right (l y) (norm_nonneg _)

theorem subtract (m : MemLp u 2 volume) (c : Continuous w) (k : HasCompactSupport w)
    (n : ∀ x, 0 ≤ w x) (a : (∫ x, w x) = 1) (x : Space) :
    ‖smooth w u x - u x‖ ≤ ∫ y, w y * ‖u (x-y)-u x‖ := by
  have h := cancel (A := fun y => w (x-y)) m c k x
    (fun y => (Real.norm_of_nonneg (n _)).le)
    ((c.integrable_of_hasCompactSupport k).comp_sub_left x) (smooth_integrable m c k x)
  rw [integral_sub_left_eq_self w volume x,a,one_smul] at h
  exact h

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
