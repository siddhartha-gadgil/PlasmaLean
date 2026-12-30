/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallReviewFAverage

/-! # Vanishing errors with shrinking support and a uniform kernel budget -/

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

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {u : Space → E} {w : ℝ → Space → ℝ} {a : ℝ → Space → F} {M : ℝ}

theorem shrinking (m : MemLp u 2 volume)
    (k : ∀ t > 0, Continuous (w t) ∧ HasCompactSupport (w t) ∧
      (∀ x, 0 ≤ w t x) ∧ (∫ y, w t y) ≤ M)
    (s : ∀ r > (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), tsupport (w t) ⊆ closedBall 0 r)
    (ma : ∀ t > 0, AEStronglyMeasurable (a t) volume)
    (h : ∀ t > 0, ∀ x, ‖a t x‖ ≤ ∫ y, w t y * ‖u (x-y) - u x‖) :
    Tendsto (fun t => eLpNorm (a t) 2 volume) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε pε
  have sm : Tendsto (fun η : ℝ≥0∞ => ENNReal.ofReal M * η) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ENNReal.continuous_const_mul (a := ENNReal.ofReal M)
      ENNReal.ofReal_ne_top).continuousAt (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  obtain ⟨η,pη,l⟩ := (eventually_mem_nhdsWithin.and (sm.eventually (gt_mem_nhds pε))).exists
  obtain ⟨r,pr,b⟩ := nhds_basis_closedBall.mem_iff.mp
    ((translation m).eventually (gt_mem_nhds (show 0 < η from pη)))
  filter_upwards [s r pr,eventually_mem_nhdsWithin] with t sub ht
  obtain ⟨c,cp,n,d⟩ := k t ht
  refine (average m c cp n (ma t ht) (h t ht)
    (η := η) (fun _ hy => (show _ < η from b (sub hy)).le)).trans ?_
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal d) η).trans l.le

end Friedrichs
end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
