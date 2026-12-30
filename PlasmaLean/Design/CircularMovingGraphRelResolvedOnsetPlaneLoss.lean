/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneDivPositive

/-! # Absorption of the two logarithmic slopes in an outer cap -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Rel.Kernel.Local.Reaction (Parameters Activation)
open Rel.Transfer (Sensors)
open Rel.Transfer.Sensors (shift)
open scoped Interval
open Mollifier Mollifier.Residual

namespace Onset

open InnerProductSpace

variable {w : ℝ} {x z e : Space} {O : Set Space}

namespace Plane
open Asymptotics

variable {κ : Space → ℝ} {A : Space → Space} {H : ℝ → ℝ} {C η δ : ℝ}

variable {P Q j : Space → Space} {D a : ℝ} {h g : ℝ → ℝ}


def loss (h g : ℝ → ℝ) (C a t : ℝ) :=
  |t * deriv h t / h t| * (C+a) + |t * deriv g t / h t| * C

theorem loss_small (v : Weights h g η) (C : ℝ) (p : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ Ioo 0 r, loss h g C a t < a/2 := by
  have s := (v.hlim.abs.mul_const (C+a)).add (v.glim.abs.mul_const C)
  rw [abs_zero,zero_mul,zero_mul,zero_add] at s
  obtain ⟨r,b,l⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (s.eventually
    (gt_mem_nhds (half_pos p)))
  exact ⟨r,b,fun _ y => l y⟩

theorem loss_term {t d : ℝ} (r : 0 < t) (v : 0 < h t) (L : Space →L[ℝ] ℝ)
    (b : ‖x‖ ≤ C * t) :
    |d * L x| ≤ |t*d/h t| * C * (h t * ‖L‖) := by
  rw [abs_mul,abs_div,abs_mul,abs_of_pos r,abs_of_pos v]
  calc
    _ ≤ |d| * (‖L‖ * (C*t)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [← Real.norm_eq_abs]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
    _ = _ := by field_simp

theorem absorb (L : Space →L[ℝ] ℝ) {t : ℝ} {U V : Space}
    (r : 0 < t) (v : 0 < h t) (p : 0 < a)
    (b : ‖U‖ ≤ (C+a)*t) (c : ‖V‖ ≤ C*t)
    (f : loss h g C a t < a/2) (m : ‖L‖ ≤ -2 * L e) :
    0 ≤ deriv h t * L U - deriv g t * L V - a*h t * L e := by
  have k : |deriv h t * L U| + |deriv g t * L V| ≤ -(a*h t * L e) := by
    refine (add_le_add (loss_term r v L b) (loss_term r v L c)).trans ?_
    rw [← add_mul]
    refine (mul_le_mul_of_nonneg_right f.le (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left m (mul_pos p v).le]
  linarith only [k,neg_le_abs (deriv h t * L U),le_abs_self (deriv g t * L V)]

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
