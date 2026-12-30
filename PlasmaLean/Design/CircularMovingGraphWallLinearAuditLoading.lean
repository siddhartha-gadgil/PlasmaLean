/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallLinearAuditGrowth

/-! # Uniform pointwise cost of the smoothing commutators -/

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

namespace Mollify

variable {D : Set Space} {d : Space → ℝ} {B V : Space → Space} {t : ℝ}
  {X R : ShellL2 D} {w : L2box D ℝ}

open Metric
variable {G : Space → ℝ} {L : ℝ}
variable {M C : ℝ} {x y : Space}

def source (X R : ShellL2 D) (w : L2box D ℝ) (y : Space) :=
  ‖X y‖ + ‖R y‖ + ‖w y‖

theorem source_mem (X R : ShellL2 D) (w : L2box D ℝ) :
    MemLp (source X R w) 2 (volume.restrict D) :=
  (((Lp.memLp X).norm).add (Lp.memLp R).norm).add (Lp.memLp w).norm

theorem source_bounds (X R : ShellL2 D) (w : L2box D ℝ) (y : Space) :
    ‖X y‖ ≤ source X R w y ∧ ‖R y‖ ≤ source X R w y ∧ ‖w y‖ ≤ source X R w y := by
  unfold source
  exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _)),
    (le_add_of_nonneg_left (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _)),
    le_add_of_nonneg_left (by positivity)⟩

theorem speed_cost (b : Growth D V B M) (p : 0 < t)
    (hx : x ∈ D) (hy : y ∈ D) (m : ‖x - point V t y‖ ≤ t)
    (c : ‖fderiv ℝ (kernel t) (x - point V t y)‖ * t ≤ scale t * C) :
    ‖fderiv ℝ (kernel t) (x - point V t y) (B x - (B y + t • fderiv ℝ V y (B y)))‖ ≤
      (C * (M * (1 + M) + M*M)) * scale t := by
  have z := b.pos
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  apply (mul_le_mul_of_nonneg_left (b.speed p hx hy m) (norm_nonneg _)).trans
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right c (by positivity : 0 ≤ M * (1+M)+M*M)).trans_eq (by ring)

theorem div_cost (b : Growth D V B M) (p : 0 < t) (hy : y ∈ D)
    (c : ‖fderiv ℝ (kernel t) (x - point V t y)‖ * t ≤ scale t * C) (z : Space) :
    ‖fderiv ℝ (kernel t) (x - point V t y) (t • fderiv ℝ V y z)‖ ≤
      (C * M) * scale t * ‖z‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos p,← mul_assoc]
  have q := (ContinuousLinearMap.le_opNorm (fderiv ℝ V y) z).trans
    (mul_le_mul_of_nonneg_right (b.dshift y hy) (norm_nonneg _))
  have h := (mul_nonneg (norm_nonneg _) p.le).trans c
  exact (mul_le_mul c q (norm_nonneg _) h).trans_eq (by ring)

end Mollify

end Audit
end WallLinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
