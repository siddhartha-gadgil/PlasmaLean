/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyOuterLaunchPoseCompact

/-! # Limits of normalized frame differences -/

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

namespace Homology

open Hyperbolic Interior

namespace Outer

namespace LaunchTest

open Outer.Affine Outer.Slip

namespace Pose

open Triple Symmetry

variable {D : Set Space} {Q : ℝ → Space ≃ₜ Space}
    {x y w n : Space} {t s ε : ℝ} {P B : Frame}
    {C : ℕ → Frame} {r : ℕ → ℝ}


def ratio (C P : Frame) := ‖C-P‖⁻¹ • (C-P)

theorem ratio_unit (h : B ≠ P) : ‖ratio B P‖ = 1 := by
  rw [ratio,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

theorem ratio_subseq (h : ∀ i, C i ≠ P) :
    ∃ B : Frame, ‖B‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => ratio (C (φ i)) P) atTop (𝓝 B) := by
  obtain ⟨B,l,φ,m,d⟩ := (isCompact_sphere (0:Frame) 1).tendsto_subseq
    (x:=fun i => ratio (C i) P) (fun i => by rw [mem_sphere,dist_zero_right,ratio_unit (h i)])
  exact ⟨B,by simpa [mem_sphere] using l,φ,m,d⟩

theorem scale_ratio (h : B ≠ P) (x : Space) :
    act B x = act P x + ‖B-P‖ • act (ratio B P) x := by
  have d : ‖B-P‖ • ratio B P = B-P := smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)) _
  have e : act (‖B-P‖ • ratio B P) x = ‖B-P‖ • act (ratio B P) x := by
    simp [act,smul_add]
  rw [← e,d]
  change B.1 x + B.2 = P.1 x + P.2 + (B.1 x - P.1 x + (B.2 - P.2))
  abel

theorem ratio_pair (h : B ≠ P) (a : Isometry (act B)) (e : Isometry (act P))
    (x y : Space) :
    let w := act (ratio B P) x - act (ratio B P) y
    2 * ⟪act P x-act P y,w⟫ + ‖B-P‖ * ‖w‖^2 = 0 := by
  have j := (a.dist_eq x y).trans (e.dist_eq x y).symm
  rw [dist_eq_norm,dist_eq_norm,scale_ratio h,scale_ratio h y,add_sub_add_comm,← smul_sub] at j
  have l := norm_add_sq_real (act P x-act P y)
    (‖B-P‖ • (act (ratio B P) x - act (ratio B P) y))
  rw [j,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at l
  dsimp only
  apply (mul_eq_zero.mp (show ‖B-P‖ *
    (2 * ⟪act P x-act P y,act (ratio B P) x - act (ratio B P) y⟫ +
      ‖B-P‖ * ‖act (ratio B P) x - act (ratio B P) y‖^2) = 0 from
      by linarith only [l])).resolve_left
  exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)

theorem ratio_limit (h : ∀ i, C i ≠ P) (a : ∀ i, Isometry (act (C i)))
    (e : Isometry (act P)) (l : Tendsto C atTop (𝓝 P))
    (d : Tendsto (fun i => ratio (C i) P) atTop (𝓝 B)) (x y : Space) :
    ⟪act P x-act P y,act B x-act B y⟫ = 0 := by
  have j := (act_limit d (tendsto_const_nhds (x:=x))).sub
    (act_limit d (tendsto_const_nhds (x:=y)))
  have k := (l.sub (tendsto_const_nhds (x:=P))).norm
  have p : Continuous (fun q : ℝ × Space => 2 * ⟪act P x-act P y,q.2⟫ + q.1 * ‖q.2‖^2) :=
    by fun_prop
  have m := p.continuousAt.tendsto.comp (k.prodMk_nhds j)
  have u := tendsto_nhds_unique m
    ((tendsto_const_nhds (x:=(0:ℝ))).congr' (Eventually.of_forall fun i =>
      (ratio_pair (h i) (a i) e x y).symm))
  simpa using u

end Pose

end LaunchTest

end Outer

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
