/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneObstruct

/-! # Directional bounds for the correction to the velocity stress -/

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


def adjust (a : ℝ) (κ : Space → ℝ) (e : Space) (Q : Space → Space) (x : Space) :=
  Q x - (a * κ x) • e

def row (a : ℝ) (κ : Space → ℝ) (e : Space) (P Q : Space → Space) (h g : ℝ → ℝ)
    (x : Space) := h (κ x) • adjust a κ e Q x - g (κ x) • P x

theorem adjust_smooth (k : ContDiff ℝ 1 κ) (q : ContDiff ℝ 1 Q) :
    ContDiff ℝ 1 (adjust a κ e Q) :=
  q.sub ((contDiff_const.mul k).smul contDiff_const)

theorem adjust_bound (u : ‖e‖ = 1) (p : 0 < a) (n : 0 ≤ κ x)
    (b : ‖Q x‖ ≤ C * κ x) : ‖adjust a κ e Q x‖ ≤ (C+a) * κ x := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg p.le n),u,mul_one,add_mul]
  exact add_le_add_left b _

theorem row_sign (u : ‖e‖ = 1)
    (l : 2*a*κ x*h (κ x) ≤ ⟪h (κ x) • Q x - g (κ x) • P x,e⟫) :
    a*κ x*h (κ x) ≤ ⟪row a κ e P Q h g x,e⟫ := by
  unfold row adjust
  rw [inner_sub_left,real_inner_smul_left,inner_sub_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,u]
  rw [inner_sub_left,real_inner_smul_left] at l
  linarith only [l]

theorem row_zero (t : κ x = 0) (b : ‖P x‖ ≤ C * κ x) (d : ‖Q x‖ ≤ C * κ x) :
    row a κ e P Q h g x = 0 := by
  rw [t,mul_zero] at b d
  simp [row,adjust,t,norm_le_zero_iff.mp b,norm_le_zero_iff.mp d]

theorem row_compact (m : HasCompactSupport κ)
    (b : ∀ z, κ z = 0 → ‖P z‖ ≤ C * κ z ∧ ‖Q z‖ ≤ C * κ z) :
    HasCompactSupport (row a κ e P Q h g) := by
  apply hasCompactSupport_of_vanish (show IsCompact (tsupport κ) from m)
  intro z hz
  have t := image_eq_zero_of_notMem_tsupport hz
  exact row_zero t (b z t).1 (b z t).2

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
