/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneDiv

/-! # Plane test for a stress corrected by a solenoidal row -/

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


def test (e : Space) (D : ℝ) (A j : Space → Space) (x : Space) :=
  bump (level e D x) • A x + integ bump (level e D x) • j x

theorem test_smooth (cj : ContDiff ℝ 1 j)
    (s : ∀ x, 0 ≤ level e D x → ContDiffAt ℝ 1 A x) :
    ContDiff ℝ 1 (test e D A j) := by
  refine ContDiff.add ?_ (((integ_smooth bump_smooth.continuous).comp
    (level_smooth e D)).smul cj)
  apply contDiff_iff_contDiffAt.mpr
  intro y
  rcases lt_or_ge (level e D y) 0 with l|l
  · apply (contDiffAt_const (c:=(0:Space))).congr_of_eventuallyEq
    filter_upwards [(level_smooth e D).continuous.continuousAt.eventually
      (gt_mem_nhds l)] with z hz
    rw [bump_zero (le_of_lt hz),zero_smul]
  exact (bump_smooth.comp (level_smooth e D)).contDiffAt.smul (s y l)

theorem test_div (cj : ContDiff ℝ 1 j) (dj : ∀ z, fieldDiv j z = 0)
    (s : ∀ x, 0 ≤ level e D x → ContDiffAt ℝ 1 A x) (x : Space) :
    fieldDiv (test e D A j) x =
      max (level e D x) 0 * ⟪A x,e⟫ + bump (level e D x) * (fieldDiv A x + ⟪e,j x⟫) := by
  have h := cj.differentiable one_ne_zero x
  have r := (((integ_smooth bump_smooth.continuous).comp
    (level_smooth e D)).smul cj).differentiable one_ne_zero x
  unfold test
  rcases lt_or_ge (level e D x) 0 with l|l
  · have g : (fun y => bump (level e D y) • A y + integ bump (level e D y) • j y)
        =ᶠ[𝓝 x] (fun y => integ bump (level e D y) • j y) := by
      filter_upwards [(level_smooth e D).continuous.continuousAt.eventually
        (gt_mem_nhds l)] with z hz
      rw [bump_zero (le_of_lt hz),zero_smul,zero_add]
    rw [fieldDiv,g.fderiv_eq]
    change fieldDiv (fun y => integ bump (level e D y) • j y) x = _
    rw [div_level h (integ_deriv bump_smooth.continuous _),dj,bump_zero l.le,max_eq_right l.le]
    ring
  have d := s x l
  have v := ((bump_smooth.comp (level_smooth e D)).contDiffAt.smul d).differentiableAt one_ne_zero
  erw [div_sum v r]
  change fieldDiv (fun y => bump (level e D y) • A y) x +
    fieldDiv (fun y => integ bump (level e D y) • j y) x = _
  rw [div_level (d.differentiableAt one_ne_zero) (bump_deriv _),
    div_level h (integ_deriv bump_smooth.continuous _),dj,real_inner_comm e (j x)]
  ring

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
