/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneSmooth

/-! # A one-sided plane test and its primitive -/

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


def integ (f : ℝ → ℝ) (t : ℝ) := ∫ u in (0:ℝ)..t, f u

theorem integ_deriv {f : ℝ → ℝ} (c : Continuous f) (t : ℝ) :
    HasDerivAt (integ f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    c.stronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt

theorem integ_smooth {f : ℝ → ℝ} (c : Continuous f) : ContDiff ℝ 1 (integ f) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (integ_deriv c t).differentiableAt,?_⟩
  rw [show deriv (integ f) = f from funext fun t => (integ_deriv c t).deriv]
  exact c

def bump := integ (fun t => max t 0)

theorem bump_deriv (t : ℝ) : HasDerivAt bump (max t 0) t :=
  integ_deriv (continuous_id.max continuous_const) t

theorem bump_smooth : ContDiff ℝ 1 bump := integ_smooth (continuous_id.max continuous_const)

theorem bump_zero {t : ℝ} (s : t ≤ 0) : bump t = 0 := by
  unfold bump integ
  refine Eq.trans (intervalIntegral.integral_congr (g:=fun _ => (0:ℝ)) ?_)
    intervalIntegral.integral_zero
  rw [uIcc_of_ge s]
  exact fun _ r => max_eq_right r.2

theorem bump_nonneg {t : ℝ} (s : 0 ≤ t) : 0 ≤ bump t :=
  intervalIntegral.integral_nonneg s (fun _ _ => le_max_right _ _)

def level (e : Space) (D : ℝ) (x : Space) := ⟪x,e⟫ - D

theorem level_deriv (e : Space) (D : ℝ) (x : Space) :
    HasFDerivAt (level e D) (toDual ℝ Space e) x := by
  have u : level e D = fun y => toDual ℝ Space e y - D := by
    ext y
    exact congrArg (· - D) (real_inner_comm e y)
  rw [u]
  exact (toDual ℝ Space e).hasFDerivAt.sub_const D

theorem level_smooth (e : Space) (D : ℝ) : ContDiff ℝ 1 (level e D) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (level_deriv e D x).differentiableAt,?_⟩
  rw [show fderiv ℝ (level e D) = fun _ => toDual ℝ Space e from
    funext fun x => (level_deriv e D x).fderiv]
  exact continuous_const

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
