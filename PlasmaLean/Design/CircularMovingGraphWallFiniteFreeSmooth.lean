/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphWallFiniteFreeExact
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundSmooth
public import PlasmaLean.Design.CircularMovingGraphRelBackgroundFamily
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothStrong
public import PlasmaLean.Design.CircularMovingGraphMaxwellSmoothMatch

/-! # Preservation of weak closedness under spatial smoothing -/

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

open WallPath.Nonlinear Stress Metric
open Liouville PlasmaLean.Design.ShapedWallSheet

open CurvedFace

namespace WallPath.Nonlinear.Audit
open FiniteLift WallVacuum

open MaxwellGroup RelBackground NormedSpace
open Bath.Burn.Rel.Flight Bath.Burn.Rel.Flight.Species

variable {P B : Space → Space}

/-- The scalar test identity for a distributionally closed one-form. -/
def WeakClosed (P : Space → Space) : Prop :=
  ∀ ψ : Space → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ e : Space,
    (∫ x, fderiv ℝ ψ x (cross e (P x))) = 0

theorem WeakClosed.smooth (h : WeakClosed P) (m : MemLp P 2 volume)
    (k : MaxwellGroup.Kernel) (x : Space) :
    fieldCurl ((incident m k).val 0) x = 0 := by
  let V := (incident m k).val 0
  have a := m.locallyIntegrable (by norm_num)
  have c : ContDiff ℝ 1 (fun v => k.f (x-v)) :=
    (k.smooth.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have p : HasCompactSupport (fun v => k.f (x-v)) :=
    k.compact.comp_homeomorph (Homeomorph.subLeft x)
  apply ext_inner_left ℝ
  intro e
  have f : (fun y => cross e (V y)) =
      (fun u => ∫ y, k.f (u-y) • (crossBilinear e ∘ P) y) := by
    funext u
    change crossBilinear e ((incident m k).val 0 u) = _
    rw [incident_convolution,← (crossBilinear e).integral_comp_comm
      (show Integrable (fun y => k.f (u-y) • P y) volume from
        k.compact.convolutionExists_right multiply a k.smooth.continuous u)]
    simp
  have d := div_cross_const V x ((incident m k).diff 0 x) e
  rw [f,div_convolution k (local_action (crossBilinear e) a)] at d
  rw [inner_zero_right]
  exact (neg_injective d.symm).trans (h _ c p e)

theorem support_smooth (m : MemLp P 2 volume) (p : HasCompactSupport P)
    (k : MaxwellGroup.Kernel) : HasCompactSupport ((incident m k).val 0) := by
  rw [funext (incident_convolution m k 0)]
  exact HasCompactSupport.convolution (μ := volume) multiply p k.compact

end WallPath.Nonlinear.Audit

end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
