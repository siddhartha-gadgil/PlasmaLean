/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Theory.Fields.QSBallEstimate
public import PlasmaLean.Design.CircularMovingGraphRelMatchedRayBalance

/-! # A smooth force-balanced launch for every two-interface device -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

namespace Ray
open Vacuum QSRank

open PhaseData Dilute.FirstFlux Forms CoilControl CoilControl.SmoothBoundary CurvedFace Mollifier Mollifier.Residual

variable {τ β : ℝ} {v : Device τ β} {u : Traces v} {J : Gaps u}
  {P : Profiles J} {r M : ℝ} {W : Set Space}


open Kernel LaunchStress

/-- The charge and the momentum spectrum do not enter the choice of
stress. No stress, residual, or compactness assumptions are imposed
on the device here. -/
theorem smooth_family (v : Device τ β) (o : IsOpen W) (i : faces v ⊆ W) :
    ∃ u : Traces v, ∃ J : Gaps u, ∃ M : ℝ, ∃ S : ℝ → MatrixField, 0 < M ∧
      ∀ {a : Preparation} {c N : ℝ} (z : Zone a c N) {q : ℝ}, 0 < q →
      ∃ w₀ Rₘ C D : ℝ, 0 < w₀ ∧ 0 < Rₘ ∧ 0 < C ∧ 0 < D ∧
        ∀ w : ℝ, w₀ ≤ w → ∀ᶠ L : ℝ in atTop,
          Initial v z W q w L Rₘ C D M (launch z q (J.state w L (S (w/L)))) := by
  obtain ⟨u⟩ := Mollifier.traces v
  obtain ⟨J⟩ := Mollifier.gaps u
  obtain ⟨P⟩ := Residual.profiles J
  exact ⟨u,J,LaunchStress.family o i (solved P o i)⟩

/-- Convolution resolves the magnetic sheets. The particle distribution
carries the resulting curl pointwise with zero momentum, zero charge,
and zero divergence of the combined particle and magnetic stress. -/
theorem smooth_launch {a : Preparation} {c N q : ℝ} (v : Device τ β)
    (z : Zone a c N) (pq : 0 < q) (o : IsOpen W) (i : faces v ⊆ W) :
    Realized v z W q := by
  obtain ⟨u⟩ := Mollifier.traces v
  obtain ⟨J⟩ := Mollifier.gaps u
  obtain ⟨P⟩ := Residual.profiles J
  exact realize z pq o i (solved P o i)

end Ray

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
