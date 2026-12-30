/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneWeights

/-! # Flatness of vanishing stress rows at the vacuum edge -/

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


theorem flat (k : ContDiff ℝ 1 κ) (n : ∀ x, 0 ≤ κ x)
    (f : κ x = 0) (b : ∀ᶠ z in 𝓝 x, ‖A z‖ ≤ C * κ z) :
    A x = 0 ∧ HasFDerivAt A (0 : Space →L[ℝ] Space) x := by
  have a : A x = 0 := by
    have e := b.self_of_nhds
    rw [f,mul_zero] at e
    exact norm_le_zero_iff.mp e
  have q : IsLocalMin κ x := by
    filter_upwards with y
    exact f.le.trans (n y)
  have g := (k.differentiable one_ne_zero x).hasFDerivAt.isLittleO
  rw [q.fderiv_eq_zero,f] at g
  simp at g
  refine ⟨a,HasFDerivAt.of_isLittleO ?_⟩
  simp [a]
  refine (IsBigO.of_bound C ?_).trans_isLittleO g
  filter_upwards [b] with y hy
  rwa [Real.norm_of_nonneg (n y)]

theorem flat_weighted (k : ContDiff ℝ 1 κ) (n : ∀ x, 0 ≤ κ x)
    (f : κ x = 0) (b : ∀ᶠ z in 𝓝 x, ‖A z‖ ≤ C * κ z)
    (v : ContinuousAt (H ∘ κ) x) :
    HasFDerivAt (fun z => H (κ z) • A z) (0 : Space →L[ℝ] Space) x := by
  obtain ⟨a,d⟩ := flat k n f b
  have t := (v.tendsto.isBigO_one ℝ).smul_isLittleO d.isLittleO
  apply HasFDerivAt.of_isLittleO
  simpa [a] using t

theorem comp_continuous (k : ContDiff ℝ 1 κ) (n : ∀ x, 0 ≤ κ x)
    (f : κ x < η) (v : ContinuousOn H (Icc 0 η)) :
    ContinuousAt (H ∘ κ) x := by
  refine (v _ ⟨n x,f.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨k.continuous.continuousAt,?_⟩)
  filter_upwards [k.continuous.continuousAt.eventually (gt_mem_nhds f)] with z hz
  exact ⟨n z,hz.le⟩

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
