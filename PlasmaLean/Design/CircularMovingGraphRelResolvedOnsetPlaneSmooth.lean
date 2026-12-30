/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedOnsetPlaneContinuous

/-! # First-order regularity of cold weights times stress rows -/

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


theorem smooth (k : ContDiff ℝ 1 κ) (n : ∀ x, 0 ≤ κ x)
    (a : ContDiff ℝ 1 A) (c : 0 < C) (f : κ x < η) (g : κ x < δ)
    (b : ∀ z, κ z ≤ δ → ‖A z‖ ≤ C * κ z)
    (v : ContinuousOn H (Icc 0 η)) (s : ∀ t ∈ Ioc 0 η, ContDiffAt ℝ 1 H t)
    (l : Tendsto (fun t => t * deriv H t) (𝓝[>] 0) (𝓝 0)) :
    ContDiffAt ℝ 1 (fun z => H (κ z) • A z) x := by
  let U := {y | κ y < η} ∩ {y | κ y < δ}
  have o : IsOpen U := (isOpen_lt k.continuous continuous_const).inter
    (isOpen_lt k.continuous continuous_const)
  have j (y : Space) (r : y ∈ U) : ∀ᶠ z in 𝓝 y, ‖A z‖ ≤ C * κ z := by
    filter_upwards [o.mem_nhds r] with z hz
    exact b z (le_of_lt hz.2)
  refine ContDiffOn.contDiffAt (s:=U) ?_ (o.mem_nhds ⟨f,g⟩)
  rw [show (1 : ℕ∞ω) = 0+1 from (zero_add _).symm,contDiffOn_succ_iff_fderiv_of_isOpen o,
    contDiffOn_zero]
  refine ⟨fun y r => (derivative k n a r.1 (j y r) v s).differentiableAt.differentiableWithinAt,
    fun h => by simp at h,?_⟩
  intro y r
  apply ContinuousAt.continuousWithinAt
  rcases (n y).eq_or_lt with i|i
  · exact continuous_jet k n a i.symm c r.1 (j y r) v s l
  exact (((s _ ⟨i,le_of_lt r.1⟩).comp y k.contDiffAt).smul
    a.contDiffAt).continuousAt_fderiv one_ne_zero

end Plane

end Onset

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
