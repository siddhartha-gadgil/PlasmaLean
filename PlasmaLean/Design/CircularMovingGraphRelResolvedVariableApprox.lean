/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedVariableOuter

/-! # Approximation of C¹ position factors on the particle chamber -/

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

open Mild.Pulse.Spatial Cuts Bath.Burn.Retain
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors
open Gross.Tree.Kinetic
open MeasureTheory.Measure
open Gross Gross.Tree Gross.Transition
namespace Maximal.Spatial
open Orbit.Magnetic
variable {W D A : Set Space} {y : SI.System W} {i : Fin 4} {z : Book} {P : Measure Book}
    {T : Set ℝ} {δ a b t ε : ℝ}
variable {u v : Gross.Transition.Jet Gross.Tree.Kinetic.State} {r c : ℝ}
variable {g : Gross.Tree.Kinetic.State → ℝ} {φ ψ : Space → ℝ}

theorem smooth_compact (a : ContDiff ℝ 1 φ) (k : HasCompactSupport φ) (p : 0 < ε) :
    ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ ∀ x, |g x - φ x| ≤ ε ∧
      ‖fderiv ℝ g x - fderiv ℝ φ x‖ ≤ ε := by
  have d := a.continuous_fderiv one_ne_zero
  obtain ⟨r,pr,h⟩ := uniformContinuous_iff.mp (k.uniformContinuous_of_continuous a.continuous) ε p
  obtain ⟨s,ps,j⟩ := uniformContinuous_iff.mp
    ((k.fderiv ℝ).uniformContinuous_of_continuous d) ε p
  let t := min r s
  have pt : 0 < t := lt_min pr ps
  let u : ContDiffBump (0 : Space) := ⟨t/2,t,half_pos pt,half_lt_self pt⟩
  let M := ContinuousLinearMap.lsmul ℝ ℝ (E:=ℝ)
  have i : LocallyIntegrable (u.normed volume) volume := u.continuous_normed.locallyIntegrable
  refine ⟨convolution (u.normed volume) φ M volume,
    u.hasCompactSupport_normed.contDiff_convolution_left M u.contDiff_normed
      a.continuous.locallyIntegrable,fun z => ⟨?_,?_⟩⟩
  · rw [← Real.dist_eq]
    exact ContDiffBump.dist_normed_convolution_le (φ:=u) a.continuous.aestronglyMeasurable
      fun x hx => (h ((mem_ball.mp hx).trans_le (min_le_left _ _))).le
  rw [(k.hasFDerivAt_convolution_right M i a z).fderiv,← dist_eq_norm,
    show M.precompR Space = ContinuousLinearMap.lsmul ℝ ℝ (E:=Space →L[ℝ] ℝ) by rfl]
  exact ContDiffBump.dist_normed_convolution_le (φ:=u) d.aestronglyMeasurable
    fun x hx => (j ((mem_ball.mp hx).trans_le (min_le_right _ _))).le

theorem approximate (a : ContDiff ℝ 1 φ) (k : IsCompact A) (p : 0 < ε) :
    ∃ g : Space → ℝ, ContDiff ℝ ∞ g ∧ ∀ x ∈ A, |g x - φ x| ≤ ε ∧
      ‖fderiv ℝ g x - fderiv ℝ φ x‖ ≤ ε := by
  obtain ⟨u,b,c,m⟩ := cut_regular k isOpen_univ (subset_univ _) (by norm_num) a.contDiffOn
  obtain ⟨v,h,l⟩ := smooth_compact b c p
  refine ⟨v,h,?_⟩
  intro x e
  simpa only [(m x e).self_of_nhds,(m x e).fderiv_eq] using l x

end Maximal.Spatial

end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
