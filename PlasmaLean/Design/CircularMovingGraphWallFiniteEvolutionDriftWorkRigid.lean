/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionDriftWorkBand

/-! # Work of a translating piece in material coordinates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

namespace WallPath
namespace Nonlinear

namespace Evolution

open Material WallVacuum Interior
namespace Drift

variable {φ : Space → ℝ} {c : Space} {P : ℝ → Space ≃ₜ Space} {t : ℝ}
    {D E : Set Space} {μ p ρ γ : ℝ} {B V X Z : Space → Space}

theorem Slice.high_eq (h : Slice φ c P t) (d : Continuous φ) {x : Space}
    (k : 25/32 < φ x) : ⇑(P t) =ᶠ[𝓝 x] (fun y => y + t • c) := by
  filter_upwards [d.continuousAt.eventually (lt_mem_nhds k)] with y hy
  exact (h.high y hy).1

theorem Slice.low_eq (h : Slice φ c P t) (d : Continuous φ) {x : Space}
    (k : φ x < 7/32) : ⇑(P t) =ᶠ[𝓝 x] id := by
  filter_upwards [d.continuousAt.eventually (gt_mem_nhds k)] with y hy
  exact (h.low y hy).1

theorem Slice.rigid (h : Slice φ c P t) (d : Continuous φ) {x : Space}
    (k : x ∉ transition φ) :
    Material.F P t x = ContinuousLinearMap.id ℝ Space ∧ Material.acceleration P t x = 0 := by
  by_cases a : φ x < 7/32
  · exact ⟨(h.low_eq d a).fderiv_eq.trans (fderiv_id ..),(h.low x a).2⟩
  have b : 25/32 < φ x := lt_of_not_ge (fun m => k ⟨le_of_not_gt a,m⟩)
  refine ⟨?_,(h.high x b).2⟩
  rw [Material.F,(h.high_eq d b).fderiv_eq,fderiv_add_const (f:=fun y : Space => y)]
  exact fderiv_id ..

theorem Slice.off_work (h : Slice φ c P t) (d : Continuous φ) {x : Space}
    (k : x ∉ transition φ) (B V : Space → Space) (μ p ρ γ : ℝ) :
    piolaWork B P μ p ρ γ t V x = first V B (μ*p) x := by
  obtain ⟨g,a⟩ := h.rigid d k
  have j : Material.J P t x = 1 := by
    rw [Material.J,g]
    exact LinearMap.det_id
  rw [piolaWork,piolaAt,contract_piola,stress_image (h.positive x),contract_cauchy,
    j,g,a]
  simp [first,fieldDiv,total,ContinuousLinearMap.det]
  exact real_inner_comm ..

end Drift
end Evolution
end Nonlinear
end WallPath
end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
