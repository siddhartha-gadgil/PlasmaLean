/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallFiniteEvolutionHomologyData

/-! # Affine and resting regions of a material slice -/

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

variable {D E W : Set Space} {P : ℝ → Space ≃ₜ Space} {I : Set ℝ}
    {μ p ρ γ t k T τ L : ℝ} {B : Space → Space} {x : Space}
    {N : ℝ → Space → ℝ} {U G : ℝ → Space → Space} {φ : Space → ℝ}

open Drift

namespace Slice

variable (h : Slice φ k P t)
include h

theorem high_eq (d : Continuous φ) (hx : 25/32 < φ x) :
    ⇑(P t) =ᶠ[𝓝 x] (fun y => a k t • y) := by
  filter_upwards [d.continuousAt.eventually (lt_mem_nhds hx)] with y hy
  exact (h.high y hy).1

theorem low_eq (d : Continuous φ) (hx : φ x < 7/32) : ⇑(P t) =ᶠ[𝓝 x] id := by
  filter_upwards [d.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  exact (h.low y hy).1

theorem high_F (d : Continuous φ) (hx : 25/32 < φ x) :
    Material.F P t x = a k t • ContinuousLinearMap.id ℝ Space := by
  rw [Material.F,(h.high_eq d hx).fderiv_eq]
  exact ((hasFDerivAt_id x).const_smul (a k t)).fderiv

theorem low_F (d : Continuous φ) (hx : φ x < 7/32) :
    Material.F P t x = ContinuousLinearMap.id ℝ Space :=
  (h.low_eq d hx).fderiv_eq.trans (fderiv_id ..)

theorem at_time : ContDiff ℝ 1 (P t) :=
  (show ContDiff ℝ 2 (P t) from
    h.regular.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)


theorem image_transition :
    P t '' transition φ ⊆ testing φ := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,b⟩ := abs_lt.mp (h.close x)
  change φ x ∈ Icc _ _ at hx
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩


theorem cover (d : Cut φ D E) :
    testing φ ⊆ P t '' (E \ D) := by
  intro y hy
  let x := (P t).symm y
  have g : P t x = y := (P t).apply_symm_apply y
  obtain ⟨a,b⟩ := abs_lt.mp (h.close x)
  rw [g] at a b
  change φ y ∈ Ioo _ _ at hy
  refine ⟨x,⟨d.shell (subset_tsupport _ ?_),?_⟩,g⟩
  · show φ x ≠ 0
    linarith [hy.1]
  intro m
  have e : φ x = 1 := d.core (subset_closure m)
  linarith [hy.2]


theorem still (d : Cut φ D E) {x : Space}
    (k : x ∉ E) : P t x = x := by
  have z := image_eq_zero_of_notMem_tsupport (f:=φ) (x:=x) (fun a => k (d.shell a))
  exact (h.low _ (by rw [z]; norm_num)).1

theorem fixed_gap (d : Cut φ D E) (W : Set Space) :
    P t '' (W \ E) = W \ E := by
  have e : EqOn (P t) id (W \ E) := fun _ a => h.still d a.2
  exact e.image_eq.trans (image_id _)



end Slice

end Homology

end Evolution

end WallPath.Nonlinear
end Persist.GraphMetric
end PlasmaLean.Circular.Construction.Flow
