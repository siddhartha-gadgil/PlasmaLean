/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchInequality

/-! # Use a single corrected test for the two entry signs -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Interval
namespace WallDiffusion
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open WallBirth Bath.Burn.Retain
variable {d l : ℝ} {S : Set Space}


variable {Q E : Measure Book} {K β N : ℝ} {A U : Set Space}

variable {G : Set Book}

namespace Touch
variable {δ σ η C R : ℝ} {φ ζ : Space → ℝ} {z : Kinetic.State} {V : Set Space}

variable {u : Jet Kinetic.State} {T : Set Kinetic.State} {B n : ℝ}

theorem work_neg (i : Fin 4) (φ : Space → ℝ) (u : Jet Kinetic.State) (z : Kinetic.State) :
    work i (-φ) (-u) z = work i φ u z := by
  change (-(u.1 z) - -φ z.2.1) * normal i (-φ) z = _
  rw [work, normal, normal, fderiv_neg]
  change _ * -(fderiv ℝ φ z.2.1 (SI.speed i z.2.2)) = _
  ring

theorem Budget.neg (j : Budget D y i ζ φ u δ r B n T) :
    Budget D y i ζ (-φ) (-u) δ r B n T := by
  refine ⟨j.one,j.smooth,j.chart.neg,j.unit,j.speed,(tests y i).neg_mem j.test,?_,?_,?_⟩
  · intro z
    change |-(u.1 z) - -φ z.2.1| ≤ _
    rw [neg_sub_neg,abs_sub_comm]
    exact j.value z
  · intro z h
    simpa only [Pi.neg_apply,abs_neg] using j.center z h
  filter_upwards [j.active] with z e
  change |-(u.2.1 z)| ≤ _ ∧ work i (-φ) (-u) z ∈ _ ∧
    (z ∈ T → _ ≤ work i (-φ) (-u) z)
  rw [work_neg,abs_neg]
  exact e

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
