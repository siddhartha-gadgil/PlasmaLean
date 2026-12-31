/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallTouchCost

/-! # Vanish outside the patch and the narrow strip on the starting side -/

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

theorem silent {u : Jet Kinetic.State} (p : 0 < δ)
    (v : z.2.1 ∉ trace φ ζ δ) (h : z.2.1 ∉ risk φ ζ) :
    (sensor y i ζ φ δ u).1 z = 0 ∧ low y i ζ φ δ u z = 0 := by
  rw [sensor_value, low]
  by_cases s : z.2.1 ∈ tsupport ζ
  · have m : φ z.2.1 ≤ 0 := not_lt.mp fun l => h ⟨s,l⟩
    have w : δ < |φ z.2.1| := not_le.mp fun l => v ⟨s,l⟩
    rw [abs_of_nonpos m] at w
    have g : level φ δ z.2.1 < -(1 / 4) := by
      rw [level, inv_mul_eq_div, div_lt_iff₀ p]
      linarith
    obtain ⟨e,l,_⟩ := bend_off g
    simp [layer_value,e,l]
  have e : ζ =ᶠ[𝓝 z.2.1] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp s
  simp [normal,e.self_of_nhds,e.fderiv_eq (𝕜 := ℝ)]

end Touch
end WallDiffusion
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
