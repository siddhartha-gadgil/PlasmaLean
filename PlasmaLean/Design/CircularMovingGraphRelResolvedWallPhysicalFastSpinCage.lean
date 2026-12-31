/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastSpinMinimum
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastCollapse

/-! # Amplitude and support of the explicitly damped preparation -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse RelJump
open scoped Classical
namespace Resolved.WallPhysical.Fast
open Bath (Turn turn angularFactor angularStep turnLinear)
open Resolved.Angular

variable {r : Preparation} {c e R₀ A Y : ℝ} {Ω : Set Space} {x : Zone r c 1} {W : Data}
    (l : SpatialLaunch x e R₀ A Y Ω W)
include l

theorem spin_radial_mem_one : MemLp (radialSeed x e W) 1 Species.ν := by
  rw [scalar_mask]
  exact weighted_memLp l 1 (fun _ _ => measurable_const)
    (fun k _ _ _ => by cases k <;> norm_num [constantMask])

theorem spin_box {α : Fin 6 → ℝ} {s : ℝ} (n : ∀ i, 0 ≤ α i) (u : 0 ≤ s) :
    ∃ X : Total, ⇑X =ᵐ[Species.ν] spin x e W α s ∧ MemLp (⇑X) 2 Species.ν ∧
      Truncated R₀ X ∧ (∀ᵐ z ∂Species.ν, X z ∈ Icc 0 (A*Y)) := by
  have i (p : ℝ≥0∞) : MemLp (spin x e W α s) p Species.ν :=
    angular_memLp l (fun i => by fun_prop)
      (fun i r g => div_nonneg (n i) (pow_nonneg g _)) p u
  let X : Total := (i 1).toLp _
  have eq : ⇑X =ᵐ[Species.ν] spin x e W α s := (i 1).coeFn_toLp
  refine ⟨X,eq,(i 2).ae_eq eq.symm,?_,?_⟩
  · obtain ⟨_,_,v⟩ := piece_ball l
    filter_upwards [eq] with z q h
    rw [q]
    unfold spin Angular.angular limitTrace Angular.evolve
    apply Finset.sum_eq_zero
    intro k _
    exact mul_eq_zero_of_right _ (by
      by_contra g
      exact h (mem_closedBall_zero_iff.mpr (v k z.2.1 z.1 z.2.2 g).2))
  filter_upwards [eq] with z q
  rw [q]
  have a := enclosed l (a:=0) (b:=1) u α n z.1 z.2.1 z.2.2
    (fun v _ => by simpa using (l.cap (z.1,z.2.1,v)).1)
  have b := enclosed l (a:=A*Y) (b:=-1) u α n z.1 z.2.1 z.2.2
    (fun v _ => by simpa [← sub_eq_add_neg] using sub_nonneg.mpr (l.cap (z.1,z.2.1,v)).2)
  exact ⟨by simpa using a,sub_nonneg.mp (by simpa [← sub_eq_add_neg] using b)⟩

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
