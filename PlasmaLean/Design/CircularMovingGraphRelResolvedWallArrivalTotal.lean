/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallArrivalSupport

/-! # Kinetic joules carried by all four species on first contact -/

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
namespace WallArrival
open Gross.Tree.Kinetic
open Gross Gross.Tree Transition
open Orbit.Magnetic
open Rel.Collision (H H_pos H_sq H_lipschitz timelike)

variable {W D : Set Space} {y : SI.System W} {i : Fin 4}
    {m r α M P : ℝ} {p q x : Space} {χ : Space → ℝ}

open TopologicalSpace Bath.Burn.Retain
variable {U : Set Space} {Q : Measure Book} {t : ℝ}

theorem first_bound (q : Process D y i Q) (b : Cuts.Regular D)
    (u : WallDiffusion.Support D y i P)
    (p : ∀ᵐ z ∂incoming D y i 0 10, ‖z.2.2‖ ≤ P)
    (o : IsClosed U) (a : 0 ≤ P) :
    (∫ z, firstEnergy i U z ∂Q) ≤ Fusion.keV * P * WallDiffusion.arrivals Q U := by
  have j : 0 ≤ Fusion.keV := by norm_num [Fusion.keV]
  refine per_record q o (mul_nonneg j a) ?_
  filter_upwards [path_support q b u p, q.histories] with z k c
  by_cases h : z ∈ visitors U
  · rw [firstEnergy, indicator_of_mem h]
    exact (kinetic_upper _ _).trans
      (mul_le_mul_of_nonneg_left (k _ (first_mem o c.1 h).2.1) j)
  rw [firstEnergy, indicator_of_notMem h]
  exact mul_nonneg j a

/-- Total joules carried to a target at first contact, per initial
electron. The charge is once per thermal history including births. -/
def specific (Q : Fin 4 → Measure Book) (U : Set Space) (n : ℝ) :=
  (∑ i, ∫ z, firstEnergy i U z ∂Q i) / n

theorem specific_nonneg (Q : Fin 4 → Measure Book) (U : Set Space)
    {n : ℝ} (j : 0 ≤ n) : 0 ≤ specific Q U n :=
  div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg (joules_nonneg _ _)) j

theorem specific_le {w : Fin 4 → Measure Book} {n : ℝ} (hn : 0 ≤ n)
    (q : ∀ i, Process D y i (w i)) (b : Cuts.Regular D)
    (u : ∀ i, WallDiffusion.Support D y i P)
    (p : ∀ i, ∀ᵐ z ∂incoming D y i 0 10, ‖z.2.2‖ ≤ P)
    (o : IsClosed U) (a : 0 ≤ P) :
    specific w U n ≤ Fusion.keV * P * WallPhysical.impact w U n := by
  unfold specific WallPhysical.impact
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun i _ => first_bound (q i) b (u i) (p i) o a) hn

end WallArrival
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
