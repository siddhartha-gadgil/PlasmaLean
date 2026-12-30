/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedPassageRiceLateTime

/-! # Time bounds and localization -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace
open Layer Flight.Species Kernel
namespace Matched.Resolved

open Rel.Mild Mild.Pulse Spatial Cuts MaxwellGroup
open scoped Classical Interval
namespace Orbit
open Gross.Tree.Kinetic
open Bath.Burn.Retain

open Gross Gross.Tree Transition
open Rel.Mild.Column.Change Rel.Mild.Column.Change.Harmonic
namespace Magnetic.Passage.Rice.Wait
open Magnetic.Rapid

variable {W D U : Set Space} {y : SI.System W} {i : Fin 4}
    {B : Space → Space} {k : Collar B} {ℓ r P V t L : ℝ} {s : Phase}

variable {m : Mask k} {C : ℝ}

variable {Δ b z u : ℝ}

theorem on_time (e : 0 < Δ) (j : |z-b| ≤ Δ) (h : u ≤ (r/2)^2) :
    u + timeLoss r Δ b z ≤ r^2 := by
  have f := sq_le_sq' (abs_le.mp j).1 (abs_le.mp j).2
  have l := mul_le_mul_of_nonneg_left f (show 0 ≤ r^2/(4*Δ^2) by positivity)
  have d : r^2/(4*Δ^2)*Δ^2 = r^2/4 := by field_simp
  unfold timeLoss
  linarith only [h,l,d,sq_nonneg r]

theorem in_time (h : 0 < r) (e : 0 < Δ) (n : 0 ≤ u)
    (j : u + timeLoss r Δ b z ≤ 4*r^2) :
    u ≤ (2*r)^2 ∧ |z-b| ≤ 4*Δ ∧ |r^2/(2*Δ^2)*(z-b)| ≤ 2*r^2/Δ := by
  have f : 0 ≤ timeLoss r Δ b z := by unfold timeLoss; positivity
  have a : |z-b| ≤ 4*Δ := by
    have w : timeLoss r Δ b z ≤ 4*r^2 := by linarith
    have d : (z-b)^2 ≤ (4*Δ)^2 := by
      unfold timeLoss at w
      field_simp at w
      nlinarith
    exact abs_le.mpr (abs_le_of_sq_le_sq' d (by positivity))
  refine ⟨by linarith, a,?_⟩
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ r^2/(2*Δ^2))]
  exact (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq (by field_simp; ring)

end Magnetic.Passage.Rice.Wait
end Orbit
end Matched.Resolved
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
