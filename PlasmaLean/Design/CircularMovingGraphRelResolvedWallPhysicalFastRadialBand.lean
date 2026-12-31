/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastRadialBox

/-! # Collars where the comparison is not exact -/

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


open Rel.Transfer (Sensors)
open Rel.Kernel.Local.Reaction (Parameters)
open Pulse.Exterior

variable {s : Finset Space} {U E : Set Space} {d : ℝ} {g : Space → Space → ℝ}
    {a : Preparation} {sensor : Sensors} {P : Parameters} {T L : ℝ}
    {Y : Space → Pulse.Exterior.Profile} {V : Space → ℝ → Cell}

/-- A momentum and derivative bound independent of the collar widths. -/
structure Band (χ : Weight) (H : ℝ) : Prop where
  cap : ∀ t z, |eval χ t z| ≤ H ∧ |timeSlope χ t z| ≤ H ∧
    (H < ‖z.2.2‖ → eval χ t z = 0 ∧ timeSlope χ t z = 0)

theorem Patches.band (h : Patches s U d E g)
    (r : ∀ j, ReferenceCell a sensor P T L (Y j) (V j))
    {H : ℝ} (u : 0 ≤ H) (c : ∀ j ∈ s, Controls (Y j) H) :
    Band (mix s g Y) H := by
  constructor
  rintro t ⟨z,i,p⟩
  change |mix s g Y i (t,z,p)| ≤ H ∧ _ ∧ (H < ‖p‖ → mix s g Y i (t,z,p) = 0 ∧ _)
  by_cases b : ∃ j ∈ s, g j z ≠ 0
  · obtain ⟨j,m,n⟩ := b
    rw [h.single Y m n,h.single_time r m n]
    obtain ⟨a,b,k⟩ := c j m t (i,p)
    obtain ⟨g₀,g₁⟩ := h.range j m z
    rw [abs_mul,abs_mul,abs_of_nonneg g₀]
    have e {x : ℝ} (p : |x| ≤ H) : g j z * |x| ≤ H :=
      (mul_le_of_le_one_left (abs_nonneg _) g₁).trans p
    refine ⟨e a,e b,fun w => ⟨?_,?_⟩⟩
    · exact mul_eq_zero_of_right _ (k w).1
    exact mul_eq_zero_of_right _ (k w).2
  push Not at b
  rw [mix_zero b,h.zero_time r b]
  simp [u]

variable {χ : Weight} {H δ : ℝ}

def onException (E : Set Space) : Set Phase := Prod.fst ⁻¹' E

theorem Band.exceptions (h : RadialTrial χ) (b : Band χ H) (t : ℝ)
    (m : MeasurableSet E) (n : volume E ≠ ⊤) (p : 0 ≤ δ)
    (k : volume.real E * mass H * H^2 ≤ δ^2) :
    Bound ((onException E).indicator (eval χ t)) δ ∧
    Bound ((onException E).indicator (timeSlope χ t)) δ := by
  have c : MeasurableSet (onException E) := measurable_fst m
  constructor
  · refine box_bound m n ((h.test.eval_cont t).aestronglyMeasurable.indicator c) p ?_ k
    intro z e
    have r : z ∈ onException E := by_contra fun v => e (indicator_of_notMem v _)
    rw [indicator_of_mem r] at e ⊢
    exact ⟨r,le_of_not_gt fun v => e ((b.cap t z).2.2 v).1,(b.cap t z).1⟩
  refine box_bound m n ((h.slope_cont t).aestronglyMeasurable.indicator c) p ?_ k
  intro z e
  have r : z ∈ onException E := by_contra fun v => e (indicator_of_notMem v _)
  rw [indicator_of_mem r] at e ⊢
  exact ⟨r,le_of_not_gt fun v => e ((b.cap t z).2.2 v).2,(b.cap t z).2.1⟩

end Resolved.WallPhysical.Fast
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
