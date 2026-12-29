/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinNeeded

/-! # From an almost everywhere stock floor to a launch obstruction -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors


open Spatial Stress Forms Contract Design.RationalStellarator PolynomialField
open Rel.Kernel Vacuum Bath.Burn.Retain MeteredRun
open scoped NNReal RealInnerProductSpace
open scoped ContDiff ENNReal


namespace Brightness

open Bath.Burn.Rel.Einstein Grey

private theorem occupied {α : Type} [MeasurableSpace α] {μ : Measure α} {D : Set α}
    (p : 0 < μ D) : NeBot (ae (μ.restrict D)) := by
  apply ae_neBot.mpr
  intro h
  have w := Measure.restrict_apply_univ (μ := μ) D
  rw [h,FunLike.coe_zero,Pi.zero_apply] at w
  exact p.ne w

/-- No uniform continuity or joint choice of the exceptional sets is
needed. At almost every point the right limit at launch controls the
values along the same countable sequence of good times. -/
theorem no_small_start {D : Set Space} (p : 0 < volume D)
    (q : ℝ → Space → ℝ) (initial : ∀ᵐ z ∂volume.restrict D,
      q 0 z ≤ 0.1 ∧ ContinuousWithinAt (fun s => q s z) (Icc (0:ℝ) 10) 0) :
    ¬ ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 10), ∀ᵐ z ∂volume.restrict D, 0.14 < q t z := by
  intro h
  have each (n : ℕ) : ∃ t ∈ Ioo (0:ℝ) (min 10 (1/(n+1:ℝ))),
      ∀ᵐ z ∂volume.restrict D, 0.14 < q t z := by
    let τ : ℝ := min 10 (1/(n+1:ℝ))
    have y : 0 < volume (Ioo 0 τ) := by
      rw [Real.volume_Ioo,sub_zero,ENNReal.ofReal_pos]
      unfold τ
      positivity
    have l : τ ≤ 10 := min_le_left _ _
    have : NeBot (ae (volume.restrict (Ioo 0 τ))) := occupied y
    exact ((ae_restrict_mem measurableSet_Ioo).and
      (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right l) h)).exists
  choose t e w using each
  have : NeBot (ae (volume.restrict D)) := occupied p
  obtain ⟨z,⟨b,c⟩,u⟩ := (initial.and (ae_all_iff.mpr w)).exists
  have v : ∀ᶠ s in 𝓝[Icc (0:ℝ) 10] 0, q s z < 0.14 :=
    c.eventually (gt_mem_nhds (by change q 0 z < 0.14; linarith only [b]))
  obtain ⟨δ,o,a⟩ := Metric.mem_nhdsWithin_iff.mp v
  obtain ⟨n,j⟩ := exists_nat_one_div_lt o
  obtain ⟨i,k⟩ := lt_min_iff.mp (e n).2
  have g : t n ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (e n).1]
    exact k.trans j
  exact (not_lt.mpr (u n).le) (a ⟨g,(e n).1.le,i.le⟩)

end Brightness
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
