/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeSignal

/-! # Uniformity over a neighborhood of tangent normals -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species
open Pulse Cuts PhaseData
open Burn.Operating hiding I Layer SpatialLedger SpatialErrors

open Rel.Kernel Rel.Kernel.Local.Reaction Spatial
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

namespace StressObstruction

variable {D O : Set Space} {X : Space} {g : Space → ℝ} {R H : ℝ}

/-- A detector designed for X tolerates a whole neighborhood of actual
normals Y. The scale at which the tangent approximation is accurate
may depend on the boundary point. -/
theorem nearby_normals (k : HasCompactSupport g) (d : IsCompact D) (hx : X ≠ 0)
    (side : ∀ y ∈ tsupport g, y ∈ D ↔ ⟪X,y⟫ ≤ 0) (p : 0 < H) (R : ℝ) :
    ∃ N : Set Space, IsOpen N ∧ X ∈ N ∧ ∀ Y ∈ N, ∀ O : Set Space, IsCompact O →
      ∀ z : Space, (∀ᵐ y ∂volume, ∀ᶠ h : ℝ in 𝓝[>] 0, z+h • y ∈ O ↔ ⟪Y,y⟫ ≤ 0) →
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ A : Set Space,
        MeasurableSet A ∧ A ⊆ tsupport g ∧ volume.real A * R < H ∧
        ∀ y ∈ tsupport g, y ∉ A → (y ∈ D ↔ z+h • y ∈ O) := by
  let B (Y : Space) := {y | ⟪Y,y⟫ ≤ 0}
  let A (V : Set Space) := tsupport g ∩ {y | y ∈ D ↔ y ∈ V}ᶜ
  let f (V : Set Space) := volume.real (A V)
  have m (Y) : MeasurableSet (B Y) :=
    (isClosed_le (continuous_const.inner continuous_id) continuous_const).measurableSet
  have e : ∀ᵐ y ∂volume, ∀ᶠ Y in 𝓝 X, y ∈ B Y ↔ y ∈ B X := by
    filter_upwards [PlanarCap.nonzero_ae X 0 hx] with y l
    rw [zero_add] at l
    have t : Tendsto (fun Y : Space => ⟪Y,y⟫) (𝓝 X) (𝓝 ⟪X,y⟫) :=
      (continuous_id.inner continuous_const).tendsto _
    rcases lt_or_gt_of_ne l with a|a
    · filter_upwards [t.eventually (gt_mem_nhds a)] with _ j
      exact iff_of_true j.le a.le
    filter_upwards [t.eventually (lt_mem_nhds a)] with _ j
    exact iff_of_false j.not_ge a.not_ge
  have l : Tendsto (fun Y => f (B Y)) (𝓝 X) (𝓝 (f (B X))) := masks k d m (m X) e
  have a : A (B X) = ∅ := eq_empty_iff_forall_notMem.mpr fun y h => h.2 (side y h.1)
  have b : f (B X) * R < H := by simp [f,a,p]
  let N := {Y | f (B Y) * R < H}
  have i : X ∈ interior N := mem_interior_iff_mem_nhds.mpr
    ((l.mul_const R).eventually (gt_mem_nhds b))
  refine ⟨_,isOpen_interior,i,?_⟩
  intro Y hy O o z tan
  let C (h : ℝ) := {y | z+h • y ∈ O}
  have n (h) : MeasurableSet (C h) :=
    o.measurableSet.preimage (show Measurable (fun y : Space => z+h • y) by fun_prop)
  have q : Tendsto (fun h => f (C h)) (𝓝[>] 0) (𝓝 (f (B Y))) := masks k d n (m Y) tan
  have v : f (B Y) * R < H := interior_subset hy
  filter_upwards [(q.mul_const R).eventually (gt_mem_nhds v)] with h w
  refine ⟨A (C h),?_,inter_subset_left,w,fun y j x => by_contra fun t => x ⟨j,t⟩⟩
  exact (isClosed_tsupport g).measurableSet.inter
    ((show MeasurableSet {y | y ∈ D} from d.measurableSet).iff
      (show MeasurableSet {y | y ∈ C h} from n h)).compl

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
