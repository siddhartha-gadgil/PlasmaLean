/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionAeCompact

/-! # A common scalar tolerance in all patches for almost every time -/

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

/-- Countably many basis patches suffice. A *single* full-measure set
of times then works for all points and all open neighborhoods. -/
theorem ae_patches {K : Set Space} {V : ℝ → Set Space}
    (h : ∀ x ∈ K, ∀ U, IsOpen U → x ∈ U →
      ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10), 0 < volume (U ∩ V t)) :
    ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10), ∀ x ∈ K, ∀ U, IsOpen U → x ∈ U →
      0 < volume (U ∩ V t) := by
  obtain ⟨B,c,_,b⟩ := TopologicalSpace.exists_countable_basis Space
  let L := {A ∈ B | (A ∩ K).Nonempty}
  have q : L.Countable := c.mono fun _ l => l.1
  let : Countable L := q.to_subtype
  have e : ∀ᵐ t ∂volume.restrict (Icc (0:ℝ) 10), ∀ A : L, 0 < volume (A.1 ∩ V t) := by
    apply ae_all_iff.mpr
    intro A
    obtain ⟨z,x,y⟩ := A.2.2
    exact h z y _ (b.isOpen A.2.1) x
  filter_upwards [e] with t ht x hx U o u
  obtain ⟨A,a,j,k⟩ := b.exists_subset_of_mem_open u o
  exact (ht ⟨A,a,x,j,hx⟩).trans_le (measure_mono (inter_subset_inter_left _ k))

/-- A compact family of centers gives uniform positive volume on all
balls of any fixed radius when each neighborhood is active. -/
theorem volume_floor {K V : Set Space} (k : IsCompact K)
    (h : ∀ x ∈ K, ∀ U, IsOpen U → x ∈ U → 0 < volume (U ∩ V))
    {r : ℝ} (pr : 0 < r) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, ENNReal.ofReal m ≤ volume (ball x r ∩ V) := by
  have i : K ⊆ ⋃ x ∈ K, ball x (r/2) :=
    fun x hx => mem_iUnion₂.mpr ⟨x,hx,mem_ball_self (half_pos pr)⟩
  obtain ⟨L,l,f,u⟩ := k.elim_finite_subcover_image (fun _ _ => isOpen_ball) i
  have w : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ L, ENNReal.ofReal m ≤ volume (ball x (r/2) ∩ V) := by
    by_cases e : L.Nonempty
    · let m (x : Space) := volume.real (ball x (r/2) ∩ V)
      obtain ⟨y,j,p⟩ := f.toFinset.exists_min_image m (by simpa using e)
      have s : y ∈ L := by simpa using j
      have a := h y (l s) _ isOpen_ball (mem_ball_self (half_pos pr))
      have b : volume (ball y (r/2) ∩ V) < ⊤ :=
        lt_of_le_of_lt (measure_mono inter_subset_left) measure_ball_lt_top
      exact ⟨m y,ENNReal.toReal_pos a.ne' b.ne,fun x hx =>
        ENNReal.ofReal_le_of_le_toReal (p x (by simpa using hx))⟩
    exact ⟨1,one_pos,fun x hx => False.elim (e ⟨x,hx⟩)⟩
  obtain ⟨m,a,b⟩ := w
  refine ⟨m,a,?_⟩
  intro x hx
  obtain ⟨y,j,e⟩ := mem_iUnion₂.mp (u hx)
  have z : ball y (r/2) ⊆ ball x r := by
    apply ball_subset_ball'
    rw [dist_comm]
    linarith only [mem_ball.mp e]
  exact (b y j).trans (measure_mono (inter_subset_inter_left _ z))

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
