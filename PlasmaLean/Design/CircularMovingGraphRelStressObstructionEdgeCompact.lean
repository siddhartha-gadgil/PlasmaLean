/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelStressObstructionEdgeTimes

/-! # Uniform observations around a compact edge at any resolution -/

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

variable {V : ℝ → ℝ → Set Space} {K : Set Space} {t r : ℝ}

/-- One amplitude and one volume work during one time neighborhood
for any finite family of simultaneously active patches. -/
theorem finite_patches (m : ∀ s, Antitone (V s)) (f : K.Finite)
    (h : ∀ x ∈ K, ∃ η v : ℝ, 0 < η ∧ 0 < v ∧
      ∀ᶠ s in 𝓝 t, ENNReal.ofReal v ≤ volume (ball x r ∩ V s η)) :
    ∃ η v : ℝ, 0 < η ∧ 0 < v ∧ ∀ᶠ s in 𝓝 t, ∀ x ∈ K,
      ENNReal.ofReal v ≤ volume (ball x r ∩ V s η) := by
  induction K, f using Set.Finite.induction_on with
  | empty =>
    exact ⟨1,1,one_pos,one_pos,Eventually.of_forall fun _ _ y => False.elim y⟩
  | @insert x L _ _ ih =>
    obtain ⟨a,b,p,q,j⟩ := h x (mem_insert _ _)
    obtain ⟨c,d,u,v,k⟩ := ih (fun y hy => h y (mem_insert_of_mem _ hy))
    refine ⟨min a c,min b d,lt_min p u,lt_min q v,?_⟩
    filter_upwards [j,k] with s js ks y hy
    rcases mem_insert_iff.mp hy with e|e
    · subst y
      exact ((ENNReal.ofReal_mono (min_le_left _ _)).trans js).trans
        (measure_mono (inter_subset_inter_right _ (m s (min_le_left _ _))))
    exact ((ENNReal.ofReal_mono (min_le_right _ _)).trans (ks y e)).trans
      (measure_mono (inter_subset_inter_right _ (m s (min_le_right _ _))))

/-- At a common observation time compactness makes all the positive
thresholds uniform over the boundary, at any fixed spatial resolution. -/
theorem compact_edge (m : ∀ s, Antitone (V s)) (k : IsCompact K) (pr : 0 < r)
    (h : ∀ x ∈ K, ∀ U, IsOpen U → x ∈ U →
      ∃ η v : ℝ, 0 < η ∧ 0 < v ∧ ∀ᶠ s in 𝓝 t, ENNReal.ofReal v ≤ volume (U ∩ V s η)) :
    ∃ η v : ℝ, 0 < η ∧ 0 < v ∧ ∀ᶠ s in 𝓝 t, ∀ x ∈ K,
      ENNReal.ofReal v ≤ volume (ball x r ∩ V s η) := by
  have i : K ⊆ ⋃ x ∈ K, ball x (r/2) :=
    fun x hx => mem_iUnion₂.mpr ⟨x,hx,mem_ball_self (half_pos pr)⟩
  obtain ⟨L,l,f,u⟩ := k.elim_finite_subcover_image (fun _ _ => isOpen_ball) i
  obtain ⟨η,v,a,b,w⟩ := finite_patches m f (fun x hx =>
    h x (l hx) (ball x (r/2)) isOpen_ball (mem_ball_self (half_pos pr)))
  refine ⟨η,v,a,b,?_⟩
  filter_upwards [w] with s hs x hx
  obtain ⟨y,j,e⟩ := mem_iUnion₂.mp (u hx)
  have z : ball y (r/2) ⊆ ball x r := by
    apply ball_subset_ball'
    rw [dist_comm]
    linarith only [mem_ball.mp e]
  exact (hs y j).trans (measure_mono (inter_subset_inter_left _ z))

end StressObstruction
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
