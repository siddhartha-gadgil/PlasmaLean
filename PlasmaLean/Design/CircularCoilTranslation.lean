/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PlasmaLean.Theory.Fields.BiotSavart
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Arbitrarily small translations separate finitely many coil curves -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl

open Set MeasureTheory Fields Module

/-- Intersecting translations form the image of a two-dimensional parameter space. -/
theorem bad_null (f g : ℝ → Space) (cf : ContDiff ℝ 1 f) (cg : ContDiff ℝ 1 g) :
    volume {v : Space | ∃ s t, f s + v = g t} = 0 := by
  let d : ℝ × ℝ → Space := fun p => g p.2 - f p.1
  have cd : Differentiable ℝ d :=
    ((cg.comp contDiff_snd).sub (cf.comp contDiff_fst)).differentiable one_ne_zero
  have sub : {v : Space | ∃ s t, f s + v = g t} ⊆ range d := by
    rintro v ⟨s,t,h⟩
    exact ⟨(s,t),by simp [d,← h]⟩
  apply measure_mono_null sub
  apply measure_zero_of_dimH_lt (d := finrank ℝ Space)
  · simp only [NNReal.coe_natCast]
    exact Measure.absolutelyContinuous_isAddHaarMeasure _ _
  apply cd.dimH_range_le.trans_lt
  norm_num [Space,finrank_prod]

variable {ι : Type*} [Fintype ι] (f : ι → ℝ → Space) (cf : ∀ i, ContDiff ℝ 1 (f i))

include cf in
theorem separate_loops {ε : ℝ} (pe : 0 < ε) :
    ∃ v : ι → Space, (∀ i, ‖v i‖ < ε) ∧ Pairwise (fun i j =>
      Disjoint (range (fun t => f i t + v i)) (range (fun t => f j t + v j))) := by
  classical
  have aux (s : Finset ι) : ∃ v : ι → Space, (∀ i, ‖v i‖ < ε) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (range (fun t => f i t + v i)) (range (fun t => f j t + v j)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp [pe],by simp⟩
    | @insert i s hi ih =>
      obtain ⟨v,hv,hs⟩ := ih
      let A := fun j => {w : Space | ∃ a b, f i a + w = f j b + v j}
      have nul : volume (⋃ j, A j) = 0 :=
        measure_iUnion_null fun j =>
          bad_null (f i) (fun b => f j b + v j) (cf i) ((cf j).add contDiff_const)
      have pos := Metric.isOpen_ball.measure_pos (μ := volume)
        (Metric.nonempty_ball.mpr pe : (Metric.ball (0 : Space) ε).Nonempty)
      obtain ⟨w,hw,ok⟩ := not_subset.mp (show ¬ Metric.ball (0 : Space) ε ⊆ ⋃ j, A j from
        fun h => pos.ne' (measure_mono_null h nul))
      have dis (j) : Disjoint (range (fun t => f i t + w)) (range (fun t => f j t + v j)) :=
        disjoint_range_iff.mpr fun a b e => ok (mem_iUnion.mpr ⟨j,a,b,e⟩)
      refine ⟨Function.update v i w,?_,?_⟩
      · intro j
        by_cases h : j = i
        · simpa [h,Metric.mem_ball] using hw
        rw [Function.update_of_ne h]
        exact hv j
      intro j hj k hk ne
      rcases Finset.mem_insert.mp hj with rfl | jmem
      · simpa only [Function.update_self, Function.update_of_ne ne.symm] using dis k
      rcases Finset.mem_insert.mp hk with rfl | kmem
      · simpa only [Function.update_self, Function.update_of_ne ne] using (dis j).symm
      have ji : j ≠ i := by rintro rfl; exact hi jmem
      have ki : k ≠ i := by rintro rfl; exact hi kmem
      simpa only [Function.update_of_ne ji, Function.update_of_ne ki] using hs j jmem k kmem ne
  obtain ⟨v,hv,hs⟩ := aux Finset.univ
  exact ⟨v,hv,fun i j => hs i (Finset.mem_univ _) j (Finset.mem_univ _)⟩

end PlasmaLean.Circular.CoilControl
